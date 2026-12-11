// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2026 ETH Zurich.

package viper.carbon.boogie

import scala.collection.mutable
import scala.collection.immutable._
import viper.carbon.verifier.FailureContextImpl
import viper.silver.verifier._
import viper.silver.ast
import viper.silver.ast.{Member, Predicate, Resource}

import scala.annotation.unused
import viper.silver.verifier.{AbstractError, ApplicationEntry, ConstantEntry, MapEntry, Model, ModelEntry, UnspecifiedEntry, ValueEntry, VerificationError}
import viper.silver.ast.{Declaration, MagicWandStructure, Program, Type}

/**
  * Transforms a counterexample returned by Boogie back to a Viper counterexample. One can choose
  * between a "raw" CE and a "resolved" CE (see [[viper.silver.verifier.Counterexample]]).
  */

/**
  * CounterexampleGenerator class used for generating a "resolved" CE.
  */
case class CarbonResolvedCounterexample(e: AbstractError,
                                        names: Map[String, Map[String, String]],
                                        program: Program,
                                        wandNames: Option[Map[MagicWandStructure.MagicWandStructure, Func]]) extends Counterexample with ResolvedCounterexample {
  val ve = e.asInstanceOf[VerificationError]
  val errorMethod = ErrorMemberMapping.mapping(ve.readableMessage(true, true))
  val rawCE = CarbonRawCounterexample(ve, errorMethod, names, program, wandNames)
  val model = rawCE.originalEntries

  val (ceStore, refOcc) = CarbonResolvedCounterexample.detStore(errorMethod.transitiveScopedDecls, rawCE.basicVariables, rawCE.allCollections)
  val nameTranslationMap = CarbonResolvedCounterexample.detTranslationMap(rawCE.basicVariables, rawCE.allCollections, refOcc)
  val ceHeaps = rawCE.allRawHeaps.map(bh => (bh._1, CarbonResolvedCounterexample.detHeap(rawCE.workingModel, bh._2, program, rawCE.allCollections, nameTranslationMap, rawCE.originalEntries, wandNames))).reverse

  override val domainEntries: Seq[BasicDomainEntry] = CarbonResolvedCounterexample.detTranslatedDomains(rawCE.domainEntries, nameTranslationMap)
  override val functionEntries: Seq[BasicFunctionEntry] = CarbonResolvedCounterexample.detTranslatedFunctions(rawCE.nonDomainFunctions, nameTranslationMap)

  override def toString: String = {
    var finalString = "      Resolved Counterexample: \n"
    finalString += "   Store: \n"
    if (!ceStore.storeEntries.isEmpty)
      finalString += ceStore.storeEntries.map(x => x.toString).mkString("", "\n", "\n")
    if (!ceHeaps.filter(y => !y._2.heapEntries.isEmpty).isEmpty)
      finalString += ceHeaps.filter(y => !y._2.heapEntries.isEmpty).map(x => "   " + x._1 + " Heap: \n" + x._2.toString).mkString("")
    if (domainsAndFunctions.nonEmpty) {
      finalString += "   Domains: \n"
      finalString += domainsAndFunctions.map(x => x.toString).mkString("", "\n", "\n")
    }
    finalString
  }
}

/**
  * CounterexampleGenerator class used for generating a "raw" CE.
  */
case class CarbonRawCounterexample(ve: VerificationError,
                                            errorMethod: Member,
                                            names: Map[String, Map[String, String]],
                                            program: Program,
                                            wandNames: Option[Map[MagicWandStructure.MagicWandStructure, Func]]) extends Counterexample with RawCounterexample {
  val originalEntries = ve.failureContexts(0).counterExample.get.model
  val model = originalEntries
  // The error member may be a method, function or predicate (not only a method), so obtain its
  // scoped declarations generically and look up its name mapping defensively.
  val typenamesInMethod = names.getOrElse(errorMethod.name, Map.empty[String, String]).map(e => e._2 -> e._1)
  val methodVarDecl = errorMethod.transitiveScopedDecls

  val (basicVariables, otherDeclarations) = CarbonRawCounterexample.detCEvariables(originalEntries.entries, typenamesInMethod, methodVarDecl)
  val allSequences = CarbonRawCounterexample.detSequences(originalEntries)
  val allSets = CarbonRawCounterexample.detSets(originalEntries)
  val allMultisets = CarbonRawCounterexample.detMultisets(originalEntries)
  val allMaps = CarbonRawCounterexample.detMaps(originalEntries)

  val workingModel = CarbonRawCounterexample.buildNewModel(originalEntries.entries)
  val (hmLabels, heapInstances) = CarbonRawCounterexample.oldAndReturnHeapMask(workingModel, otherDeclarations)
  val allRawHeaps = CarbonRawCounterexample.detHeaps(workingModel, originalEntries, hmLabels, program).map{case (n, bh) => if (n == "return") ("current", bh) else (n, bh)}

  val domainEntries = CarbonRawCounterexample.getAllDomains(originalEntries, program)
  val nonDomainFunctions = CarbonRawCounterexample.getAllFunctions(originalEntries, program, heapInstances)

  override def toString: String = {
    var finalString = "      Raw Counterexample: \n"
    finalString ++= "   Local Information:\n"
    if (!basicVariables.isEmpty)
      finalString += basicVariables.map(x => x.toString).mkString("", "\n", "\n")
    if (!allCollections.isEmpty)
      finalString += allCollections.map(x => x.toString).mkString("", "\n", "\n")
    if (!allRawHeaps.filter(y => !y._2.rawHeapEntries.isEmpty).isEmpty)
      finalString += allRawHeaps.reverse.filter(y => !y._2.rawHeapEntries.isEmpty).map(x => "   " + x._1 + " Heap: \n" + x._2.toString).mkString("", "\n", "\n")
    if (!domainEntries.isEmpty || !nonDomainFunctions.isEmpty)
      finalString ++= "   Domains:\n"
    if (!domainEntries.isEmpty)
      finalString += domainEntries.map(x => x.toString).mkString("", "\n", "\n")
    if (!nonDomainFunctions.isEmpty)
      finalString += nonDomainFunctions.map(x => x.toString).mkString("", "\n", "\n")
    finalString
  }
}

object CarbonRawCounterexample {
  /**
    * Determines the local variables and their value.
    */
  def detCEvariables(originalEntries: Map[String, ModelEntry], namesInMember: Map[String, String], variables: Seq[Declaration]): (Seq[CEVariable], Seq[Declaration]) = {
    var res = Seq[CEVariable]()
    val modelVariables = capturedStoreVariables(originalEntries, namesInMember)
    for (temp <- variables) {
      temp match {
        case v: ast.LocalVarDecl =>
          modelVariables.get(v.name).foreach { entry =>
            var ent = entry
            if (entry.isInstanceOf[MapEntry]) {
              ent = entry.asInstanceOf[MapEntry].options.head._1(0)
            }
            res +:= CEVariable(v.name, CounterexampleValue.literal(ent.toString, Some(v.typ)), Some(v.typ))
          }
        case _ =>
      }
    }
    val otherDeclarations = variables.filterNot(_.isInstanceOf[ast.LocalVarDecl])
    if (originalEntries.contains("null")) {
      val nullRef = originalEntries.get("null").get
      if (nullRef.isInstanceOf[ConstantEntry]) {
        res +:= CEVariable("null", CounterexampleValue.literal(nullRef.toString, Some(ast.Ref)), Some(ast.Ref))
      }
    }
    (res, otherDeclarations)
  }

  /**
    * Determines each store variable's value at the failing assertion. The value is read directly
    * from Boogie's captured model view (injected by BoogieInterface as `__captureState__local__<n>`
    * entries, keyed by the Boogie variable name) and mapped back to the Viper name via `backMap` and
    * `namesInMember`. This replaces the former heuristic that guessed the latest SSA incarnation of
    * each variable from the raw model, which was unnecessary once the state at the error is captured.
    */
  def capturedStoreVariables(originalEntries: Map[String, ModelEntry], namesInMember: Map[String, String]): mutable.Map[String, ModelEntry] = {
    val newEntries = mutable.HashMap[String, ModelEntry]()
    val prefix = "__captureState__local__"
    for ((vname, e) <- originalEntries if vname.startsWith(prefix)) {
      val boogieName = vname.substring(prefix.length)
      if (PrettyPrinter.backMap.contains(boogieName)) {
        val originalViperName = PrettyPrinter.backMap.get(boogieName).get
        if (namesInMember.contains(originalViperName)) {
          newEntries.update(namesInMember.get(originalViperName).get, e)
        }
      }
    }
    newEntries
  }

  /** Parses a model string as an Int, returning None for non-numeric values (e.g. boxed ids like
    * "T@U!val!15" or symbolic terms), so that reconstructing sequences/multisets cannot crash. */
  private def asInt(s: String): Option[Int] = scala.util.Try(s.trim.toInt).toOption

  /**
    * Generates the sequences of the CE.
    */
  def detSequences(model: Model): Seq[CECollection] = {
    var res = Map[String, Seq[String]]()
    var tempMap = Map[(String, Seq[String]), String]()
    for ((opName, opValues) <- model.entries) {
      if (opName == "Seq#Length") {
        if (opValues.isInstanceOf[MapEntry]) {
          for ((k, v) <- opValues.asInstanceOf[MapEntry].options; n <- asInt(v.toString)) {
            res += (k(0).toString -> Seq.fill(n)("#undefined"))
          }
        }
      } else if (opName == "Seq#Empty") {
        if (opValues.isInstanceOf[MapEntry]) {
          for ((_, v) <- opValues.asInstanceOf[MapEntry].options) {
            res += (v.toString -> Seq())
          }
        }
      } else if (opName == "Seq#Append" || opName == "Seq#Take" || opName == "Seq#Drop" || opName == "Seq#Index") {
        if (opValues.isInstanceOf[MapEntry]) {
          for ((k, v) <- opValues.asInstanceOf[MapEntry].options) {
            tempMap += ((opName, k.map(x => x.toString)) -> v.toString)
          }
        }
      }
    }
    for ((opName, opValues) <- model.entries) {
      if (opName == "Seq#Singleton") {
        if (opValues.isInstanceOf[MapEntry]) {
          for ((k, v) <- opValues.asInstanceOf[MapEntry].options) {
            res += (v.toString -> Seq(k(0).toString))
          }
        }
      }
      if (opName == "Seq#Range") {
        if (opValues.isInstanceOf[MapEntry]) {
          for ((k, v) <- opValues.asInstanceOf[MapEntry].options; lo <- asInt(k(0).toString); hi <- asInt(k(1).toString)) {
            res += (v.toString -> Seq.range(lo, hi).map(x => x.toString))
          }
        }
      }
    }
    var found = true
    while (found) {
      found = false
      for (((opName, k), v) <- tempMap) {
        if (opName == "Seq#Append") {
          (res.get(k(0)), res.get(k(1))) match {
            case (Some(x), Some(y)) =>
              if (!res.contains(v)) {
                res += (v -> (x ++ y))
                tempMap -= ((opName, k))
                found = true
              }
            case (_, _) => //
          }
        } else if (opName == "Seq#Take") {
          res.get(k(0)) match {
            case Some(x) =>
              asInt(k(1)).foreach(n => res += (v -> x.take(n)))
              tempMap -= ((opName, k))
              found = true
            case None => //
          }
        } else if (opName == "Seq#Drop") {
          res.get(k(0)) match {
            case Some(x) =>
              asInt(k(1)).foreach(n => res += (v -> x.drop(n)))
              tempMap -= ((opName, k))
              found = true
            case None => //
          }
        } else if (opName == "Seq#Index") {
          res.get(k(0)) match {
            case Some(x) =>
              // Ignore non-numeric or out-of-range indices: the model can contain spurious Seq#Index
              // facts (e.g. boxed ids, or from unrelated maps sharing the encoding) whose index is not
              // a valid position in the sequence, which would make `toInt`/`updated` throw.
              asInt(k(1)).filter(i => i >= 0 && i < x.length).foreach { i =>
                res += (k(0) -> x.updated(i, v))
                found = true
              }
              tempMap -= ((opName, k))
            case None => //
          }
        }
      }
    }
    var ans = Seq[CECollection]()
    res.foreach {
      case (n, s) =>
        val elemTyp: Option[Type] = detASTTypeFromString(n.replaceAll(".*?<(.*)>.*", "$1"))
        val elems = s.map(e => CounterexampleValue.literal(e, elemTyp))
        val value = if (elems.isEmpty) ast.EmptySeq(elemTyp.getOrElse(ast.InternalType))() else ast.ExplicitSeq(elems)()
        ans +:= CECollection(n, value)
    }
    ans
  }

  /**
    * Generates the sets of the CE.
    */
  def detSets(model: Model): Seq[CECollection] = {
    var res = Map[String, Set[String]]()
    for ((opName, opValues) <- model.entries) {
      if (opName == "Set#Empty") {
        if (opValues.isInstanceOf[MapEntry]) {
          for ((_, v) <- opValues.asInstanceOf[MapEntry].options) {
            res += (v.toString -> Set())
          }
        } else if (opValues.isInstanceOf[ConstantEntry] && opValues.asInstanceOf[ConstantEntry].value != "false" && opValues.asInstanceOf[ConstantEntry].value != "true") {
          res += (opValues.asInstanceOf[ConstantEntry].value -> Set())
        }
      }
      if (opName == "Set#Singleton") {
        if (opValues.isInstanceOf[MapEntry]) {
          for ((k, v) <- opValues.asInstanceOf[MapEntry].options) {
            res += (v.toString -> Set(k(0).toString))
          }
        }
      }
      if (opName == "Set#Card") {
        if (opValues.isInstanceOf[MapEntry]) {
          for ((k, v) <- opValues.asInstanceOf[MapEntry].options) {
            if (v.toString.startsWith("0")) {
              res += (k(0).toString -> Set())
            }
          }
        }
      }
      if (opName == "MapType2Select") {
        if (opValues.isInstanceOf[MapEntry]) {
          for ((k, v) <- opValues.asInstanceOf[MapEntry].options) {
            // MapType2Select is the Boogie select used for set membership (Set = [T]Bool), but the
            // same numbered map type can be shared with other maps whose selects return non-boolean
            // (boxed) values. Only a value denoting `true` (possibly a boxed boolean) marks
            // membership; anything else is ignored. Using isTrueValue instead of `.toBoolean` avoids
            // throwing on e.g. "T@U!val!15" while still recognising a boxed true.
            if (isTrueValue(v.toString, model)) {
              res += (k(0).toString -> Set())
            }
          }
        }
      }
    }
    var tempMap = Map[(String, Seq[String]), String]()
    for ((opName, opValues) <- model.entries) {
      if (opName == "Set#UnionOne" || opName == "MapType2Select") {
        if (opValues.isInstanceOf[MapEntry]) {
          for ((k, v) <- opValues.asInstanceOf[MapEntry].options) {
            tempMap += ((opName, k.map(x => x.toString)) -> v.toString)
          }
        }
      }
    }
    while (!tempMap.isEmpty) {
      for (((opName, k), v) <- tempMap) {
        if (opName == "Set#UnionOne") {
          res.get(k(0)) match {
            case Some(x) =>
              res += (v -> x.union(Set(k(1))))
              tempMap -= ((opName, k))
            case None => //
          }
        } else if (opName == "MapType2Select") {
          res.get(k(0)) match {
            case Some(x) =>
              if (isTrueValue(v, model) && !k(1).startsWith("T@U!val!")) {
                res += (k(0) -> x.union(Set(k(1))))
              }
            case None =>
              if (isTrueValue(v, model) && !k(1).startsWith("T@U!val!")) {
                res += (k(0) -> Set(k(1)))
              } else {
                res += (k(0) -> Set())
              }
          }
          tempMap -= ((opName, k))
        }
      }
    }
    for ((opName, opValues) <- model.entries) {
      if (opName == "Set#Union" || opName== "Set#Difference" || opName == "Set#Intersection") {
        if (opValues.isInstanceOf[MapEntry]) {
          for ((k, v) <- opValues.asInstanceOf[MapEntry].options) {
            tempMap += ((opName, k.map(x => x.toString)) -> v.toString)
          }
        }
      }
    }
    var found = true
    while (!tempMap.isEmpty && found) {
      found = false
      for (((opName, k), v) <- tempMap) {
        val firstSet = res.get(k(0))
        val secondSet = res.get(k(1))
        if ((firstSet != None) && (secondSet != None)) {
          if (opName == "Set#Union") {
            res += (v -> firstSet.get.union(secondSet.get))
            tempMap -= ((opName, k))
            found = true
          } else if (opName == "Set#Intersection") {
            res += (v -> firstSet.get.intersect(secondSet.get))
            tempMap -= ((opName, k))
            found = true
          } else if (opName == "Set#Difference") {
            res += (v -> firstSet.get.diff(secondSet.get))
            tempMap -= ((opName, k))
            found = true
          }
        }
      }
    }
    var ans = Seq[CECollection]()
    res.foreach {
      case (n, s) =>
        val elemTyp: Option[Type] = detASTTypeFromString(n.replaceAll(".*?<(.*)>.*", "$1"))
        val elems = s.filter(_ != "#undefined").toSeq.map(e => CounterexampleValue.literal(e, elemTyp))
        val value = if (elems.isEmpty) ast.EmptySet(elemTyp.getOrElse(ast.InternalType))() else ast.ExplicitSet(elems)()
        ans +:= CECollection(n, value)
    }
    ans
  }

  /**
    * Generates the multisets of the CE.
    */
  def detMultisets(model: Model): Seq[CECollection] = {
    var res = Map[String, Map[String, Int]]()
    for ((opName, opValues) <- model.entries) {
      if (opName == "MultiSet#Empty") {
        if (opValues.isInstanceOf[MapEntry]) {
          for ((_, v) <- opValues.asInstanceOf[MapEntry].options) {
            res += (v.toString -> Map[String, Int]())
          }
        } else if (opValues.isInstanceOf[ConstantEntry] && opValues.asInstanceOf[ConstantEntry].value != "false" && opValues.asInstanceOf[ConstantEntry].value != "true") {
          res += (opValues.asInstanceOf[ConstantEntry].value -> Map[String, Int]())
        }
      }
      if (opName == "MultiSet#Singleton") {
        if (opValues.isInstanceOf[MapEntry]) {
          for ((k, v) <- opValues.asInstanceOf[MapEntry].options) {
            res += (v.toString -> Map(k(0).toString -> 1))
          }
        }
      }
      if (opName == "MultiSet#Select") {
        if (opValues.isInstanceOf[MapEntry]) {
          for ((k, v) <- opValues.asInstanceOf[MapEntry].options; count <- asInt(v.toString)) {
            if (!k(1).toString.startsWith("T@U!val!") && count != 0) {
              res += (k(0).toString -> res.getOrElse(k(0).toString, Map.empty).updated(k(1).toString, count))
            }
          }
        }
      }
      if (opName == "MultiSet#Card") {
        if (opValues.isInstanceOf[MapEntry]) {
          for ((k, v) <- opValues.asInstanceOf[MapEntry].options) {
            if (v.toString.startsWith("0")) {
              res += (k(0).toString -> Map[String, Int]())
            }
          }
        }
      }
    }
    var tempMap = Map[(String, Seq[String]), String]()
    for ((opName, opValues) <- model.entries) {
      if (opName == "MultiSet#UnionOne") {
        if (opValues.isInstanceOf[MapEntry]) {
          for ((k, v) <- opValues.asInstanceOf[MapEntry].options) {
            tempMap += ((opName, k.map(x => x.toString)) -> v.toString)
          }
        }
      }
    }
    while (!tempMap.isEmpty) {
      for (((opName, k), v) <- tempMap) {
        res.get(k(0)) match {
          case Some(x) =>
            res += (v -> x.updated(k(1), x.getOrElse(k(1), 0)+1))
            tempMap -= ((opName, k))
          case None => //
        }
      }
    }
    for ((opName, opValues) <- model.entries) {
      if (opName == "MultiSet#Union" || opName == "MultiSet#Difference" || opName == "MultiSet#Intersection") {
        if (opValues.isInstanceOf[MapEntry]) {
          for ((k, v) <- opValues.asInstanceOf[MapEntry].options) {
            tempMap += ((opName, k.map(x => x.toString)) -> v.toString)
          }
        }
      }
    }
    while (!tempMap.isEmpty) {
      for (((opName, k), v) <- tempMap) {
        val firstMultiset = res.get(k(0))
        val secondMultiset = res.get(k(1))
        if ((firstMultiset != None) && (secondMultiset != None)) {
          if (opName == "MultiSet#Union") {
            res += (v -> (firstMultiset.get.keySet ++ secondMultiset.get.keySet).map { key =>
              (key -> (firstMultiset.get.getOrElse(key, 0) + secondMultiset.get.getOrElse(key, 0)))
            }.toMap)
            tempMap -= ((opName, k))
          } else if (opName == "MultiSet#Intersection") {
            res += (v -> (firstMultiset.get.keySet & secondMultiset.get.keySet).map { key =>
              key -> Math.min(firstMultiset.get.get(key).get, secondMultiset.get.get(key).get)
            }.toMap)
            tempMap -= ((opName, k))
          } else if (opName == "MultiSet#Difference") {
            res += (v -> (firstMultiset.get.map { case (key, count) =>
              key -> (count - secondMultiset.get.getOrElse(key, 0))
            }.filter(_._2 > 0) ++ secondMultiset.get.filter { case (key, _) =>
              !firstMultiset.get.contains(key)
            }))
            tempMap -= ((opName, k))
          }
        }
      }
    }
    var ans = Seq[CECollection]()
    res.foreach {
      case (n, s) =>
        val elemTyp: Option[Type] = detASTTypeFromString(n.replaceAll(".*?<(.*)>.*", "$1"))
        val elems = s.toSeq.flatMap { case (e, count) => Seq.fill(count)(CounterexampleValue.literal(e, elemTyp)) }
        val value = if (elems.isEmpty) ast.EmptyMultiset(elemTyp.getOrElse(ast.InternalType))() else ast.ExplicitMultiset(elems)()
        ans +:= CECollection(n, value)
    }
    ans
  }

  /**
    * Reconstructs map values from the Boogie model, analogously to [[detSets]]. A map is built up
    * from the empty map `Map#Empty` by a chain of `Map#Build(m, k, v)` operations, each of which
    * adds (or overwrites) the binding k -> v. Boogie map value ids carry no type information, so the
    * key/value literals are inferred.
    */
  def detMaps(model: Model): Seq[CECollection] = {
    var res = Map[String, scala.collection.immutable.Map[String, String]]()
    // Seed empty maps: Map#Empty is the empty map for some key/value type (its arguments are the
    // type parameters, which we ignore), and any map whose cardinality is zero is empty as well.
    for ((opName, opValues) <- model.entries) {
      if (opName == "Map#Empty") {
        opValues match {
          case me: MapEntry => for ((_, v) <- me.options) res += (v.toString -> scala.collection.immutable.Map.empty)
          case ce: ConstantEntry if ce.value != "false" && ce.value != "true" => res += (ce.value -> scala.collection.immutable.Map.empty)
          case _ =>
        }
      }
      if (opName == "Map#Card") {
        opValues match {
          case me: MapEntry => for ((k, v) <- me.options) if (v.toString.startsWith("0")) res += (k(0).toString -> scala.collection.immutable.Map.empty)
          case _ =>
        }
      }
    }
    // Collect the build facts Map#Build(base, key, value) = result.
    var tempMap = Map[Seq[String], String]()
    for ((opName, opValues) <- model.entries) {
      if (opName == "Map#Build") {
        opValues match {
          case me: MapEntry => for ((k, v) <- me.options) tempMap += (k.map(x => x.toString) -> v.toString)
          case _ =>
        }
      }
    }
    // Apply builds to a fixpoint: a result map becomes known as soon as its base map is known.
    var progress = true
    while (tempMap.nonEmpty && progress) {
      progress = false
      for ((k, v) <- tempMap) {
        res.get(k(0)) match {
          case Some(base) =>
            res += (v -> base.updated(k(1), k(2)))
            tempMap -= k
            progress = true
          case None => //
        }
      }
    }
    // Maps that are not built from a Map#Build chain (e.g. a bare parameter constrained only via
    // `m[k] == v` / `k in domain(m)`) have no entry above. Reconstruct them from `Map#Domain(m)` (a
    // set) and `Map#Elements(m)` (the underlying [K]V map): a two-argument `MapType*Select(setId, k)
    // == true` marks k as a domain key, and `MapType*Select(elemsId, k)` gives its value. Only keys
    // in the domain that also have a value are shown (analogous to a partial set listing known
    // members). The Boogie map-type numbering is program-dependent, so all `MapType*Select`
    // functions are scanned.
    val mapDomain = model.entries.get("Map#Domain") match {
      case Some(me: MapEntry) => me.options.collect { case (k, v) if k.nonEmpty => (k(0).toString, v.toString) }
      case _ => Map.empty[String, String]
    }
    if (mapDomain.nonEmpty) {
      val mapElements = model.entries.get("Map#Elements") match {
        case Some(me: MapEntry) => me.options.collect { case (k, v) if k.nonEmpty => (k(0).toString, v.toString) }
        case _ => Map.empty[String, String]
      }
      var setMembers = Map[String, Set[String]]()
      var selectVals = Map[(String, String), String]()
      for ((opName, opValues) <- model.entries if opName.startsWith("MapType") && opName.endsWith("Select")) {
        opValues match {
          case me: MapEntry => for ((k, v) <- me.options if k.length == 2) {
            selectVals += ((k(0).toString, k(1).toString) -> v.toString)
            if (isTrueValue(v.toString, model)) setMembers += (k(0).toString -> (setMembers.getOrElse(k(0).toString, Set.empty) + k(1).toString))
          }
          case _ =>
        }
      }
      for ((mapId, domainSetId) <- mapDomain if !res.contains(mapId)) {
        val elemsMapId = mapElements.getOrElse(mapId, "")
        val entries = setMembers.getOrElse(domainSetId, Set.empty).flatMap(key =>
          selectVals.get((elemsMapId, key)).map(value => key -> value)).toMap
        res += (mapId -> entries)
      }
    }
    var ans = Seq[CECollection]()
    res.foreach {
      case (n, m) =>
        val maplets: Seq[ast.Exp] = m.toSeq.map { case (k, v) =>
          ast.Maplet(CounterexampleValue.literal(decodeBoxedValue(k, model), None),
                     CounterexampleValue.literal(decodeBoxedValue(v, model), None))()
        }
        val value = if (maplets.isEmpty) ast.EmptyMap(ast.InternalType, ast.InternalType)()
                    else ast.ExplicitMap(maplets)()
        ans +:= CECollection(n, value)
    }
    ans
  }

  /**
    * Boogie boxes values of a generic type as opaque `T@U` constants. The model records the
    * correspondence for the primitive Viper types via the unboxing functions `U_2_int`/`U_2_bool`/
    * `U_2_real` and the boxing functions `int_2_U`/`bool_2_U`. This decodes a boxed value to its
    * underlying literal string when the model records it, in either direction. Only the primitive
    * types are handled: references and domain values have no unboxing function (a reference's boxed
    * constant is itself its identity), so they are intentionally left as their opaque id. Values
    * that are already literals, or that cannot be decoded, are returned unchanged.
    */
  def decodeBoxedValue(v: String, model: Model): String = {
    if (!v.startsWith("T@U!")) return v
    for (fn <- Seq("U_2_int", "U_2_bool", "U_2_real")) {
      model.entries.get(fn) match {
        case Some(me: MapEntry) =>
          me.options.collectFirst { case (k, r) if k.length == 1 && k(0).toString == v => r.toString }
            .foreach(decoded => return decoded)
        case _ =>
      }
    }
    for (fn <- Seq("int_2_U", "bool_2_U", "real_2_U")) {
      model.entries.get(fn) match {
        case Some(me: MapEntry) =>
          me.options.collectFirst { case (k, r) if k.length == 1 && r.toString == v => k(0).toString }
            .foreach(decoded => return decoded)
        case _ =>
      }
    }
    v
  }

  /** Whether a set-membership select value denotes `true`, also decoding a boxed boolean. */
  def isTrueValue(v: String, model: Model): Boolean = v == "true" || decodeBoxedValue(v, model) == "true"

  def detASTTypeFromString(typ: String): Option[Type] = {
    typ match {
      case "Int" => Some(ast.Int)
      case "Bool" => Some(ast.Bool)
      case "Perm" => Some(ast.Perm)
      case "Ref" => Some(ast.Ref)
      case _ => None
    }
  }

  /**
    * Takes the counterexample model received from the SMT solver and restructures it.
    */
  def buildNewModel(originalEntries: Map[String, ModelEntry]): Map[Seq[String], String] = {
    var newEntriesMapping = Map[Seq[String], String]()
    for ((key, value) <- originalEntries) {
      if (value.isInstanceOf[ConstantEntry]) {
        val valConstEntry = value.asInstanceOf[ConstantEntry]
        newEntriesMapping += (Seq(key) -> valConstEntry.toString)
      } else if (value.isInstanceOf[MapEntry]) {
        val tempMapping = value.asInstanceOf[MapEntry].options
        for ((keyTM, valueTM) <- tempMapping) {
          val tempSeq = (keyTM.map(x => x.toString))
          if (tempSeq.contains("else")) {
            //
          } else {
            newEntriesMapping += (Seq(key) ++ tempSeq -> valueTM.toString)
          }
        }
      } else if (value.isInstanceOf[ApplicationEntry]) {
        val applEntry = value.asInstanceOf[ApplicationEntry]
        newEntriesMapping += (Seq(key) -> applEntry.toString)
      } else if (value.toString != UnspecifiedEntry.toString) {
        println("error in buildNewModel")
      }
    }
    newEntriesMapping
  }

  /**
    * Gather all the heap and mask states from the model. Then, combine them into heap instances (=> mask state + heap state)
    * and order them.
    */
  def oldAndReturnHeapMask(workingModel: Map[Seq[String], String], labels: Seq[Declaration]): (Map[String, (String, String)], Seq[(String, String)]) = {
    // Collect the Heap@ instances (name -> value id) so that getAllFunctions can display heap-typed
    // function arguments by their Boogie name instead of the raw model value id.
    val heapInstances = workingModel.collect { case (k, v) if k(0).startsWith("Heap@") => (k(0), v) }.toSeq

    var labelsHeapMask = Map[String, (String, String)]()

    // The (heap, mask) for each label state is read directly from Boogie's model view, captured via
    // {:captureState} attributes: the pre-state under "old" (initOldState) and the state at the
    // failing point under "current" (assumeGoodState). BoogieInterface injects these as flat
    // `__captureState__old/current__Heap/Mask` model entries. Explicit label statements store their
    // heap/mask in LabelNHeap/LabelNMask.
    for (h <- workingModel.get(Seq("__captureState__old__Heap")); m <- workingModel.get(Seq("__captureState__old__Mask")))
      labelsHeapMask += ("old" -> (h, m))
    for (l <- labels) {
      l match {
        case ast.Label(n, _) =>
          val lhi = "Label" + n + "Heap"
          val lmi = "Label" + n + "Mask"
          if (workingModel.contains(Seq(lhi)) && workingModel.contains(Seq(lmi))) {
            labelsHeapMask += (n -> (workingModel.get(Seq(lhi)).get, workingModel.get(Seq(lmi)).get))
          }
        case _ => //
      }
    }
    for (h <- workingModel.get(Seq("__captureState__current__Heap")); m <- workingModel.get(Seq("__captureState__current__Mask")))
      labelsHeapMask += ("return" -> (h, m))

    (labelsHeapMask, heapInstances)
  }

  /**
    * Determines all the heap resources by iterating through the heap instances: Check all the "MapType0Select" function
    * for the heap state of the heap instance and check the "MapType0Select" function for the mask state of the heap
    * instance. Then gather all the heap resources that occur in both functions for a specific heap instance.
    * @param MapType0Select Mappings from a heap state, a reference and a field to a value.
    * @param MapType0Select Mappings from a mask state, a reference and a field to a permission.
    * The fields in these mappings can also be identifiers for a predicate or a magic wand.
    */
  def detHeaps(opMapping: Map[Seq[String], String], model: Model, hmLabels: Map[String, (String, String)], program: Program): Seq[(String, RawHeap)] = {
    val predByName = program.predicatesByName
    var heapOp = Map[Seq[String], String]()
    var maskOp = Map[Seq[String], String]()
    var qpMaskSet = Set[String]()
    for ((key, value) <- opMapping) {
      if (key(0).startsWith("MapType0Select")) {
        heapOp += (key -> value)
      } else if (key(0).startsWith("MapType1Select")) {
        maskOp += (key -> value)
      } else if (key(0).startsWith("QPMask@")) {
        qpMaskSet += value
      }
    }
    // Look predicates up under their Boogie name (Carbon's name counter may have suffixed the Viper
    // name, e.g. "P" -> "P_1"); see viperToBoogieNames.
    val boogieNames = viperToBoogieNames(model)
    var predContentMap = Map[String, Seq[String]]()
    var predicateFinder = Map[String, String]()
    for (predName <- program.predicates.map(x => x.name)) {
      val predEntry = model.entries.getOrElse(boogieNames.getOrElse(predName, predName), ConstantEntry(""))
      if (predEntry.isInstanceOf[MapEntry] && !predEntry.asInstanceOf[MapEntry].options.isEmpty) {
        for ((predContent, predId) <- predEntry.asInstanceOf[MapEntry].options) {
          predContentMap += (predId.toString -> predContent.map(x => x.toString))
          predicateFinder += (predId.toString -> predName)
        }
      }
    }
    var mwContentMap = Map[String, Seq[String]]()
    for ((k,v) <- model.entries) {
      if (k == "wand" || (k.startsWith("wand" ++ "_") && !k.contains("@"))) {
        if (v.isInstanceOf[MapEntry] && !v.asInstanceOf[MapEntry].options.isEmpty) {
          for ((mwContent, mwId) <- v.asInstanceOf[MapEntry].options) {
            mwContentMap += (mwId.toString -> mwContent.map(x => x.toString))
          }
        }
      }
    }
    val permMap = model.entries.get("U_2_real").get.asInstanceOf[MapEntry].options
    // Map each field's Boogie model value-id to its Viper name, so that (raw) heap entries can be
    // reported by field name rather than by the opaque id (matching Silicon's raw output).
    val fieldIdToName: Map[String, String] = (for {
      fie <- program.fields
      (key, value) <- opMapping.toSeq
      if key(0) == boogieNames.getOrElse(fie.name, fie.name)
    } yield value -> fie.name).toMap
    var res = Seq[(String, RawHeap)]()
    for ((labelName, (labelHeap, labelMask)) <- hmLabels) {
      var heapEntrySet = Set[RawHeapEntry]()
      val heapStore = model.entries.get("MapType0Store").get.asInstanceOf[MapEntry].options
      val maskStore = model.entries.get("MapType1Store").get.asInstanceOf[MapEntry].options
      val heapMap = recursiveBuildHeapMask(heapStore, labelHeap, Map.empty)
      val maskMap = recursiveBuildHeapMask(maskStore, labelMask, Map.empty)
      val commonKeys = heapMap.keys.toSet.intersect(maskMap.keys.toSet)
      for (ck <- commonKeys) {
        val value = heapMap.get(ck).get
        val perm = maskMap.get(ck).get
        val tempPerm: Option[Rational] = detHeapEntryPermission(permMap, perm._1)
        val typ: HeapEntryType = detHeapType(model, qpMaskSet, ck(1), perm._2)
        if (typ == FieldType || typ == QPFieldType) {
          heapEntrySet += RawHeapEntry(Seq(ck(0)), Seq(ck(1)), value._1, tempPerm, typ, None)
        } else if (typ == PredicateType || typ == QPPredicateType) {
          heapEntrySet += RawHeapEntry(Seq(ck(0), ck(1)), predContentMap.get(ck(1)).getOrElse(Seq()), value._1, tempPerm, typ, Some(evalInsidePredicate(value._1, ck(1), predicateFinder, predByName, model)))
        } else if (typ == MagicWandType || typ == QPMagicWandType) {
          heapEntrySet += RawHeapEntry(Seq(ck(0), ck(1)), predContentMap.get(ck(1)).getOrElse(Seq()), value._1, tempPerm, typ, None)
        }
      }
      // Add every permission entry of this label's mask (from MapType1Select) that the store-based
      // pass above didn't already cover, taking the value from this label's heap. Since the label's
      // (heap, mask) is the exact captured state, there is no need to walk older mask versions.
      for ((maskKey, perm) <- maskOp) {
        val reference = maskKey(2)
        val field = maskKey(3)
        if (maskKey(1) == labelMask && !heapEntrySet.exists(bhe =>
              (bhe.reference.nonEmpty && bhe.field.nonEmpty && bhe.reference(0) == reference && bhe.field(0) == field) ||
                (bhe.reference.length > 1 && bhe.reference(0) == reference && bhe.reference(1) == field))) {
          val tempPerm: Option[Rational] = detHeapEntryPermission(permMap, perm)
          val typ: HeapEntryType = detHeapType(model, qpMaskSet, field, labelMask)
          val value = heapOp.getOrElse(Seq("MapType0Select", labelHeap, reference, field), "#undefined")
          if (typ == FieldType || typ == QPFieldType) {
            heapEntrySet += RawHeapEntry(Seq(reference), Seq(field), value, tempPerm, typ, None)
          } else if (typ == PredicateType || typ == QPPredicateType) {
            // This label's heap version may not record the predicate's snapshot (e.g. it was folded
            // in a different version). A folded predicate's snapshot frame is invariant, so fall back
            // to any heap version that does record it, otherwise the inside-field values are lost.
            val predSnap = if (value != "#undefined") value else
              heapOp.collectFirst { case (Seq("MapType0Select", _, r, f), v) if r == reference && f == field && v != "#undefined" => v }.getOrElse("#undefined")
            val insidePred = if (predSnap == "#undefined") Map[ast.Exp, ModelEntry]() else evalInsidePredicate(predSnap, field, predicateFinder, predByName, model)
            heapEntrySet += RawHeapEntry(Seq(reference, field), predContentMap.getOrElse(field, Seq()), predSnap, tempPerm, typ, Some(insidePred))
          } else if (typ == MagicWandType || typ == QPMagicWandType) {
            heapEntrySet += RawHeapEntry(Seq(reference, field), mwContentMap.getOrElse(field, Seq()), value, tempPerm, typ, None)
          }
        }
      }
      // Report field entries by field name instead of the opaque model value-id (the dedup above is
      // done on ids, so this resolution happens afterwards).
      val namedEntries = heapEntrySet.map {
        case bhe if (bhe.het == FieldType || bhe.het == QPFieldType) && bhe.field.nonEmpty =>
          bhe.copy(field = Seq(fieldIdToName.getOrElse(bhe.field(0), bhe.field(0))))
        case bhe => bhe
      }
      res +:= (labelName, RawHeap(namedEntries))
    }
    res
  }

  /**
    * Recovers the values of the fields held *inside* a (non-abstract) predicate from its snapshot
    * frame, mirroring Silicon's approach. Carbon frames only the resource (heap-dependent) conjuncts
    * of the body, right-associatively combined via `CombineFrames`; pure conjuncts get no frame slot.
    * A field access's value is its frame fragment resolved through `FrameFragment`; a nested predicate
    * or quantified permission is not decomposed (but must not cause a crash).
    */
  def evalInsidePredicate(insId: String, predId: String, predicateFinder: Map[String, String], predByName: scala.collection.immutable.Map[String, Predicate], model: Model): Map[ast.Exp, ModelEntry] = {
    (model.entries.get("FrameFragment"), model.entries.get("CombineFrames")) match {
      case (Some(fa: MapEntry), Some(fc: MapEntry)) =>
        predicateFinder.get(predId).flatMap(predByName.get).filterNot(_.isAbstract).flatMap(_.body) match {
          case Some(body) => collectInsideValues(body, insId, fc.options.map(_.swap), fa.options.map(_.swap), scala.collection.immutable.Map.empty)
          case None => scala.collection.immutable.Map.empty
        }
      case _ => scala.collection.immutable.Map.empty
    }
  }

  /**
    * Walks a predicate body (or a sub-assertion of it) alongside the snapshot frame representing it,
    * collecting the value of every accessible field. Only resource conjuncts occupy frame slots, so
    * the body's resource conjuncts are matched, in order, against the leaves of the right-nested frame.
    */
  def collectInsideValues(assertion: ast.Exp, frameId: String,
                          combineMap: Map[ValueEntry, Seq[ValueEntry]],
                          assignMap: Map[ValueEntry, Seq[ValueEntry]],
                          acc: Map[ast.Exp, ModelEntry]): Map[ast.Exp, ModelEntry] = {
    assertion.topLevelConjuncts.filter(containsResource) match {
      case Seq() => acc
      case Seq(single) => extractResource(single, frameId, combineMap, assignMap, acc)
      case resConjuncts =>
        resConjuncts.zip(frameLeaves(frameId, combineMap, resConjuncts.length)).foldLeft(acc) {
          case (lookup, (conjunct, leaf)) => extractResource(conjunct, leaf, combineMap, assignMap, lookup)
        }
    }
  }

  private def extractResource(conjunct: ast.Exp, frameId: String,
                              combineMap: Map[ValueEntry, Seq[ValueEntry]],
                              assignMap: Map[ValueEntry, Seq[ValueEntry]],
                              acc: Map[ast.Exp, ModelEntry]): Map[ast.Exp, ModelEntry] = conjunct match {
    case ast.FieldAccessPredicate(fa, _) =>
      val value = detInsideValue(assignMap, frameId)
      // an unresolved frame id (e.g. the snapshot of a nested resource) does not denote a field value
      acc + (fa -> (if (value.startsWith("T@U!val!") || value.startsWith("(T@U!val!")) ConstantEntry("#undefined") else ConstantEntry(value)))
    case ast.Implies(guard, inner) =>
      if (evalExp(guard, acc)) collectInsideValues(inner, frameId, combineMap, assignMap, acc) else acc
    case ast.CondExp(cond, thn, els) =>
      if (evalExp(cond, acc)) collectInsideValues(thn, frameId, combineMap, assignMap, acc)
      else collectInsideValues(els, frameId, combineMap, assignMap, acc)
    case _ => acc // nested predicate, magic wand or quantified permission: not decomposed
  }

  /** True if `e` mentions any resource (an accessibility predicate or a magic wand). */
  private def containsResource(e: ast.Exp): Boolean =
    // note: MagicWand extends AccessPredicate, so wands are covered by this case too
    e.deepCollect { case _: ast.AccessPredicate => () }.nonEmpty

  /** The `n` frame leaves of a right-nested `CombineFrames` tree rooted at `frameId`. */
  private def frameLeaves(frameId: String, combineMap: Map[ValueEntry, Seq[ValueEntry]], n: Int): Seq[String] = {
    if (n <= 1) Seq(frameId)
    else combineMap.get(ConstantEntry(frameId)) match {
      case Some(pair) if pair.length == 2 => pair.head.toString +: frameLeaves(pair(1).toString, combineMap, n - 1)
      case _ => Seq(frameId) // frame not combined as expected: stop without crashing
    }
  }

  def evalExp(exp: ast.Exp, lookup: scala.collection.immutable.Map[ast.Exp, ModelEntry]): Boolean = exp match {
    case ast.NeCmp(left, right) => !lookup.getOrElse(left, left.toString).toString.equalsIgnoreCase(lookup.getOrElse(right, right.toString).toString)
    case ast.EqCmp(left, right) => (lookup.getOrElse(left, ConstantEntry(left.toString)).toString.equalsIgnoreCase(lookup.getOrElse(right, ConstantEntry(right.toString)).toString))
    case _ => false
  }

  def detInsideValue(framesAssign: Map[ValueEntry, Seq[ValueEntry]], entry: String): String = {
    if (framesAssign.contains(ConstantEntry(entry))) {
      detInsideValue(framesAssign, framesAssign.get(ConstantEntry(entry)).get(0).toString)
    } else {
      entry
    }
  }

  /**
    * Determine the type of a heap resource.
    */
  def detHeapType(model: Model, qpMaskSet: Set[String], id: String, maskId: String): HeapEntryType = {
    var predIdSet = Set[String]()
    if (model.entries.get("IsPredicateField").get.isInstanceOf[MapEntry]) {
      for ((k, v) <- model.entries.get("IsPredicateField").get.asInstanceOf[MapEntry].options) {
        if (v.toString == "true") {
          predIdSet += k(0).toString
        }
      }
    }
    var mwIdSet = Set[String]()
    if (model.entries.get("IsWandField").get.isInstanceOf[MapEntry]) {
      for ((k, v) <- model.entries.get("IsWandField").get.asInstanceOf[MapEntry].options) {
        if (v.toString == "true") {
          mwIdSet += k(0).toString
        }
      }
    }
    var typ: HeapEntryType = FieldType
    if (predIdSet.contains(id)) {
      if (qpMaskSet.contains(maskId)) {
        typ = QPPredicateType
      } else {
        typ = PredicateType
      }
    } else if (mwIdSet.contains(id)) {
      if (qpMaskSet.contains(maskId)) {
        typ = QPMagicWandType
      } else {
        typ = MagicWandType
      }
    } else {
      if (qpMaskSet.contains(maskId)) {
        typ = QPFieldType
      }
    }
    typ
  }

  def detHeapEntryPermission(permMap: Map[scala.collection.immutable.Seq[ValueEntry], ValueEntry], perm: String): Option[Rational] = {
    for ((s, ve) <- permMap) {
      if (s(0).toString == perm) {
        return Some(realToRational(ve))
      }
    }
    None
  }

  /** Converts a Boogie real value (as it appears in the U_2_real map) to an exact rational. */
  def realToRational(ve: ValueEntry): Rational = ve match {
    case ConstantEntry(v) => parseDecimal(v)
    case ApplicationEntry("/", Seq(num, den)) => realToRational(num) / realToRational(den)
    case ApplicationEntry("-", Seq(arg)) => -realToRational(arg)
    case _ => Rational.zero
  }

  /** Parses a decimal literal ("1.0", "0.5", "3") to an exact rational without truncating. */
  def parseDecimal(v: String): Rational = {
    try {
      val bd = BigDecimal(v.trim)
      if (bd.scale <= 0) Rational.apply(bd.toBigInt, BigInt(1))
      else Rational.apply(bd.bigDecimal.unscaledValue(), BigInt(10).pow(bd.scale))
    } catch {
      case _: Throwable => Rational.zero
    }
  }

  def recursiveBuildHeapMask(inputMap: Map[scala.collection.immutable.Seq[ValueEntry], ValueEntry], s: String, resultMap: Map[Seq[String], (String, String)]): Map[Seq[String], (String, String)] = {
    val entries: Iterable[(Seq[ValueEntry], ValueEntry)] = inputMap.collect {
      case (key, value) if value.toString == s && key.length >= 3 => (key, value)
    }
    if (entries.isEmpty) {
      return resultMap
    }
    entries.foldLeft (resultMap) {
      case (accMap, (entry, value)) =>
        val newStartString = entry(0)
        val newKey = entry.tail.init.map(x => x.toString)
        var newResultMap = accMap
        if (!accMap.contains(newKey)) {
          newResultMap += (newKey -> (entry.last.toString, value.toString))
        }
        recursiveBuildHeapMask(inputMap, newStartString.toString, newResultMap)
    }
  }

  /**
    * Extracts domains from a program. Only the ones that are used in the program... no generics.
    * It also extracts all instances (translates the generics to concrete values).
    */
  def getAllDomains(model: Model, program: ast.Program): Seq[BasicDomainEntry] = {
    val boogieNames = viperToBoogieNames(model)
    val domains = program.collect {
      case a: ast.Domain => a
    }
    val concreteDoms = program.collect {
      case ast.DomainType(n, map) => (n, map)
      case d: ast.DomainFuncApp => (d.domainName, d.typVarMap)
    }.filterNot(x => containsTypeVar(x._2.values.toSeq)).toSet
    val doms = domains.flatMap(x => if (x.typVars == Nil) Seq((x, Map.empty[ast.TypeVar, ast.Type])) else concreteDoms.filter(_._1 == x.name).map(y => (x, y._2))) // changing the typevars to the actual ones
    doms.map(x => {
      val types = try {
        x._1.typVars.map(x._2)
      } catch {
        case _: Throwable => Seq()
      }
      val translatedFunctions = x._1.functions.map(y => detFunction(model, y, x._2, Seq(), program, false, boogieNames))
      BasicDomainEntry(x._1.name, types, translatedFunctions)
    }).toSeq
  }

  def containsTypeVar(s: Seq[ast.Type]): Boolean = s.exists(x => x.isInstanceOf[ast.TypeVar])

  /**
    * Extract all the functions occuring inside of a domain.
    */
  /**
    * Inverts [[PrettyPrinter.backMap]] (Boogie name -> Viper name) over the names that actually
    * occur in this model, giving each Viper name the Boogie name under which it appears here. This
    * is needed because Carbon's global namespace counter may suffix a name differently across runs
    * (e.g. the Viper function `foo` becomes the Boogie name `foo` or `foo_1`), so model entries must
    * be looked up via this map rather than by the raw Viper name. Only one Boogie name per Viper
    * name occurs in a given model, so the inversion is unambiguous.
    * Additionally, Boogie itself may rename a global name that clashes with one of its internal names
    * by appending "@@" and a number (e.g. the field `x` appears as `x@@8` in the model), so that
    * suffix is stripped before looking the name up.
    */
  def viperToBoogieNames(model: Model): Map[String, String] =
    model.entries.keys.flatMap(k => {
      val boogieName = k.indexOf("@@") match {
        case -1 => k
        case i => k.substring(0, i)
      }
      PrettyPrinter.backMap.get(boogieName).map(_ -> k)
    }).toMap

  def getAllFunctions(model: Model, program: ast.Program, heapInstances: Seq[(String, String)]): Seq[BasicFunctionEntry] = {
    val funcs = program.collect {
      case f: ast.Function => f
    }
    val boogieNames = viperToBoogieNames(model)
    funcs.map(x => detFunction(model, x, Map.empty, heapInstances, program, true, boogieNames)).toSeq
  }

  /**
    * Determine all the inputs and outputs combinations of a function occruing the counterexample model.
    */
  def detFunction(model: Model, func: ast.FuncLike, @unused genmap: scala.collection.immutable.Map[ast.TypeVar, ast.Type], heapInst: Seq[(String, String)], @unused program: ast.Program, hd: Boolean, boogieNames: Map[String, String]): BasicFunctionEntry = {
    val fname = func.name
    val resTyp: ast.Type = func.typ
    val argTyp: Seq[ast.Type] = func.formalArgs.map(x => x.typ)
    // Look the function up in the model under its Boogie name (see viperToBoogieNames): Carbon's
    // global name counter may have suffixed the Viper name (e.g. "foo" -> "foo_1"), so looking up
    // the raw Viper name would miss the function's interpretation.
    model.entries.get(boogieNames.getOrElse(fname, fname)) match {
      case Some(MapEntry(m, els)) =>
        var options = Map[Seq[String], String]()
        if (hd) {
          for ((k, v) <- m) {
            var hName = k.head.toString
            for ((h, i) <- heapInst) {
              if (i == hName) {
                hName = h
              }
            }
            options += (Seq(hName) ++ k.tail.map(x => x.toString) -> v.toString)
          }
        } else {
          for ((k, v) <- m) {
            options += (k.map(x => x.toString) -> v.toString)
          }
        }
        BasicFunctionEntry(fname, argTyp, resTyp, options, els.toString)
      case Some(ConstantEntry(t)) => BasicFunctionEntry(fname, argTyp, resTyp, Map.empty, t)
      case Some(ApplicationEntry(n, args)) => BasicFunctionEntry(fname, argTyp, resTyp, Map.empty, ApplicationEntry(n, args).toString)
      case Some(x) => BasicFunctionEntry(fname, argTyp, resTyp, Map.empty, x.toString)
      case None => BasicFunctionEntry(fname, argTyp, resTyp, Map.empty, "#undefined")
    }
  }

}

object CarbonResolvedCounterexample {
  /**
    * Combine a local variable with its ast node.
    */
  def detStore(store: Seq[Declaration], variables: Seq[CEVariable], collections: Seq[CECollection]): (StoreCounterexample, Map[String, (String, Int)]) = {
    var refOccurences = Map[String, (String, Int)]()
    var ans = Seq[StoreEntry]()
    for (k <- store) {
      if (k.isInstanceOf[ast.LocalVarDecl]) {
        val v = k.asInstanceOf[ast.LocalVarDecl]
        for (vari <- variables) {
          if (v.name == vari.name) {
            if (v.typ == ast.Ref) {
              if (refOccurences.get(vari.value.toString).isDefined) {
                val (n, i) = refOccurences.get(vari.value.toString).get
                if (n != v.name) {
                  refOccurences += (vari.value.toString -> (v.name, i + 1))
                }
              } else {
                refOccurences += (vari.value.toString -> (v.name, 1))
              }
            }
            var found = false
            for (coll <- collections) {
              if (vari.value.toString == coll.id) {
                ans +:= StoreEntry(ast.LocalVar(v.name, v.typ)(), coll.value)
                found = true
              }
            }
            if (!found) {
              ans +:= StoreEntry(ast.LocalVar(v.name, v.typ)(), vari.value)
            }
          }
        }
      }
    }
    (StoreCounterexample(ans), refOccurences)
  }

  /**
    * Match the collection type for the "resolved" CE.
    */
  def detTranslationMap(variables: Seq[CEVariable], collections: Seq[CECollection], fields: Map[String, (String, Int)]): Map[String, String] = {
    var namesTranslation = Map[String, String]()
    for (vari <- variables) {
      collections.find(_.id == vari.value.toString) match {
        case Some(coll) =>
          val suffix = vari.typ match {
            case Some(_: ast.SeqType) => " (Seq)"
            case Some(_: ast.SetType) => " (Set)"
            case Some(_: ast.MultisetType) => " (MultiSet)"
            case _ => ""
          }
          namesTranslation += (coll.id -> (vari.name + suffix))
        case None =>
          namesTranslation += (vari.value.toString -> vari.name)
      }
    }
    for ((k, v) <- fields) {
      if (v._2 == 1) {
        namesTranslation += (k -> v._1)
      }
    }
    namesTranslation
  }

  /**
    * Match heap resources to their ast node and translate all identifiers (for fields and references)
    */
  def detHeap(opMapping: Map[Seq[String], String], basicHeap: RawHeap, program: Program, collections: Seq[CECollection], @unused translNames: Map[String, String], model: Model, wandNames: Option[Map[MagicWandStructure.MagicWandStructure, Func]]): HeapCounterexample = {
    // Build a map from each Boogie model value-id to the Viper field or predicate it stands for, by
    // matching the model's function names against the program's field and predicate names. This lets
    // the heap entries below (which reference resources by their model value-id) be linked to their
    // AST resource.
    // Maps a predicate's model value-id to its AST node (fields are resolved by name in detHeaps and
    // looked up directly below, so only predicates need this). Predicates are matched under their
    // Boogie name (which the name counter may have suffixed, e.g. "P" -> "P_1"); see viperToBoogieNames.
    val boogieNames = CarbonRawCounterexample.viperToBoogieNames(model)
    var usedIdent = Map[String, Member]()
    for ((key, value) <- opMapping) {
      for (pred <- program.predicates) {
        if (key(0) == boogieNames.getOrElse(pred.name, pred.name)) {
          usedIdent += (value -> pred)
        }
      }
    }

    var ans = Seq[(Resource, ResolvedHeapEntry)]()
    for (bhe <- basicHeap.rawHeapEntries) {
      bhe.het match {
        case FieldType | QPFieldType=>
          if (!bhe.perm.isDefined || !(bhe.perm.get == Rational.zero)) {
            // Field entries are keyed by field name (resolved in detHeaps), so look the field up by name.
            program.fields.find(_.name == bhe.field(0)) match {
              case Some(fi) =>
                collections.find(_.id == bhe.valueID) match {
                  case Some(coll) =>
                    ans +:= (fi, FieldResolvedEntry(bhe.reference.head, fi.name, coll.value, bhe.perm, fi.typ, bhe.het))
                  case None =>
                    ans +:= (fi, FieldResolvedEntry(bhe.reference.head, fi.name, CounterexampleValue.literal(bhe.valueID, Some(fi.typ)), bhe.perm, fi.typ, bhe.het))
                }
              case None =>
                println(s"Could not find a field node for: ${bhe.toString}")
            }
          }
        case PredicateType | QPPredicateType =>
          usedIdent.get(bhe.reference(1)) match {
            case Some(p) =>
              val pr = p.asInstanceOf[Predicate]
              val argExps = bhe.field.zip(pr.formalArgs).map { case (v, fa) => CounterexampleValue.literal(v, Some(fa.typ)) }
              ans +:= (pr, PredResolvedEntry(pr.name, argExps, bhe.perm, bhe.insidePredicate, bhe.het))
            case None =>
              println(s"Could not find a predicate node for: ${bhe.toString}")
          }
        case MagicWandType | QPMagicWandType =>
          val argValues = bhe.field // TODO translNames: .map(x => translNames.getOrElse(x, x))
          for ((mw, idx) <- program.magicWandStructures.zipWithIndex) {
            val resource: Resource = if (idx == 0) mw.res(program) else mw
            // The Boogie name of the wand function is subject to name drift (e.g. "wand_1"), so look
            // it up via the wand shapes rather than assuming the default "wand"/"wand_N" name.
            val wandName = wandNames.flatMap(_.get(mw)).map(_.name.name).getOrElse(if (idx == 0) "wand" else "wand_" ++ idx.toString)
            val instances = model.entries.get(wandName).collect { case MapEntry(opts, _) => opts }.getOrElse(scala.collection.immutable.Map.empty)
            if (instances.exists(_._2.toString == bhe.reference(1))) {
              ans +:= (resource, WandResolvedEntry.fromStructure(mw, argValues, bhe.perm, bhe.het, program))
            }
          }
        case _ => println("This type of heap entry could not be matched correctly!")
      }
    }
    HeapCounterexample(ans)
  }

  def detTranslatedDomains(domEntries: Seq[BasicDomainEntry], namesMap: Map[String, String]) : Seq[BasicDomainEntry] = {
    domEntries.map(de => BasicDomainEntry(de.name, de.types, detTranslatedFunctions(de.functions, namesMap)))
  }

  def detTranslatedFunctions(funEntries: Seq[BasicFunctionEntry], namesMap: Map[String, String]) : Seq[BasicFunctionEntry] = {
    funEntries.map(bf => detNameTranslationOfFunction(bf, namesMap))
  }

  def detNameTranslationOfFunction(fun: BasicFunctionEntry, namesMap: Map[String, String]) : BasicFunctionEntry = {
    var tempMap = Map[String, String]()
    for ((k,v) <- namesMap) {
      if (k.startsWith("T@U!val!")) {
        tempMap += (k -> v)
      }
    }
    val translatedFun = fun.options.map { case (in, out) =>
      (in.map(intName => tempMap.getOrElse(intName, intName)), tempMap.getOrElse(out, out))
    }
    val translatedEls = tempMap.getOrElse(fun.default, fun.default)
    BasicFunctionEntry(fun.fname, fun.argtypes, fun.returnType, translatedFun, translatedEls)
  }

  def transformRawCounterexample(e: AbstractError, names: Map[String, Map[String, String]], program: Program, wandNames: Option[Map[MagicWandStructure.MagicWandStructure, Func]]): Unit = {
    if (e.isInstanceOf[VerificationError] && ErrorMemberMapping.mapping.contains(e.asInstanceOf[VerificationError].readableMessage(true, true))) {
      e.asInstanceOf[VerificationError].failureContexts = scala.collection.immutable.Seq(FailureContextImpl(Some(CarbonResolvedCounterexample(e, names, program, wandNames).rawCE)))
    }
  }

  def transformResolvedCounterexample(e: AbstractError, names: Map[String, Map[String, String]], program: Program, wandNames: Option[Map[MagicWandStructure.MagicWandStructure, Func]]): Unit = {
    if (e.isInstanceOf[VerificationError] && ErrorMemberMapping.mapping.contains(e.asInstanceOf[VerificationError].readableMessage(true, true))) {
      e.asInstanceOf[VerificationError].failureContexts = scala.collection.immutable.Seq(FailureContextImpl(Some(CarbonResolvedCounterexample(e, names, program, wandNames))))
    }
  }
}