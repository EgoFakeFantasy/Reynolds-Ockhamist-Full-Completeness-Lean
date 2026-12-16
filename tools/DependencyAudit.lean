import Ockhamist
import Lean

/-! Diagnostic only. This file is not imported by the proof or Audit.
    Emit direct in-project dependencies in every selected transitive
    closure, including private, generated and auxiliary declarations. -/
open Lean Elab Command

run_cmd do
  let roots : List Name := [
    ``Ockhamist.Construction.full_representation,
    ``Ockhamist.Native.full_iff,
    ``Ockhamist.Native.original_full_completeness,
    ``Ockhamist.Native.original_strong_completeness,
    ``Ockhamist.Native.actual_compactness,
    ``Ockhamist.Native.consistent_iff_actually_satisfiable,
    ``Ockhamist.Native.local_consequence_compactness,
    ``Ockhamist.Rays.full_of_zeros,
    ``Ockhamist.Rays.full_representation,
    ``Ockhamist.Native.source_from_premises,
    ``Ockhamist.Native.strong_completeness_simplified,
    ``Ockhamist.Native.original_full_completeness_simplified,
    ``Ockhamist.Native.full_iff_simplified,
    ``Ockhamist.Native.consistent_iff_realised_simplified,
    ``Ockhamist.Native.actual_compactness_simplified,
    ``Ockhamist.Native.local_consequence_compactness_simplified,
    ``Ockhamist.Native.bundled_complete,
    ``Ockhamist.Native.sound,
    ``Ockhamist.Rays.Stage.entry,
    ``Ockhamist.Rays.Stage.limit_extends,
    ``Ockhamist.Native.finite_test,
    ``Ockhamist.Native.source_exists_simplified,
    ``Ockhamist.Native.theory_iff_simplified,
    ``Ockhamist.Rays.Stage.packet,
    ``Ockhamist.Rays.Stage.fresh_separate,
    ``Ockhamist.Rays.Stage.sweep,
    ``Ockhamist.Rays.Stage.preserved,
    ``Ockhamist.Rays.Stage.exhausted,
    ``Ockhamist.Rays.Stage.extend_once,
    ``Ockhamist.Rays.Stage.full_extension,
    ``Ockhamist.Rays.Stage.no_delayed_bypass,
    ``Ockhamist.Rays.Prefix.endpoint_iff,
    ``Ockhamist.Rays.Stage.receiver,
    ``Ockhamist.Rays.Receiver.repair,
    ``Ockhamist.Rays.Stage.trace_maximal,
    ``Ockhamist.Rays.exact_union,
    ``Ockhamist.Construction.zero_from_original,
    ``Ockhamist.Canonical.omitted_receiver]
  let env ← getEnv
  let origin (n : Name) : Option Name := do
    let i ← env.getModuleIdxFor? n
    let m := env.header.moduleNames[i.toNat]!
    guard (m.getRoot == `Ockhamist)
    pure m
  let mut seen : NameSet := {}
  let mut todo := roots
  for n in roots do
    liftIO <| IO.println s!"ROOT\t{n}"
  while !todo.isEmpty do
    let n := todo.head!
    todo := todo.tail!
    if seen.contains n then continue
    seen := seen.insert n
    let some m := origin n | throwError "No project module for {n}"
    let some info := env.find? n | throwError "Unknown constant: {n}"
    let kind := match info with
      | .thmInfo _ => "theorem"
      | .axiomInfo _ => "axiom"
      | .defnInfo _ => "definition"
      | .opaqueInfo _ => "opaque"
      | .inductInfo _ => "inductive"
      | .ctorInfo _ => "constructor"
      | .recInfo _ => "recursor"
      | .quotInfo _ => "quotient"
    let mut line := s!"{m}\t{kind}\t{n}"
    for d in info.getUsedConstantsAsSet do
      if (origin d).isSome then
        line := line ++ "\t" ++ d.toString
        todo := d :: todo
    liftIO <| IO.println line
