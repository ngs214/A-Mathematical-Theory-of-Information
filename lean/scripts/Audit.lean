import Information
import Lean.Util.CollectAxioms
open Lean Elab Command Meta
set_option maxHeartbeats 0
set_option pp.universes true
set_option pp.proofs true
set_option pp.fullNames true
set_option pp.deepTerms true
set_option pp.maxSteps 1000000

run_cmd do
  let env ← getEnv
  let dst ← IO.FS.Handle.mk "audit-fast.jsonl" .write
  let mut closure : CollectAxioms.State := {}
  let mut names : Array (Name × ConstantInfo) := #[]
  let mut count := 0
  let mut generated : NameSet := {}
  for i in [:env.header.moduleNames.size] do
    let m := env.header.moduleNames[i]!
    unless (`Information).isPrefixOf m do
      IO.println s!"EXTERNAL {m}"
      continue
    IO.println s!"IMPORT {m}"
    for ci in env.header.moduleData[i]!.constants do
      let n := ci.name
      if ci.isUnsafe then
        generated := generated.insert n
        IO.println s!"UNSAFE_GENERATED {m} {n}"
        continue
      names := names.push (m,ci)
      closure := ((CollectAxioms.collect n).run env |>.run closure).2
  for n in generated.toList do
    if closure.visited.contains n then
      throwError "Unsafe helper in logical dependency closure {n}"
  IO.println s!"GENERATED_OUTSIDE_CLOSURE {generated.size}"
  for a in closure.axioms do
    unless #[`propext, `Classical.choice, `Quot.sound].contains a do
      throwError "Unexpected axiom {a}"
  let mut back : NameMap (Array Name) := {}
  for n in closure.visited.toList do
    let some ci := env.checked.get.find? n | throwError "missing dependency {n}"
    for d in ci.getUsedConstantsAsSet.toList do
      back := back.insert d ((back.find? d).getD #[] |>.push n)
  let mut ax : NameMap (Array Name) := {}
  for a in closure.axioms do
    let mut stack := #[a]
    let mut seen : NameSet := {}
    while !stack.isEmpty do
      let n := stack.back!
      stack := stack.pop
      if seen.contains n then continue
      seen := seen.insert n
      ax := ax.insert n ((ax.find? n).getD #[] |>.push a)
      stack := stack ++ (back.find? n).getD #[]
  for (m,ci) in names do
      let n := ci.name
      let axs := (ax.find? n).getD #[]
      for a in axs do
        unless #[`propext, `Classical.choice, `Quot.sound].contains a do
          throwError "Unexpected axiom {a} in {n}"
      let deps := ci.getUsedConstantsAsSet.toList.map toString
      let ty ← liftTermElabM do pure <| toString (← ppExpr ci.type)
      let out := Json.mkObj [("module",toJson m.toString),("name",toJson n.toString),
        ("type",toJson ty),("kernelType",toJson (toString ci.type)),("axioms",toJson (axs.map toString)),("deps",toJson deps)]
      dst.putStrLn out.compress
      count := count + 1
  if count == 0 then throwError "Nothing imported"
  IO.println s!"CHECKED {count}"
