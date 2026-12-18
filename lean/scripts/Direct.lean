import Information
import Lean.Util.CollectAxioms

open Lean Elab Command
set_option maxHeartbeats 0

/- Independent comparison. Invoke Lean's public collector on each individual
   declaration with a fresh visited set each time. -/
run_cmd do
  let env ← getEnv
  let slice := ((← IO.getEnv "AUDIT_SLICE").getD "0").toNat!
  let size := ((← IO.getEnv "AUDIT_SLICES").getD "1").toNat!
  if slice ≥ size then throwError "bad slice"
  let mut pos := 0
  let mut checked := 0
  for i in [:env.header.moduleNames.size] do
    let m := env.header.moduleNames[i]!
    unless (`Information).isPrefixOf m do continue
    for ci in env.header.moduleData[i]!.constants do
      if ci.isUnsafe then continue
      let j := pos
      pos := pos + 1
      unless j % size == slice do continue
      let axs ← collectAxioms ci.name
      for a in axs do
        unless #[`Classical.choice,`Quot.sound,`propext].contains a do
          throwError "Unexpected axiom {a} in {ci.name}"
      let out := Json.mkObj [("module",toJson m.toString),("name",toJson ci.name.toString),
        ("axioms",toJson (axs.map toString))]
      IO.println out.compress
      checked := checked + 1
  if checked == 0 then throwError "No constants"
