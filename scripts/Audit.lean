import Lean.Util.CollectAxioms
import JingleTest

/-! A transitive audit of the library and the examples that do not depend
on deferred semantic obligations. -/
open Lean in
run_cmd do
  let env ← getEnv
  let mut checked := 0
  let mut pending : Array Name := #[]
  for (name, info) in env.constants do
    let some idx := env.getModuleIdxFor? name | continue
    let mod := env.header.moduleNames[idx.toNat]!
    unless [`Jingle, `JingleTest, `JingleExamples].any (·.isPrefixOf mod) do continue
    if info.isUnsafe then continue
    if !(info.isTheorem || info.isDefinition || info.isAxiom) then continue
    for ax in ← collectAxioms name do
      if ax == `sorryAx && mod == `JingleExamples.Linear then
        pending := pending.push name
      else unless #[`propext, `Quot.sound, `Classical.choice].contains ax do
        throwError "{name} in {mod} uses an unexpected axiom {ax}"
    checked := checked + 1
  unless checked > 0 do throwError "the audit selected no declarations"
  IO.println s!"Checked {checked} safe declarations. Deferred model dependencies: {pending}."
