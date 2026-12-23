module

public meta import Jingle.ProofMode.ProofModeM

/-! Failure and backtracking for custom proof procedures. -/
public meta section
namespace Jingle.ProofMode

/-- Try candidates from left to right. A branch returns `none` when a
rule does not match. Restore both Lean state and pending BI goals on a
miss. Restore and propagate diagnostics, including interrupts, on errors.
A successful branch commits its changes. External IO is not rolled back. -/
def ProofModeM.firstMatch? (candidates : List α)
    (attempt : α → ProofModeM (Option β)) : ProofModeM (Option β) := do
  for candidate in candidates do
    let saved ← ProofModeM.saveState
    let result ← try attempt candidate catch error =>
      saved.restore (restoreInfo := true)
      throw error
    if result.isSome then return result
    saved.restore (restoreInfo := true)
  return none

end Jingle.ProofMode
