/-
Copyright (c) The Iris-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars König, Mario Carneiro, Michael Sammler
Modified for Jingle from Iris-Lean (04b7689c). See NOTICE.
-/
module

public import Jingle.ProofMode.Classes
public import Jingle.ProofMode.Expr
public import Jingle.ProofMode.SynthInstance
public import Jingle.ProofMode.ProofModeM

public section

public meta section

namespace Jingle.ProofMode
open Lean Elab.Tactic Meta Qq BI Jingle.Std Lean.Elab Term

/-- `itrivial` collects tactics to solve trivial Jingle goals. It is used by the `//` specialization
and introduction patterns. One can add new tactics using
```
macro_rules | `(tactic| itrivial) => `(tactic| mytac)
```
-/
syntax "itrivial" : tactic

/--
  `istart` starts the Jingle proof mode.
-/
elab "istart" : tactic => do
  let (mvar, _) ← startProofMode (← getMainGoal)
  replaceMainGoal [mvar]

/--
  `istart prop` starts the Jingle proof mode with a specific BI instance.
-/
elab "istart " colGt prop:term : tactic => do
  let mvar ← getMainGoal
  let customProp ← mvar.withContext do elabType prop >>= (instantiateMVars ·)
  let (mvar, _) ← startProofMode mvar (some customProp)
  replaceMainGoal [mvar]

/--
  `istop` stops the Jingle proof mode by turning the goal back
  into plain entailment.
-/
elab "istop" : tactic => do
  -- parse goal
  let mvar ← getMainGoal
  mvar.withContext do
    let goal ← instantiateMVars <| ← mvar.getType

    -- check if already in proof mode
    let some proofGoal := parseProofGoal? goal | throwError "istop: not in proof mode"
    mvar.setType proofGoal.strip

-- TODO: Is there a more efficient way to implement this?
elab "focusLastProofGoal" colGt tac:tactic : tactic => do
  let goals ← getUnsolvedGoals
  let mut goals_before := []
  let mut proof_goal := []
  let mut goals_after := []
  for g in goals do
    if isProofGoal (← g.getType) then
      goals_before := goals_before ++ proof_goal ++ goals_after
      proof_goal := [g]
      goals_after := []
    else
      goals_after := goals_after ++ [g]
  let [g] := proof_goal
    | throwError "no remaining Jingle goal"
  setGoals [g]
  evalTactic tac
  let goals' ← getUnsolvedGoals
  setGoals (goals_before ++ goals' ++ goals_after)

end ProofMode

end Jingle
