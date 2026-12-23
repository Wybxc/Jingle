/-
Copyright (c) The Iris-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fernando Leal
Modified for Jingle from Iris-Lean (04b7689c). See NOTICE.
-/
module
public import Jingle.ProofMode.Tactics.Intro
public import Jingle.ProofMode.Tactics.Revert

namespace Jingle.ProofMode
open scoped Jingle.Internal

open Lean Meta Elab.Tactic Qq

public meta section

abbrev ProofModeContinuationIntro :=
  ∀ {u : Level} {prop : Q(Type u)} {bi : Q(MoBI $prop)} {e : Q($prop)}
    (_hyps : Hyps bi e) (goal: Q($prop)),
    ProofModeM Q($e ⊢ $goal)

abbrev ProofModeContinuationRevert :=
  ∀ {u : Level} {prop : Q(Type u)} {bi : Q(MoBI $prop)} {e : Q($prop)}
    (_hyps : Hyps bi e) (goal : Q($prop)), ProofModeContinuationIntro →
    ProofModeM Q($e ⊢ $goal)

def iRevertIntro
  {prop: Q(Type u)} {bi : Q(MoBI $prop)} {e : Q($prop)} (hyps : Hyps bi e) (goal: Q($prop))
  (hs : List SelTarget)
  (k : ∀ {prop : Q(Type u)} {bi : Q(MoBI $prop)} {e : Q($prop)}
    (_hyps : Hyps bi e) (goal: Q($prop)), ProofModeContinuationRevert →
    ProofModeM Q($e ⊢ $goal))
   : ProofModeM Q($e ⊢ $goal) := do
  let names : List (Syntax × IntroPat) ← hs.mapM fun
    | {kind := .pure id, ..} => do
      let name ← Lean.mkIdent <$> id.getUserName
      let purePat ← `(rcasesPat| $name:ident)
      return (name, .intro ⟨purePat, .pure purePat⟩)
    | {kind := .ipm ivar, ..} =>  do
      let name ← Lean.mkIdent <$> (hyps.getUserName? ivar).getM
      let ident ← `(binderIdent| $name:ident)
      let onePat : iCasesPat := ⟨ident, .one ident⟩
      let case : iCasesPatCase := if ivar.persistent? then .intuitionistic onePat else .one ident
      return (name, .intro ⟨ident, case⟩)
  trace[irevertintro] s!"Calling `iRevertIntro` with {names.map (·.1)} on \
    context {←ppExpr <| ProofGoal.toExpr {hyps, goal ..}}"
  iRevertCore hs hyps goal fun hyps goal => do
    k hyps goal fun hyps goal k' => do
      iIntroCore hyps goal names k'

initialize registerTraceClass `irevertintro

end

end ProofMode

end Jingle
