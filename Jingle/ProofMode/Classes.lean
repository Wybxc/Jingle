/-
Copyright (c) The Iris-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars König, Michael Sammler, Yunsong Yang, Alvin Tang
Modified for Jingle from Iris-Lean (04b7689c). See NOTICE.
-/
module

public import Jingle.ProofMode.Context
public import Jingle.ProofMode.Modalities

@[expose] public section

namespace Jingle.ProofMode
open scoped Jingle.Internal
open Jingle.BI Jingle.Std

/--
[PMError] is used as precondition on "failing" instances of typeclasses that
have pure preconditions (such as [ElimModal])
-/

inductive PMError (msg : String) : Prop

inductive AsEmpValid.Direction where
  | into
  | from

meta section

@[reducible]
def AsEmpValid.Direction.toInOut : AsEmpValid.Direction → InOut
  | .into => .in
  | .from => .out

end

@[ipm_class]
class AsEmpValid (d : AsEmpValid.Direction) (φ : Prop) io
    (PROP : semiOutParamIPM io (Type _))
    (bi : semiOutParamIPM io (MoBI PROP))
    (P : outParam PROP) where
  as_emp_valid : (d = .into → φ → ⊢ P) ∧ (d = .from → (⊢ P) → φ)

theorem asEmpValid_1 {PROP} [bi : MoBI PROP] {φ : Prop} (P : PROP) {io}
    (inst : AsEmpValid .into φ io PROP bi P) : φ → ⊢ P :=
  inst.as_emp_valid.left rfl

theorem asEmpValid_2 {PROP} [bi : MoBI PROP] {P : PROP} (φ : Prop) {io}
    (inst : AsEmpValid .from φ io PROP bi P) : (⊢ P) → φ :=
  inst.as_emp_valid.right rfl

/- Match the carrier and dictionary before the entailment. A client can
project its BI from a richer class whose instance is still a metavariable
in a polymorphic rule passed to iapply. -/
@[ipm_class]
class AsEmpValid0 (d : AsEmpValid.Direction) (io : InOut)
    (PROP : semiOutParamIPM io (Type _))
    (bi : semiOutParamIPM io (MoBI PROP))
    (φ : Prop) ioP (P : semiOutParamIPM ioP PROP) where
  as_emp_valid_0 : AsEmpValid d φ io PROP bi P

@[ipm_backtrack]
instance asEmpValid_of_asEmpValid0 (d : AsEmpValid.Direction) (φ : Prop) io
    (PROP : Type _) (bi : MoBI PROP) (P : PROP)
    [inst : AsEmpValid0 d io PROP bi φ .out P] :
    AsEmpValid d φ io PROP bi P := inst.as_emp_valid_0

/- Depending on the use case, type classes with the prefix `From` or `Into` are used. Type classes
with the prefix `From` are used to generate one or more propositions *from* which the original
proposition can be derived. Type classes with the prefix `Into` are used to generate propositions
*into* which the original proposition can be turned by derivation. Additional boolean flags are
used to indicate that certain propositions should be intuitionistic. -/

@[ipm_class]
class FromImp {PROP} [BI PROP] (P : PROP) (Q1 Q2 : outParam PROP) where
  from_imp : (Q1 → Q2) ⊢ P
export FromImp (from_imp)

@[ipm_class]
class FromWand {PROP} [BI PROP] (P : PROP) (io : InOut)
    (Q1 : semiOutParamIPM io PROP) (Q2 : outParam PROP) where
  from_wand : (Q1 -∗ Q2) ⊢ P
export FromWand (from_wand)

inductive WandMode.Side where
  | argument
  | result

/--
[WandMode] describes the modings of a two-sided class `IntoWand`, by recording whether each of the
argument and result slots is an input or an output.

`unknown` leaves both slots as outputs, and corresponds to Rocq's `IntoWand` (Hint Mode `- -`).
`matching s` makes the slot `s` an input, and corresponds to Rocq's `IntoWand'`
(Hint Modes `! -` and `- !`).

The priority of `matching` mode instances (such as `intoWand_bupd_args`) must stay below that of
every instance with `unknown` (such as `intoWand_bupd`). This mirrors the priority `100` on
Rocq's `into_wand_wand'`.
-/
inductive WandMode where
  | unknown
  | matching (s : WandMode.Side)

meta section

/-- Whether the argument slot of a class at mode `m` is an input or an output. -/
@[reducible]
def WandMode.argIO : WandMode → InOut
  | .unknown => .out
  | .matching .argument => .in
  | .matching .result => .out

/-- Whether the result slot of a class at mode `m` is an input or an output. -/
@[reducible]
def WandMode.resIO : WandMode → InOut
  | .unknown => .out
  | .matching .argument => .out
  | .matching .result => .in

end

@[ipm_class]
class IntoWand {PROP} [MoBI PROP] (p q : Bool) (R : PROP) (m : WandMode)
    (P : semiOutParamIPM m.argIO PROP)
    (Q : semiOutParamIPM m.resIO PROP) where
  into_wand : □?p R ⊢ □?q P -∗ Q
export IntoWand (into_wand)

/- Use the introduction or elimination rule directly. A pure premise
can be introduced by a binder even in a BI without arbitrary bounds. -/
@[ipm_class]
class FromForall {PROP} [BI PROP] (P : PROP)
    {α : outParam (Sort _)} (Ψ : outParam <| α → PROP) where
  from_forall {R : PROP} : (∀ x, R ⊢ Ψ x) → R ⊢ P
export FromForall (from_forall)

@[ipm_class]
class IntoForall {PROP} [BI PROP] (P : PROP)
    {α : outParam (Sort _)} (Φ : outParam <| α → PROP) where
  into_forall (x : α) : P ⊢ Φ x
export IntoForall (into_forall)

@[ipm_class]
class FromExists {PROP} [BI PROP] (P : PROP)
    {α : outParam (Sort _)} (Φ : outParam <| α → PROP) where
  from_exists (x : α) : Φ x ⊢ P
export FromExists (from_exists)

@[ipm_class]
class IntoExists {PROP} [BI PROP] (P : PROP)
    {α : outParam (Sort _)} (Φ : outParam <| α → PROP) where
  into_exists {R : PROP} : (∀ x, Φ x ⊢ R) → P ⊢ R
export IntoExists (into_exists)

@[ipm_class]
class FromAnd {PROP} [BI PROP] (P : PROP) (Q1 Q2 : outParam PROP) where
  from_and : Q1 ∧ Q2 ⊢ P
export FromAnd (from_and)

@[ipm_class]
class IntoAnd {PROP} [MoBI PROP] (p : Bool) (P : PROP) (Q1 Q2 : outParam PROP) where
  into_and : □?p P ⊢ □?p (Q1 ∧ Q2)
export IntoAnd (into_and)

@[ipm_class]
class FromSep {PROP} [BI PROP] (P : PROP) (Q1 Q2 : outParam PROP) where
  from_sep : Q1 ∗ Q2 ⊢ P
export FromSep (from_sep)

@[ipm_class]
class IntoSep {PROP} [BI PROP] (P : PROP) (Q1 Q2 : outParam PROP) where
  into_sep : P ⊢ Q1 ∗ Q2
export IntoSep (into_sep)

@[ipm_class]
class FromOr {PROP} [BI PROP] (P : PROP) (Q1 Q2 : outParam PROP) where
  from_or : Q1 ∨ Q2 ⊢ P
export FromOr (from_or)

@[ipm_class]
class IntoOr {PROP} [BI PROP] (P : PROP) (Q1 Q2 : outParam PROP) where
  into_or : P ⊢ Q1 ∨ Q2
export IntoOr (into_or)

@[ipm_class]
class IntoPersistently {PROP} [MoBI PROP] (p : Bool) (P : PROP) (Q : outParam PROP) where
  into_persistently : <pers>?p P ⊢ <pers> Q
export IntoPersistently (into_persistently)

@[ipm_class]
class FromAffinely {PROP} [BI PROP] (P : outParam PROP) (Q : PROP) (p : Bool := true) where
  from_affinely : <affine>?p Q ⊢ P
export FromAffinely (from_affinely)

@[ipm_class]
class IntoAbsorbingly {PROP} [BI PROP] (P : outParam PROP) (Q : PROP) where
  into_absorbingly : P ⊢ <absorb> Q
export IntoAbsorbingly (into_absorbingly)

@[ipm_class]
class FromAssumption {PROP} [MoBI PROP] (p : Bool) (ioP : InOut)
    (P : semiOutParamIPM ioP PROP) (Q : PROP) where
  from_assumption : □?p P ⊢ Q
export FromAssumption (from_assumption)

@[ipm_class]
class IntoPure {PROP} [BI PROP] (P : PROP) (φ : outParam Prop) where
  into_pure : P ⊢ ⌜φ⌝
export IntoPure (into_pure)

@[ipm_class]
class FromPure {PROP} [BI PROP] (a : outParam Bool) (P : PROP) (ioφ : InOut)
    (φ : semiOutParamIPM ioφ Prop) where
  from_pure : <affine>?a ⌜φ⌝ ⊢ P
export FromPure (from_pure)

/--
`FromModal` turns a goal `P : PROP2` into a modality `M : PROP1 → PROP2` applied
to `Q : PROP1` under condition `φ`. The modality `M` is usually an output, except
for specific recursive instances for embedding.

The selector `sel` is an input that can be provided by the user to match on the
desired modality to introduce. This is unique in a sense that the metavariable
is supplied as an input (e.g. when the user writes `imodintro _`).
This is why `uncheckedInParam` is used so that all modalities can be matched by
IPM type class synthesis.
It also needs to be an `outParam` as `PROP1` can be an output parameter.
-/
@[ipm_class]
class FromModal (io : InOut)
    {PROP1 : semiOutParamIPM io (Type _)}
    {PROP2} {α : outParam <| uncheckedInParam <| Type _}
    [semiOutParamIPM io (MoBI PROP1)] [MoBI PROP2]
    (M : semiOutParamIPM io (Modality PROP1 PROP2))
    (φ : outParam Prop)
    (sel : outParam <| uncheckedInParam α) (P : PROP2) (Q : outParam PROP1) where
  from_modal : φ → M.M Q ⊢ P
export FromModal (from_modal)

/-- `ElimModal` turns `□?p P` into `□?p' P'` and `Q` into `Q'` under condition `φ`. -/
@[ipm_class]
class ElimModal {PROP} [MoBI PROP] (φ : outParam Prop) (p : Bool) (io : InOut)
    (p' : semiOutParamIPM io Bool) (P : PROP)
    (P' : semiOutParamIPM io PROP) (Q : PROP) (Q' : outParam PROP) where
  elim_modal : φ → □?p P ∗ (□?p' P' -∗ Q') ⊢ Q
export ElimModal (elim_modal)

/--
`AddModal` is used by `ispecialize` and `ihave _ : _` to add a modality to the
goal corresponding to the premise/asserted proposition.
-/
@[ipm_class]
class AddModal {PROP} [BI PROP] (P : outParam PROP) (P' Q : PROP) where
  add_modal : P ∗ (P' -∗ Q) ⊢ Q
export AddModal (add_modal)

theorem addModal_id {PROP} [BI PROP] (P Q : PROP) : AddModal P P Q where
  add_modal := wand_elim_right

@[ipm_class]
class Frame {PROP} [MoBI PROP] (p : Bool) (R P : PROP) (Q : outParam PROP) where
  frame : □?p R ∗ Q ⊢ P
export Frame (frame)

@[ipm_class]
class FrameInstantiateExistDisabled {PROP} [MoBI PROP] (p : Bool)
    (R P : PROP) (Q : outParam PROP) where
  frame_instantiatiate_exist_disabled : Frame p R P Q
export FrameInstantiateExistDisabled (frame_instantiatiate_exist_disabled)

/-- `CombineSepAs` combines two propositions `P` and `Q` into `R` -/
@[ipm_class]
class CombineSepAs [BI PROP] (P Q : PROP) (R : outParam PROP) where
  combine_sep_as : P ∗ Q ⊢ R
export CombineSepAs (combine_sep_as)

/-- `CombineSepGives` combines two propositions `P` and `Q` for a proposition
    with the `<pers>` modality -/
@[ipm_class]
class CombineSepGives [MoBI PROP] (P Q : PROP) (R : outParam PROP) where
  combine_sep_gives : P ∗ Q ⊢ <pers> R
export CombineSepGives (combine_sep_gives)

@[ipm_class]
class IntoInv [BI PROP] (P : PROP) (N : Namespace)

def accessor [BI PROP] [Quantifiers PROP] {X : Type} (M1 M2 : PROP → PROP) (α β : X → PROP)
    (mγ : X → Option PROP) : PROP :=
  M1 iprop(∃ x, α x ∗ (β x -∗ M2 (mγ x |>.getD emp)))

@[ipm_class]
class ElimAcc [BI PROP] [Quantifiers PROP] {X : Type} (φ : outParam Prop) (M1 M2 : PROP → PROP)
    (α β : X → PROP) (mγ : X → Option PROP) (Q : PROP) (Q' : outParam <| X → PROP) where
  elim_acc : φ → ((∀ x, α x -∗ Q' x) -∗ accessor M1 M2 α β mγ -∗ Q)

@[ipm_class]
class IntoAcc [BI PROP] [Quantifiers PROP] {X : outParam Type} (Pacc : PROP)
    (φ : outParam Prop) (Pin : outParam PROP)
    (M1 M2 : outParam <| PROP → PROP) (α β : outParam <| X → PROP)
    (mγ : outParam <| X → Option PROP) where
  into_acc : φ → Pacc -∗ Pin -∗ accessor M1 M2 α β mγ

set_option synthInstance.checkSynthOrder false in
/-- The type class used for the `iinv` tactic. -/
@[ipm_class]
class ElimInv [BI PROP] [Quantifiers PROP] (φ : outParam Prop) (X : outParam Type)
    (Pinv : PROP) (Pin : outParam PROP) (Pout : outParam <| X → PROP)
    (close : Bool) (mPclose : outParam <| Option <| X → PROP)
    (Q : PROP) (Q' : outParam <| X → PROP) where
  elim_inv : φ → Pinv ∗ Pin ∗ (∀ x, Pout x ∗ mPclose.getD (fun _ => emp) x -∗ Q' x) ⊢ Q
export ElimInv (elim_inv)

/-
  `IntoIH φ P Q` describes how to turn a pure induction hypothesis `φ` into a proofmode
  hypothesis `Q` under an intuitionistic BI context `□ P`.
-/
@[ipm_class]
class IntoIH [MoBI PROP] (φ : Prop) (P : PROP) (Q : outParam PROP) where
  into_ih : φ → □ P ⊢ Q
export IntoIH (into_ih)

end Jingle.ProofMode
