/-
Copyright (c) The Iris-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Markus de Medeiros, Remy Seassau, Yunsong Yang
Modified for Jingle from Iris-Lean (04b7689c). See NOTICE.
-/
module

public import Jingle.BI.Persistence
public import Jingle.BI.Mask
public import Jingle.BI.Classes
public import Jingle.BI.DerivedLaws
public import Jingle.BI.Notation
public import Jingle.Std.CoPset

@[expose] public section

namespace Jingle
open Jingle.Std BI
export BasicUpdate (upd)
export MaskedUpdate (shift)

syntax "|==> " term:40 : term
syntax:25 term:26 " ==∗ " term:25 : term

macro_rules
  | `(iprop(|==>%$tk $P))   => ``($(wrapIprop tk ``BasicUpdate.upd) iprop($P))
  | `(iprop($P ==∗%$tk $Q)) =>
    ``(Connectives.wand iprop($P) ($(wrapIprop tk ``BasicUpdate.upd) iprop($Q)))
  | `($P ==∗%$tk $Q)        => ``(⊢ $P ==∗%$tk $Q)

delab_rule BasicUpdate.upd
  | `($_ $P) => do ``(iprop(|==> $(← unpackIprop P)))

delab_rule Connectives.wand
  | `($_ $P iprop(|==> $Q)) => do `(iprop($(← unpackIprop P) ==∗ $Q))

/--
Fancy update modality.

- `|={E1,E2}=> P` changes the mask from `E1` to `E2`.
- `|={E}=> P` is shorthand for `|={E,E}=> P`.
- `P ={E1,E2}=∗ Q` is shorthand for `|={E1,E2}=> P -∗ Q`.

The wand form `P ={E1,E2}=∗ Q` is a shorthand for `|={E1,E2}=> P -∗ Q`.
The wand forms of the other notations are analogous.
-/
syntax "|={" term "," term "}=> " term : term
syntax:25 term:26 " ={" term "," term "}=∗ " term:25 : term
syntax "|={" term "}=> " term : term
syntax:25 term:26 " ={" term "}=∗ " term:25 : term

macro_rules
  | `(iprop(|={%$tk1 $E1,$E2 }=>%$tk2 $P))   => do
      ``($(wrapIpropSpan tk1 tk2 ``MaskedUpdate.shift) $E1 $E2 iprop($P))
  | `(iprop($P ={%$tk1 $E1,$E2 }=∗%$tk2 $Q)) => do
      ``(Connectives.wand iprop($P) ($(wrapIpropSpan tk1 tk2 ``MaskedUpdate.shift) $E1 $E2 iprop($Q)))
  | `(iprop(|={%$tk1 $E1}=>%$tk2 $P))       => do
      ``($(wrapIpropSpan tk1 tk2 ``MaskedUpdate.shift) $E1 $E1 iprop($P))
  | `(iprop($P ={%$tk1 $E1 }=∗%$tk2 $Q))     => do
      ``(Connectives.wand iprop($P) ($(wrapIpropSpan tk1 tk2 ``MaskedUpdate.shift) $E1 $E1 iprop($Q)))
  | `($P ={%$tk $E1,$E2}=∗ $Q)        => ``(⊢ $P ={%$tk $E1,$E2}=∗ $Q)
  | `($P ={%$tk $E1}=∗ $Q)            => ``(⊢ $P ={%$tk $E1}=∗ $Q)

delab_rule MaskedUpdate.shift
  | `($_ $E1 $E2 $P) => do
      let P ← unpackIprop P
      if E1 == E2 then ``(iprop(|={$E1}=> $P))
      else ``(iprop(|={$E1,$E2}=> $P))

delab_rule Connectives.wand
  | `($_ $P iprop(|={$E₁,$E₂}=> $Q)) => do `(iprop($(← unpackIprop P) ={$E₁,$E₂}=∗ $Q))
  | `($_ $P iprop(|={$E₁}=> $Q)) => do `(iprop($(← unpackIprop P) ={$E₁}=∗ $Q))

class BIUpdateFUpdate (PROP : Type _) [BI PROP] [BasicUpdate PROP] [MaskedUpdate PROP] where
  fupd_of_bupd {P : PROP} {E : CoPset} : (|==> P) ⊢ |={E}=> P

section BUpdLaws

variable [BI PROP] [BasicUpdate PROP]

open BasicUpdate

theorem bupd_intro {P : PROP} : P ⊢ |==> P := intro

theorem bupd_mono {P Q : PROP} (h : P ⊢ Q) : |==> P ⊢ |==> Q := mono h

theorem bupd_trans {P : PROP} : |==> |==> P ⊢ |==> P := trans

theorem bupd_frame_right {P Q : PROP} : (|==> P) ∗ Q ⊢ |==> (P ∗ Q) := frame_right

theorem bupd_frame_left {P Q : PROP} : P ∗ |==> Q ⊢ |==> (P ∗ Q) := calc
  _ ⊢ |==> Q ∗ P   := sep_symm
  _ ⊢ |==> (Q ∗ P) := frame_right
  _ ⊢ |==> (P ∗ Q) := mono sep_symm

theorem bupd_wand_left {P Q : PROP} : (P -∗ Q) ∗ (|==> P) ⊢ |==> Q :=
  bupd_frame_left.trans <| mono <| wand_elim .rfl

theorem bupd_wand_right {P Q : PROP} : (|==> P) ∗ (P -∗ Q) ⊢ |==> Q :=
  sep_symm.trans bupd_wand_left

theorem bupd_sep {P Q : PROP} : (|==> P) ∗ (|==> Q) ⊢ |==> (P ∗ Q) := calc
  _ ⊢ |==> (|==> P ∗ Q) := bupd_frame_left
  _ ⊢ |==> |==> (P ∗ Q) := mono frame_right
  _ ⊢ |==> (P ∗ Q)      := trans

theorem bupd_idem {P : PROP} : (|==> |==> P) ⊣⊢ |==> P :=
  ⟨BasicUpdate.trans, BasicUpdate.intro⟩

theorem bupd_or {P Q : PROP} : (|==> P) ∨ (|==> Q) ⊢ |==> (P ∨ Q) :=
  or_elim (mono or_intro_l) (mono or_intro_r)

theorem bupd_and {P Q : PROP} : (|==> (P ∧ Q)) ⊢ (|==> P) ∧ (|==> Q) :=
  and_intro (mono and_elim_l) (mono and_elim_r)

theorem bupd_exist [Quantifiers PROP] {Φ : A → PROP} : (∃ x : A, |==> Φ x) ⊢ |==> ∃ x : A, Φ x :=
  exists_elim (mono <| exists_intro ·)

theorem bupd_forall [Quantifiers PROP] {Φ : A → PROP} :
    (|==> ∀ x, Φ x) ⊢ ∀ x, |==> Φ x :=
  forall_intro (mono <| forall_elim ·)

instance {P : PROP} [Absorbing P] : Absorbing iprop(|==> P) :=
  ⟨bupd_frame_left.trans <| mono sep_elim_right⟩

end BUpdLaws
section FUpdLaws

variable [BI PROP] [MaskedUpdate PROP]

open MaskedUpdate LawfulSet

theorem fupd_mono {E1 E2 : CoPset} {P Q : PROP} (h : P ⊢ Q) : (|={E1,E2}=> P) ⊢ |={E1,E2}=> Q :=
  mono h

theorem fupd_trans {E1 E2 E3 : CoPset} {P : PROP} : (|={E1,E2}=> |={E2,E3}=> P) ⊢ |={E1,E3}=> P :=
  trans

/-- Keep the return update as a spatial resource while the smaller mask is in use. -/
theorem fupd_reserve {E1 E2 : CoPset} {P : PROP} (h : E2 ⊆ E1) :
    P ⊢ |={E1,E2}=> (|={E2,E1}=> emp) ∗ P := calc
  P ⊢ emp ∗ P                           := emp_sep.mpr
  _ ⊢ (|={E1,E2}=> |={E2,E1}=> emp) ∗ P := sep_mono_left <| subset h
  _ ⊢ |={E1,E2}=> (|={E2,E1}=> emp) ∗ P := frame_right

theorem fupd_mask_intro_subseteq {E1 E2 : CoPset} {P : PROP} (h : E2 ⊆ E1) :
    P ⊢ |={E1,E2}=> |={E2,E1}=> P :=
  (fupd_reserve h).trans <| mono <| frame_right.trans <| mono emp_sep.mp

theorem fupd_mask_subseteq {E1 E2 : CoPset} (h : E2 ⊆ E1) : ⊢@{PROP} |={E1,E2}=> |={E2,E1}=> emp :=
  fupd_mask_intro_subseteq h

theorem fupd_mask_frame_right_strong {E1 E2 Ef : CoPset} {P : PROP} :
    E1 ## Ef → (|={E1,E2}=> ⌜E2 ## Ef⌝ → P) ⊢ |={E1 ∪ Ef,E2 ∪ Ef}=> P :=
  mask_frame_right_strong

theorem fupd_intro {E : CoPset} {P : PROP} : P ⊢ |={E}=> P :=
  (fupd_mask_intro_subseteq fun _ => id).trans trans

theorem fupd_mask_intro {E1 E2 : CoPset} {P : PROP} (h : E2 ⊆ E1) :
    ((|={E2,E1}=> emp) -∗ P) ⊢ |={E1,E2}=> P := calc
  _ ⊢ (|={E2,E1}=> emp) ={E2}=∗ P                                     := wand_mono_right fupd_intro
  _ ⊢ emp ∗ ((|={E2,E1}=> emp) ={E2}=∗ P)                             := emp_sep.mpr
  _ ⊢ (|={E1,E2}=> |={E2,E1}=> emp) ∗ ((|={E2,E1}=> emp) ={E2}=∗ P)   := sep_mono_left <| subset h
  _ ⊢ (|={E1,E2}=> (|={E2,E1}=> emp) ∗ ((|={E2,E1}=> emp) ={E2}=∗ P)) := frame_right
  _ ⊢ |={E1,E2}=> |={E2}=> P                                          := mono wand_elim_right
  _ ⊢ |={E1,E2}=> P                                                   := trans

theorem fupd_mask_intro_discard {E1 E2 : CoPset} {P : PROP} [Absorbing P] (h : E2 ⊆ E1) :
    P ⊢ |={E1,E2}=> P :=
  (wand_intro_left sep_elim_right).trans <| fupd_mask_intro h

theorem fupd_elim {E1 E2 E3 : CoPset} {P Q : PROP} (h : Q ⊢ |={E2,E3}=> P) :
    (|={E1,E2}=> Q) ⊢ |={E1,E3}=> P :=
  (mono h).trans trans

theorem fupd_frame_right {E1 E2 : CoPset} {P Q : PROP} : (|={E1,E2}=> P) ∗ Q ⊢ |={E1,E2}=> P ∗ Q :=
  frame_right

theorem fupd_frame_left {E1 E2 : CoPset} {P Q : PROP} :
    P ∗ (|={E1,E2}=> Q) ⊢ |={E1,E2}=> P ∗ Q := calc
  _ ⊢ (|={E1,E2}=> Q) ∗ P := sep_symm
  _ ⊢ |={E1,E2}=> Q ∗ P   := fupd_frame_right
  _ ⊢ |={E1,E2}=> P ∗ Q   := mono sep_symm

theorem fupd_wand_left {E1 E2 : CoPset} {P Q : PROP} : (P -∗ Q) ∗ (|={E1,E2}=> P) ⊢ |={E1,E2}=> Q :=
  fupd_frame_left.trans <| mono <| wand_elim .rfl

theorem fupd_wand_right {E1 E2 : CoPset} {P Q : PROP} : (|={E1,E2}=> P) ∗ (P -∗ Q) ⊢ |={E1,E2}=> Q :=
  sep_symm.trans fupd_wand_left

theorem fupd_sep {E : CoPset} {P Q : PROP} : (|={E}=> P) ∗ (|={E}=> Q) ⊢ |={E}=> P ∗ Q := calc
  _ ⊢ |={E}=> (|={E}=> P) ∗ Q := fupd_frame_left
  _ ⊢ |={E}=> |={E}=> P ∗ Q   := mono frame_right
  _ ⊢ |={E}=> P ∗ Q           := trans

theorem fupd_mask_weaken {E1 E3 : CoPset} (E2 : CoPset) {P : PROP} (h : E2 ⊆ E1) :
    ((|={E2,E1}=> emp) ={E2,E3}=∗ P) ⊢ |={E1,E3}=> P := by
  calc
    _ ⊢ emp ∗ ((|={E2,E1}=> emp) ={E2,E3}=∗ P)                             := emp_sep.mpr
    _ ⊢ (|={E1,E2}=> |={E2,E1}=> emp) ∗ ((|={E2,E1}=> emp) ={E2,E3}=∗ P)   := sep_mono_left <| fupd_mask_subseteq h
    _ ⊢ (|={E1,E2}=> (|={E2,E1}=> emp) ∗ ((|={E2,E1}=> emp) ={E2,E3}=∗ P)) := frame_right
    _ ⊢ |={E1,E2}=> |={E2,E3}=> P                                          := mono wand_elim_right
    _ ⊢ |={E1,E3}=> P                                                      := trans

theorem fupd_idem {E : CoPset} {P : PROP} : (|={E}=> |={E}=> P) ⊣⊢ |={E}=> P := ⟨trans, fupd_intro⟩

theorem fupd_or {E1 E2 : CoPset} {P Q : PROP} : (|={E1,E2}=> P) ∨ (|={E1,E2}=> Q) ⊢ |={E1,E2}=> P ∨ Q :=
  or_elim (mono or_intro_l) (mono or_intro_r)

theorem fupd_and {E1 E2 : CoPset} {P Q : PROP} : (|={E1,E2}=> P ∧ Q) ⊢ (|={E1,E2}=> P) ∧ (|={E1,E2}=> Q) :=
  and_intro (mono and_elim_l) (mono and_elim_r)

theorem fupd_exist [Quantifiers PROP] {E1 E2 : CoPset} {Φ : A → PROP} : (∃ a : A, |={E1,E2}=> Φ a) ⊢ |={E1,E2}=> ∃ a : A, Φ a :=
  exists_elim (mono <| exists_intro ·)

theorem fupd_forall [Quantifiers PROP] {E1 E2 : CoPset} {Φ : A → PROP} :
    (|={E1,E2}=> all fun a : A => Φ a) ⊢ all fun a : A => iprop(|={E1,E2}=> Φ a) :=
  forall_intro (mono <| forall_elim ·)

instance {E1 E2 : CoPset} {P : PROP} [Absorbing P] : Absorbing iprop(|={E1,E2}=> P) :=
  ⟨fupd_frame_left.trans <| mono sep_elim_right⟩

theorem fupd_mask_frame_right {E1 E2 Ef : CoPset} {P : PROP} :
    E1 ## Ef → (|={E1,E2}=> P) ⊢ |={E1 ∪ Ef,E2 ∪ Ef}=> P :=
  fun h => (mono <| imp_intro_swap and_elim_r).trans <| mask_frame_right_strong h

theorem fupd_mask_mono {E1 E2 : CoPset} {P : PROP} :
    E1 ⊆ E2 → (|={E1}=> P) ⊢ |={E2}=> P :=
  fun h => by simpa [subset_union_diff h] using
    (fupd_mask_frame_right (E2 := E1) (Ef := E2 \ E1) disjoint_diff_right)

theorem fupd_mask_frame {E E' E1 E2 : CoPset} {P : PROP} :
    E1 ⊆ E → (|={E1,E2}=> |={E2 ∪ (E \ E1),E'}=> P) ⊢ |={E,E'}=> P :=
  fun h => by simpa [subset_union_diff h] using
    ((fupd_mask_frame_right (P := iprop(|={E2 ∪ (E \ E1),E'}=> P)) disjoint_diff_right).trans trans)

/-- A variant of [fupd_mask_frame] that works well for accessors:
  Tailored to eliminate updates of the form [|={E1,E1∖E2}=> Q] and provides a way to transform the
  closing view shift instead of letting you prove the same side-conditions twice. -/

theorem fupd_mask_frame_acc [Quantifiers PROP] {E E' E1 E2 : CoPset} {P Q : PROP} :
    E1 ⊆ E → (|={E1,E1 \ E2}=> Q) ⊢
    (Q -∗ |={E \ E2,E'}=> (∀ R, (|={E1 \ E2,E1}=> R) -∗ |={E \ E2,E}=> R) -∗ P) -∗
    (|={E,E'}=> P) := fun hE => by
  have hmask : E \ E2 ⊆ (E1 \ E2) ∪ (E \ E1) := by
    intro x hx; rw [mem_diff] at hx
    by_cases hx1 : x ∈ E1
    · exact mem_union.2 <| .inl <| mem_diff.2 ⟨hx1, hx.2⟩
    · exact mem_union.2 <| .inr <| mem_diff.2 ⟨hx.1, hx1⟩
  have hdisj : (E1 \ E2) ## (E \ E1) := disjoint_subset_left diff_subset_left disjoint_diff_right
  refine wand_intro <| frame_right.trans <| (MaskedUpdate.mono wand_elim_right).trans ?_
  refine (MaskedUpdate.mono ?_).trans <| fupd_mask_frame hE
  refine sep_emp.2.trans <| (sep_mono_right <| fupd_mask_intro_subseteq hmask).trans ?_
  refine fupd_frame_left.trans <| (MaskedUpdate.mono frame_right).trans <| fupd_elim ?_
  refine MaskedUpdate.mono <| sep_symm.trans ?_
  refine (sep_mono_left ?_).trans wand_elim_right
  refine forall_intro fun R => wand_intro <| frame_right.trans <| fupd_elim ?_
  exact emp_sep.1.trans <| (fupd_mask_frame_right hdisj).trans <| by simp [subset_union_diff hE]

theorem fupd_mask_subseteq_emptyset_difference {E1 E2 : CoPset} (h : E2 ⊆ E1) :
    ⊢@{PROP} |={E1,E2}=> |={∅,E1\E2}=> emp := by
  have H : emp ⊢@{PROP} |={E1 \ E2 ∪ E2, ∅ ∪ E2}=> |={∅, E1 \ E2}=> emp :=
    (fupd_mask_intro_subseteq empty_subset).trans
    (fupd_mask_frame_right (disjoint_symm disjoint_diff_right))
  rw [union_comm, subset_union_diff h] at H
  exact H

theorem fupd_trans_frame {E1 E2 E3 : CoPset} {P Q : PROP} :
    ((Q ={E2,E3}=∗ emp) ∗ |={E1,E2}=> (Q ∗ P)) ⊢ |={E1,E3}=> P := by
  refine fupd_frame_left.trans <| fupd_elim ?_
  calc
    _ ⊢ ((Q ={E2,E3}=∗ emp) ∗ Q) ∗ P := sep_assoc.mpr
    _ ⊢ (Q ∗ (Q ={E2,E3}=∗ emp)) ∗ P := sep_mono_left sep_comm.mp
    _ ⊢ (|={E2,E3}=> emp) ∗ P        := sep_mono_left wand_elim_right
    _ ⊢ |={E2,E3}=> emp ∗ P          := frame_right
    _ ⊢ |={E2,E3}=> P                := mono <| emp_sep.mp

end FUpdLaws
end Jingle
