/-
Copyright (c) The Iris-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars König, Mario Carneiro
Modified for Jingle from Iris-Lean (04b7689c). See NOTICE.
-/
module

public import Jingle.BI.Syntax

@[expose] public section

namespace Jingle
open Jingle.Std OrderOps Connectives
open Lean

namespace BI
section
variable [Entailment PROP] {P Q R : PROP}

theorem entails_refl : P ⊢ P := Entailment.refl
theorem entails_trans (h : P ⊢ Q) (k : Q ⊢ R) : P ⊢ R := Entailment.trans h k

open Quantifiers
variable [Quantifiers PROP]
theorem sForall_intro {Ψ : PROP → Prop} (h : ∀ p, Ψ p → P ⊢ p) : P ⊢ meet Ψ :=
  Quantifiers.meet_spec.mpr h
theorem sForall_elim {Ψ : PROP → Prop} {p : PROP} (h : Ψ p) : meet Ψ ⊢ p :=
  Quantifiers.meet_spec.mp entails_refl p h
theorem sExists_intro {Ψ : PROP → Prop} {p : PROP} (h : Ψ p) : p ⊢ join Ψ :=
  Quantifiers.join_spec.mp entails_refl p h
theorem sExists_elim {Φ : PROP → Prop} (h : ∀ p, Φ p → p ⊢ Q) : join Φ ⊢ Q :=
  Quantifiers.join_spec.mpr h
end

section
variable [BI PROP] {P Q R : PROP} {φ : Prop}

theorem pure_intro (h : φ) : P ⊢ ⌜φ⌝ := pure_spec.mp entails_refl h P
theorem pure_elim' (h : φ → True ⊢ P) : ⌜φ⌝ ⊢ P :=
  pure_spec.mpr fun hp _ => entails_trans (pure_intro trivial) (h hp)
theorem and_elim_l : P ∧ Q ⊢ P := (and_spec.mp entails_refl).1
theorem and_elim_r : P ∧ Q ⊢ Q := (and_spec.mp entails_refl).2
theorem and_intro (h : P ⊢ Q) (k : P ⊢ R) : P ⊢ Q ∧ R := and_spec.mpr ⟨h,k⟩
theorem or_intro_l : P ⊢ P ∨ Q := (or_spec.mp entails_refl).1
theorem or_intro_r : Q ⊢ P ∨ Q := (or_spec.mp entails_refl).2
theorem or_elim (h : P ⊢ R) (k : Q ⊢ R) : P ∨ Q ⊢ R := or_spec.mpr ⟨h,k⟩
theorem imp_intro (h : P ∧ Q ⊢ R) : P ⊢ Q → R := imp_adj.mp h
theorem imp_elim (h : P ⊢ Q → R) : P ∧ Q ⊢ R := imp_adj.mpr h

theorem emp_sep : emp ∗ P ⊣⊢ P := unit_equiv
theorem sep_symm : P ∗ Q ⊢ Q ∗ P := comm_equiv.mp
theorem sep_assoc_l : (P ∗ Q) ∗ R ⊢ P ∗ (Q ∗ R) := assoc_equiv.mp
theorem wand_intro (h : P ∗ Q ⊢ R) : P ⊢ Q -∗ R := wand_adj.mp h
theorem wand_elim (h : P ⊢ Q -∗ R) : P ∗ Q ⊢ R := wand_adj.mpr h
theorem sep_mono {P' Q' : PROP} (h : P ⊢ Q) (k : P' ⊢ Q') : P ∗ P' ⊢ Q ∗ Q' := by
  have left {S T U : PROP} (e : S ⊢ T) : S ∗ U ⊢ T ∗ U :=
    wand_elim (entails_trans e (wand_intro entails_refl))
  exact entails_trans (left h) (entails_trans sep_symm (entails_trans (left k) sep_symm))
end

theorem equiv_iff [Entailment PROP] [Extensional PROP] {P Q : PROP} :
    (P = Q) ↔ P ⊣⊢ Q :=
  ⟨by rintro rfl; exact ⟨entails_refl, entails_refl⟩,
    fun h => Extensional.antisymm h.mp h.mpr⟩

instance [OrderOps PROP] : LE PROP where
  le := OrderOps.entails

instance entails_preorder [Entailment PROP] : Std.IsPreorder PROP where
  le_refl _ := BI.entails_refl
  le_trans _ _ _ := BI.entails_trans

instance [Entailment PROP] : Std.Refl <| OrderOps.entails (PROP := PROP) where
  refl _ := BI.entails_refl

theorem _root_.Jingle.OrderOps.entails.trans [Entailment PROP] {P Q R : PROP} (h1 : P ⊢ Q) (h2 : Q ⊢ R) : P ⊢ R :=
  BI.entails_trans h1 h2

@[simp, refl] theorem _root_.Jingle.OrderOps.entails.rfl [Entailment PROP] {P : PROP} : P ⊢ P := BI.entails_refl
@[simp, refl] theorem _root_.Jingle.OrderOps.entails.refl [Entailment PROP] (P : PROP) : P ⊢ P := BI.entails_refl

theorem _root_.Jingle.OrderOps.entails.of_eq [Entailment PROP] {P Q : PROP} (h : P = Q) : P ⊢ Q := h ▸ .rfl

@[simp] theorem _root_.Jingle.Equivalent.rfl [Entailment PROP] {P : PROP} : P ⊣⊢ P := ⟨.rfl, .rfl⟩
@[simp] theorem _root_.Jingle.Equivalent.refl [Entailment PROP] (P : PROP) : P ⊣⊢ P := ⟨.rfl, .rfl⟩

theorem _root_.Jingle.Equivalent.of_eq [Entailment PROP] {P Q : PROP} (h : P = Q) : P ⊣⊢ Q := h ▸ .rfl
theorem _root_.Eq.to_bi [Entailment PROP] {P Q : PROP} (h : P = Q) : P ⊣⊢ Q := h ▸ .rfl

theorem _root_.Jingle.Equivalent.to_eq [Entailment PROP] [Extensional PROP] {P Q : PROP} (h : P ⊣⊢ Q) : P = Q := equiv_iff.mpr h

theorem _root_.Jingle.Equivalent.symm [Entailment PROP] {P Q : PROP} (h : P ⊣⊢ Q) : Q ⊣⊢ P := ⟨h.2, h.1⟩

theorem _root_.Jingle.Equivalent.trans [Entailment PROP] {P Q R : PROP} (h1 : P ⊣⊢ Q) (h2 : Q ⊣⊢ R) : P ⊣⊢ R :=
  ⟨h1.1.trans h2.1, h2.2.trans h1.2⟩

theorem _root_.Jingle.Equivalent.ofMono [Entailment PROP1] [Entailment PROP2] {mod : PROP1 → PROP2}
    (mono : ∀ {P Q}, iprop(P ⊢ Q) → iprop(mod P ⊢ mod Q)) :
    ∀ {P Q : PROP1}, P ⊣⊢ Q → mod P ⊣⊢ mod Q :=
  fun h => ⟨mono h.1, mono h.2⟩

export Jingle.Connectives (emp pure and or imp sep wand)
export Jingle.OrderOps (entails)
export Jingle.Quantifiers (meet join)
export Jingle.Persistence (keep)
export Jingle (affinely box all someOf Equivalent)
export BIBase (iff wandIff absorbingly persistentlyIf affinelyIf absorbinglyIf
  intuitionisticallyIf bigAnd bigOr bigSep)

attribute [rw_mono_rule] BI.sep_mono

end BI
end Jingle
