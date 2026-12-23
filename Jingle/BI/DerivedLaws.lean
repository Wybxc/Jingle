/-
Copyright (c) The Iris-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars König, Mario Carneiro, Markus de Medeiros, Michael Sammler, Alvin Tang
Modified for Jingle from Iris-Lean (04b7689c). See NOTICE.
-/
module

public import Jingle.BI.Classes
public import Jingle.BI.Extensions
public import Jingle.BI.Persistence
public import Jingle.Std.Nat
public import Jingle.Std.Classes
public import Jingle.Std.Rewrite
public import Jingle.Std.TC

@[expose] public section

namespace Jingle.BI
open Jingle.Std BI

/-! # entails -/

/- Necessary for `calc`-style proofs. -/
instance entails_trans' [Entailment PROP] : Trans (α := PROP) entails entails entails where
  trans h1 h2 := h1.trans h2

instance entails_antisymm [Entailment PROP] : Antisymmetric (α := PROP) Equivalent entails where
  antisymm h1 h2 := ⟨h1, h2⟩

instance equiv_trans [Entailment PROP] : Trans (α := PROP) Equivalent Equivalent Equivalent where
  trans h1 h2 := h1.trans h2

instance equiv_entails_trans [Entailment PROP] : Trans (α := PROP) Equivalent entails entails where
  trans h1 h2 := h1.1.trans h2

instance entails_equiv_trans [Entailment PROP] : Trans (α := PROP) entails Equivalent entails where
  trans h1 h2 := h1.trans h2.1

/-! # Logic -/

theorem and_elim_left_trans [BI PROP] {P Q R : PROP} (h : P ⊢ R) : P ∧ Q ⊢ R := and_elim_l.trans h

theorem and_elim_right_trans [BI PROP] {P Q R : PROP} (h : Q ⊢ R) : P ∧ Q ⊢ R := and_elim_r.trans h

theorem or_intro_left_trans [BI PROP] {P Q R : PROP} (h : P ⊢ Q) : P ⊢ Q ∨ R := h.trans or_intro_l

theorem or_intro_right_trans [BI PROP] {P Q R : PROP} (h : P ⊢ R) : P ⊢ Q ∨ R := h.trans or_intro_r

theorem and_symm [BI PROP] {P Q : PROP} : P ∧ Q ⊢ Q ∧ P := and_intro and_elim_r and_elim_l

theorem or_symm [BI PROP] {P Q : PROP} : P ∨ Q ⊢ Q ∨ P := or_elim or_intro_r or_intro_l

theorem imp_intro_swap [BI PROP] {P Q R : PROP} (h : Q ∧ P ⊢ R) : P ⊢ Q → R :=
  imp_intro <| and_symm.trans h

theorem imp_mp [BI PROP] {P Q R : PROP} (h1 : P ⊢ Q → R) (h2 : P ⊢ Q) : P ⊢ R :=
  (and_intro .rfl h2).trans (imp_elim h1)

theorem imp_elim_swap [BI PROP] {P Q R : PROP} (h : Q ⊢ P → R) : P ∧ Q ⊢ R :=
  and_symm.trans <| imp_elim h

theorem imp_elim_left [BI PROP] {P Q : PROP} : (P → Q) ∧ P ⊢ Q := imp_elim .rfl

theorem imp_elim_right [BI PROP] {P Q : PROP} : P ∧ (P → Q) ⊢ Q := imp_elim_swap .rfl

theorem false_elim [BI PROP] {P : PROP} : False ⊢ P := pure_elim' False.elim

theorem true_intro [BI PROP] {P : PROP} : P ⊢ True := pure_intro trivial

theorem entails_eq_true [BI PROP] {P Q : PROP} (h : P ⊢ Q) : (P → Q) ⊣⊢ (True : PROP) :=
  ⟨true_intro, imp_intro (and_elim_r.trans h)⟩

theorem entails_impl_true [BI PROP] {P Q : PROP} : (P ⊢ Q) ↔ ((True : PROP) ⊢ P → Q) :=
  ⟨fun h => imp_intro (and_elim_r.trans h),
   fun h => and_intro (true_intro.trans h) .rfl |>.trans imp_elim_left⟩

theorem entails_equiv_and [BI PROP] {P Q : PROP} : (P ⊣⊢ Q ∧ P) ↔ (P ⊢ Q) :=
  ⟨fun h => h.mp.trans and_elim_l, fun h => ⟨and_intro h .rfl, and_elim_r⟩⟩

theorem entails_equiv_left [BI PROP] {P Q R : PROP} (h1 : P ⊣⊢ Q) (h2 : Q ⊢ R) : P ⊢ R := h1.1.trans h2

theorem entails_equiv_right [BI PROP] {P Q R : PROP} (h1 : P ⊢ Q) (h2 : Q ⊣⊢ R) : P ⊢ R := h1.trans h2.1

@[rw_mono_rule]
theorem and_mono [BI PROP] {P P' Q Q' : PROP} (h1 : P ⊢ Q) (h2 : P' ⊢ Q') : P ∧ P' ⊢ Q ∧ Q' :=
  and_intro (and_elim_left_trans h1) (and_elim_right_trans h2)

theorem and_mono_left [BI PROP] {P P' Q : PROP} (h : P ⊢ P') : P ∧ Q ⊢ P' ∧ Q := and_mono h .rfl

theorem and_mono_right [BI PROP] {P Q Q' : PROP} (h : Q ⊢ Q') : P ∧ Q ⊢ P ∧ Q' := and_mono .rfl h

@[rw_mono_rule]
theorem and_congr [BI PROP] {P P' Q Q' : PROP} (h1 : P ⊣⊢ Q) (h2 : P' ⊣⊢ Q') : P ∧ P' ⊣⊢ Q ∧ Q' :=
  ⟨and_mono h1.1 h2.1, and_mono h1.2 h2.2⟩

theorem and_congr_left [BI PROP] {P P' Q : PROP} (h : P ⊣⊢ P') : P ∧ Q ⊣⊢ P' ∧ Q := and_congr h .rfl

theorem and_congr_right [BI PROP] {P Q Q' : PROP} (h : Q ⊣⊢ Q') : P ∧ Q ⊣⊢ P ∧ Q' := and_congr .rfl h

@[rw_mono_rule]
theorem or_mono [BI PROP] {P P' Q Q' : PROP} (h1 : P ⊢ Q) (h2 : P' ⊢ Q') : P ∨ P' ⊢ Q ∨ Q' :=
  or_elim (or_intro_left_trans h1) (or_intro_right_trans h2)

theorem or_mono_left [BI PROP] {P P' Q : PROP} (h : P ⊢ P') : P ∨ Q ⊢ P' ∨ Q := or_mono h .rfl

theorem or_mono_right [BI PROP] {P Q Q' : PROP} (h : Q ⊢ Q') : P ∨ Q ⊢ P ∨ Q' := or_mono .rfl h

@[rw_mono_rule]
theorem or_congr [BI PROP] {P P' Q Q' : PROP} (h1 : P ⊣⊢ Q) (h2 : P' ⊣⊢ Q') : P ∨ P' ⊣⊢ Q ∨ Q' :=
  ⟨or_mono h1.1 h2.1, or_mono h1.2 h2.2⟩

theorem or_congr_left [BI PROP] {P P' Q : PROP} (h : P ⊣⊢ P') : P ∨ Q ⊣⊢ P' ∨ Q := or_congr h .rfl

theorem or_congr_right [BI PROP] {P Q Q' : PROP} (h : Q ⊣⊢ Q') : P ∨ Q ⊣⊢ P ∨ Q' := or_congr .rfl h

@[rw_mono_rule]
theorem imp_mono [BI PROP] {P P' Q Q' : PROP} (h1 : Q ⊢ P) (h2 : P' ⊢ Q') : (P → P') ⊢ Q → Q' := by
  apply imp_intro
  calc
    _ ⊢ (P → P') ∧ P := and_mono_right h1
    _ ⊢ P'           := imp_elim .rfl
    _ ⊢ Q'           := h2

theorem imp_mono_left [BI PROP] {P P' Q : PROP} (h : P' ⊢ P) : (P → Q) ⊢ (P' → Q) := imp_mono h .rfl

theorem imp_mono_right [BI PROP] {P Q Q' : PROP} (h : Q ⊢ Q') : (P → Q) ⊢ (P → Q') := imp_mono .rfl h

@[rw_mono_rule]
theorem imp_congr [BI PROP] {P P' Q Q' : PROP}
    (h1 : P ⊣⊢ Q) (h2 : P' ⊣⊢ Q') : (P → P') ⊣⊢ (Q → Q') :=
  ⟨imp_mono h1.2 h2.1, imp_mono h1.1 h2.2⟩

theorem imp_congr_left [BI PROP] {P P' Q : PROP} (h : P ⊣⊢ P') : (P → Q) ⊣⊢ (P' → Q) :=
  imp_congr h .rfl

theorem imp_congr_right [BI PROP] {P Q Q' : PROP} (h : Q ⊣⊢ Q') : (P → Q) ⊣⊢ (P → Q') :=
  imp_congr .rfl h

/- The bounds of a family need only the entailment order and its quantifiers. -/
theorem forall_intro [Entailment PROP] [Quantifiers PROP] {P : PROP} {Ψ : α → PROP} (h : ∀ a, P ⊢ Ψ a) : P ⊢ ∀ a, Ψ a :=
  sForall_intro fun _ ⟨_, eq⟩ => eq ▸ h _

theorem forall_elim [Entailment PROP] [Quantifiers PROP] {Ψ : α → PROP} (a : α) : (∀ a, Ψ a) ⊢ Ψ a := sForall_elim ⟨_, rfl⟩

theorem forall_elim_trans [Entailment PROP] [Quantifiers PROP] {Ψ : α → PROP} {P : PROP} (h : P ⊢ ∀ a, Ψ a) :
  ∀ (a : α), P ⊢ Ψ a := fun a => h.trans (forall_elim a)

@[rw_mono_rule]
theorem forall_mono [Entailment PROP] [Quantifiers PROP] {Φ Ψ : α → PROP} (h : ∀ a, Φ a ⊢ Ψ a) : (∀ a, Φ a) ⊢ ∀ a, Ψ a :=
  forall_intro fun a => (forall_elim a).trans (h a)

@[rw_mono_rule]
theorem forall_congr [Entailment PROP] [Quantifiers PROP] {Φ Ψ : α → PROP} (h : ∀ a, Φ a ⊣⊢ Ψ a) : (∀ a, Φ a) ⊣⊢ ∀ a, Ψ a :=
  ⟨forall_mono fun a => (h a).1, forall_mono fun a => (h a).2⟩

theorem exists_intro [Entailment PROP] [Quantifiers PROP] {Ψ : α → PROP} (a : α) : Ψ a ⊢ ∃ a, Ψ a :=
  sExists_intro ⟨_, rfl⟩

theorem exists_intro_trans [Entailment PROP] [Quantifiers PROP] {P : PROP} {Ψ : α → PROP} (a : α) (h : P ⊢ Ψ a) :
    P ⊢ ∃ a, Ψ a := h.trans (exists_intro a)

theorem exists_elim [Entailment PROP] [Quantifiers PROP] {Φ : α → PROP} {Q : PROP} (h : ∀ a, Φ a ⊢ Q) : (∃ a, Φ a) ⊢ Q :=
  sExists_elim fun _ ⟨_, eq⟩ => eq ▸ h _

@[rw_mono_rule]
theorem exists_mono [Entailment PROP] [Quantifiers PROP] {Φ Ψ : α → PROP} (h : ∀ a, Φ a ⊢ Ψ a) : (∃ a, Φ a) ⊢ ∃ a, Ψ a :=
  exists_elim fun a => (h a).trans (exists_intro a)

@[rw_mono_rule]
theorem exists_congr [Entailment PROP] [Quantifiers PROP] {Φ Ψ : α → PROP} (h : ∀ a, Φ a ⊣⊢ Ψ a) : (∃ a, Φ a) ⊣⊢ ∃ a, Ψ a :=
  ⟨exists_mono fun a => (h a).1, exists_mono fun a => (h a).2⟩

theorem and_self [BI PROP] {P : PROP} : P ∧ P ⊣⊢ P := ⟨and_elim_l, and_intro .rfl .rfl⟩

instance [BI PROP] : Idempotent (α := PROP) Equivalent and := ⟨and_self⟩

theorem or_self [BI PROP] {P : PROP} : P ∨ P ⊣⊢ P := ⟨or_elim .rfl .rfl, or_intro_l⟩

instance [BI PROP] : Idempotent (α := PROP) Equivalent or := ⟨or_self⟩

theorem and_comm [BI PROP] {P Q : PROP} : P ∧ Q ⊣⊢ Q ∧ P := ⟨and_symm, and_symm⟩
instance [BI PROP] : Commutative (α := PROP) Equivalent and := ⟨and_comm⟩

theorem or_comm [BI PROP] {P Q : PROP} : P ∨ Q ⊣⊢ Q ∨ P := ⟨or_symm, or_symm⟩
instance [BI PROP] : Commutative (α := PROP) Equivalent or := ⟨or_comm⟩

theorem true_and [BI PROP] {P : PROP} : True ∧ P ⊣⊢ P :=
  ⟨and_elim_r, and_intro (pure_intro trivial) .rfl⟩
instance [BI PROP] : LeftId (· ⊣⊢@{PROP} ·) iprop(True) and := ⟨true_and⟩

theorem and_true [BI PROP] {P : PROP} : P ∧ True ⊣⊢ P := and_comm.trans true_and
instance [BI PROP] : RightId (· ⊣⊢@{PROP} ·) iprop(True) and := ⟨and_true⟩

theorem false_and [BI PROP] {P : PROP} : False ∧ P ⊣⊢ False := ⟨and_elim_l, false_elim⟩
instance [BI PROP] : LeftAbsorb (· ⊣⊢@{PROP} ·) iprop(False) and := ⟨false_and⟩

theorem and_false [BI PROP] {P : PROP} : P ∧ False ⊣⊢ False := and_comm.trans false_and
instance [BI PROP] : RightAbsorb (· ⊣⊢@{PROP} ·) iprop(False) and := ⟨and_false⟩

theorem true_or [BI PROP] {P : PROP} : True ∨ P ⊣⊢ True := ⟨true_intro, or_intro_l⟩
instance [BI PROP] : LeftAbsorb (· ⊣⊢@{PROP} ·) iprop(True) or := ⟨true_or⟩

theorem or_true [BI PROP] {P : PROP} : P ∨ True ⊣⊢ True := or_comm.trans true_or
instance [BI PROP] : RightAbsorb (· ⊣⊢@{PROP} ·) iprop(True) or := ⟨or_true⟩

theorem false_or [BI PROP] {P : PROP} : False ∨ P ⊣⊢ P := ⟨or_elim false_elim .rfl, or_intro_r⟩
instance [BI PROP] : LeftId (α := PROP) Equivalent iprop(False) or := ⟨false_or⟩

theorem or_false [BI PROP] {P : PROP} : P ∨ False ⊣⊢ P := or_comm.trans false_or
instance [BI PROP] : RightId (α := PROP) Equivalent iprop(False) or := ⟨or_false⟩

theorem and_assoc [BI PROP] {P Q R : PROP} : (P ∧ Q) ∧ R ⊣⊢ P ∧ Q ∧ R :=
  ⟨and_intro (and_elim_left_trans and_elim_l) (and_mono_left and_elim_r),
   and_intro (and_mono_right and_elim_l) (and_elim_right_trans and_elim_r)⟩
instance [BI PROP] : Associative (α := PROP) Equivalent and := ⟨and_assoc⟩

theorem or_assoc [BI PROP] {P Q R : PROP} : (P ∨ Q) ∨ R ⊣⊢ P ∨ Q ∨ R :=
  ⟨or_elim (or_mono_right or_intro_l) (or_intro_right_trans or_intro_r),
   or_elim (or_intro_left_trans or_intro_l) (or_mono_left or_intro_r)⟩
instance [BI PROP] : Associative (α := PROP) Equivalent or := ⟨or_assoc⟩

theorem true_imp [BI PROP] {P : PROP} : (True → P) ⊣⊢ P :=
  ⟨and_true.2.trans imp_elim_left, imp_intro and_elim_l⟩
instance [BI PROP] : LeftId (· ⊣⊢@{PROP} ·) iprop(True) imp := ⟨true_imp⟩

theorem imp_self [BI PROP] {P Q : PROP} : Q ⊢ P → P := imp_intro and_elim_r

theorem imp_trans [BI PROP] {P Q R : PROP} : (P → Q) ∧ (Q → R) ⊢ P → R := by
  apply imp_intro_swap
  calc
    _ ⊢ (P ∧ (P → Q)) ∧ (Q → R) := and_assoc.mpr
    _ ⊢ Q ∧ (Q → R)             := and_mono_left imp_elim_right
    _ ⊢ R                       := imp_elim_right

theorem false_imp [BI PROP] {P : PROP} : (False → P) ⊣⊢ True :=
  ⟨true_intro, imp_intro <| and_elim_r.trans false_elim⟩

theorem exists_impl_forall [BI PROP] [Quantifiers PROP] {Ψ : α → PROP} {P : PROP} :
    ((∃ x, Ψ x) → P) ⊣⊢ ∀ x, Ψ x → P := by
  constructor
  · exact forall_intro fun x => imp_mono_left (exists_intro x)
  · refine imp_intro <| imp_elim_swap <| exists_elim fun x => imp_intro <| ?_
    calc
      _ ⊢ (∀ a, Ψ a → P) ∧ Ψ x := and_comm.mp
      _ ⊢ (Ψ x → P) ∧ Ψ x      := and_mono_left <| forall_elim x
      _ ⊢ P                    := imp_elim_left

theorem forall_unit [BI PROP] [Quantifiers PROP] {Ψ : Unit → PROP} : (∀ x, Ψ x) ⊣⊢ Ψ () :=
  ⟨forall_elim (), forall_intro fun () => .rfl⟩

theorem exists_unit [BI PROP] [Quantifiers PROP] {Ψ : Unit → PROP} : (∃ x, Ψ x) ⊣⊢ Ψ () :=
  ⟨exists_elim fun () => .rfl, exists_intro ()⟩

theorem exists_exists [BI PROP] [Quantifiers PROP] {Ψ : α → β → PROP} : (∃ x y, Ψ x y) ⊣⊢ (∃ y x, Ψ x y) :=
  ⟨exists_elim fun x => exists_elim fun y =>
     (exists_intro (Ψ:=fun x => Ψ x y) x).trans (exists_intro (Ψ:=fun y => (∃ x, Ψ x y)) y),
   exists_elim fun y => exists_elim fun x =>
     (exists_intro (Ψ:=fun y => Ψ x y) y).trans (exists_intro (Ψ:=fun x => (∃ y, Ψ x y)) x)⟩

theorem forall_forall [BI PROP] [Quantifiers PROP] {Ψ : α → β → PROP} : (∀ x y, Ψ x y) ⊣⊢ (∀ y x, Ψ x y) :=
  ⟨forall_intro fun y => forall_intro fun x => (forall_elim x).trans (forall_elim y),
   forall_intro fun x => forall_intro fun y => (forall_elim y).trans (forall_elim x)⟩

theorem exists_forall [BI PROP] [Quantifiers PROP] {Ψ : α → β → PROP} : (∃ x, ∀ y, Ψ x y) ⊢ (∀ y, ∃ x, Ψ x y) :=
  forall_intro fun y => exists_elim fun x =>
    (forall_elim y).trans (exists_intro (Ψ := fun x => Ψ x y) x)

theorem impl_curry [BI PROP] {P Q R : PROP} : (P → Q → R) ⊣⊢ (P ∧ Q → R) :=
  ⟨imp_intro <| and_assoc.2.trans <| (and_mono_left imp_elim_left).trans imp_elim_left,
   imp_intro <| imp_intro <| and_assoc.1.trans <| imp_elim_left⟩

theorem or_and_left [BI PROP] {P Q R : PROP} : P ∨ (Q ∧ R) ⊣⊢ (P ∨ Q) ∧ (P ∨ R) :=
  ⟨or_elim (and_intro or_intro_l or_intro_l) (and_mono or_intro_r or_intro_r),
   imp_elim_swap <| or_elim (imp_intro <| or_intro_left_trans and_elim_l) <|
     imp_intro <| imp_elim_swap <| or_elim (imp_intro <| or_intro_left_trans and_elim_l)
       (imp_intro <| or_intro_right_trans <| and_intro and_elim_l and_elim_r)⟩

theorem or_and_right [BI PROP] {P Q R : PROP} : (P ∧ Q) ∨ R ⊣⊢ (P ∨ R) ∧ (Q ∨ R) := calc
  _ ⊣⊢ R ∨ (P ∧ Q)       := or_comm
  _ ⊣⊢ (R ∨ P) ∧ (R ∨ Q) := or_and_left
  _ ⊣⊢ (P ∨ R) ∧ (Q ∨ R) := and_congr or_comm or_comm

theorem and_or_left [BI PROP] {P Q R : PROP} : P ∧ (Q ∨ R) ⊣⊢ P ∧ Q ∨ P ∧ R :=
  ⟨imp_elim_swap <| or_elim (imp_intro_swap or_intro_l) (imp_intro_swap or_intro_r),
   and_intro (or_elim and_elim_l and_elim_l)
    (or_elim (or_intro_left_trans and_elim_r) (or_intro_right_trans and_elim_r))⟩

theorem and_or_right [BI PROP] {P Q R : PROP} : (P ∨ Q) ∧ R ⊣⊢ (P ∧ R) ∨ (Q ∧ R) := calc
  _ ⊣⊢ R ∧ (P ∨ Q)       := and_comm
  _ ⊣⊢ (R ∧ P) ∨ (R ∧ Q) := and_or_left
  _ ⊣⊢ (P ∧ R) ∨ (Q ∧ R) := or_congr and_comm and_comm

theorem and_exists_left [BI PROP] [Quantifiers PROP] {P : PROP} {Ψ : α → PROP} : P ∧ (∃ a, Ψ a) ⊣⊢ ∃ a, P ∧ Ψ a :=
  ⟨imp_elim_swap <| exists_elim fun _ =>
    imp_intro_swap (exists_intro (Ψ := fun a => iprop(P ∧ Ψ a)) _),
   exists_elim fun _ => and_mono_right (exists_intro _)⟩

theorem and_exists_right [BI PROP] [Quantifiers PROP] {Φ : α → PROP} {P : PROP} : (∃ a, Φ a) ∧ P ⊣⊢ ∃ a, Φ a ∧ P := calc
  _ ⊣⊢ P ∧ ∃ a, Φ a := and_comm
  _ ⊣⊢ ∃ a, P ∧ Φ a := and_exists_left
  _ ⊣⊢ ∃ a, Φ a ∧ P := exists_congr fun _ => and_comm

theorem or_exists [BI PROP] [Quantifiers PROP] {Φ Ψ : α → PROP} : (∃ a, Φ a ∨ Ψ a) ⊣⊢ (∃ a, Φ a) ∨ (∃ a, Ψ a) :=
  ⟨exists_elim fun a => or_elim (or_intro_left_trans (exists_intro a)) (or_intro_right_trans (exists_intro a)),
   or_elim (exists_mono fun _ => or_intro_l) (exists_mono fun _ => or_intro_r)⟩

theorem and_forall_ite [BI PROP] [Quantifiers PROP] {P Q : PROP} :
    P ∧ Q ⊣⊢ all (fun b : Bool => if b then P else Q) :=
  ⟨forall_intro (·.casesOn and_elim_r and_elim_l),
   and_intro (forall_elim true) (forall_elim false)⟩

theorem or_exists_ite [BI PROP] [Quantifiers PROP] {P Q : PROP} :
    P ∨ Q ⊣⊢ someOf (fun b : Bool => if b then P else Q) :=
  ⟨or_elim (exists_intro (Ψ:=fun b => if b then P else Q) true)
           (exists_intro (Ψ:=fun b => if b then P else Q) false),
   exists_elim (Bool.rec or_intro_r or_intro_l ·)⟩

instance bi_and_monoid [BI PROP] : LawfulBigOp and (iprop(True) : PROP) Equivalent where
  refl := .rfl
  symm h := h.symm
  trans h1 h2 := h1.trans h2
  comm := and_comm
  assoc := and_assoc
  left_id := left_id
  congr_l := and_congr_left

/-! # BI -/

theorem sep_mono_left [BI PROP] {P P' Q : PROP} (h : P ⊢ P') : P ∗ Q ⊢ P' ∗ Q := sep_mono h .rfl

theorem sep_mono_right [BI PROP] {P Q Q' : PROP} (h : Q ⊢ Q') : P ∗ Q ⊢ P ∗ Q' := sep_mono .rfl h

@[rw_mono_rule]
theorem sep_congr [BI PROP] {P P' Q Q' : PROP} (h1 : P ⊣⊢ Q) (h2 : P' ⊣⊢ Q') :
    (P ∗ P') ⊣⊢ (Q ∗ Q') := ⟨sep_mono h1.1 h2.1, sep_mono h1.2 h2.2⟩

theorem sep_congr_left [BI PROP] {P P' Q : PROP} (h : P ⊣⊢ P') : P ∗ Q ⊣⊢ P' ∗ Q := sep_congr h .rfl

theorem sep_congr_right [BI PROP] {P Q Q' : PROP} (h : Q ⊣⊢ Q') : P ∗ Q ⊣⊢ P ∗ Q' := sep_congr .rfl h

@[rw_mono_rule]
theorem wand_mono [BI PROP] {P P' Q Q' : PROP} (h1 : Q ⊢ P) (h2 : P' ⊢ Q') :
    (P -∗ P') ⊢ Q -∗ Q' := by
  apply wand_intro
  calc
    _ ⊢ (P -∗ P') ∗ P := sep_mono_right h1
    _ ⊢ P'            := wand_elim .rfl
    _ ⊢ Q'            := h2

theorem wand_mono_left [BI PROP] {P P' Q : PROP} (h : P' ⊢ P) : (P -∗ Q) ⊢ P' -∗ Q := wand_mono h .rfl

theorem wand_mono_right [BI PROP] {P Q Q' : PROP} (h : Q ⊢ Q') : (P -∗ Q) ⊢ P -∗ Q' := wand_mono .rfl h

@[rw_mono_rule]
theorem wand_congr [BI PROP] {P P' Q Q' : PROP} (h1 : P ⊣⊢ Q) (h2 : P' ⊣⊢ Q') :
    (P -∗ P') ⊣⊢ (Q -∗ Q') := ⟨wand_mono h1.2 h2.1, wand_mono h1.1 h2.2⟩

theorem wand_congr_left [BI PROP] {P P' Q : PROP} (h : P ⊣⊢ P') : (P -∗ Q) ⊣⊢ (P' -∗ Q) :=
  wand_congr h .rfl

theorem wand_congr_right [BI PROP] {P Q Q' : PROP} (h : Q ⊣⊢ Q') : (P -∗ Q) ⊣⊢ (P -∗ Q') :=
  wand_congr .rfl h

theorem sep_comm [BI PROP] {P Q : PROP} : P ∗ Q ⊣⊢ Q ∗ P := ⟨sep_symm, sep_symm⟩
instance [BI PROP] : Commutative (α := PROP) Equivalent sep := ⟨sep_comm⟩

theorem sep_assoc [BI PROP] {P Q R : PROP} : (P ∗ Q) ∗ R ⊣⊢ P ∗ Q ∗ R := by
  refine ⟨sep_assoc_l, ?_⟩
  calc
    _ ⊢ (R ∗ Q) ∗ P := (sep_comm.trans <| sep_congr_left sep_comm).mp
    _ ⊢ R ∗ Q ∗ P   := sep_assoc_l
    _ ⊢ (P ∗ Q) ∗ R := (sep_comm.trans <| sep_congr_right sep_comm).mpr
instance [BI PROP] : Associative (α := PROP) Equivalent sep := ⟨sep_assoc⟩

theorem sep_left_comm [BI PROP] {P Q R : PROP} : P ∗ Q ∗ R ⊣⊢ Q ∗ P ∗ R := calc
  _ ⊣⊢ (P ∗ Q) ∗ R := sep_assoc.symm
  _ ⊣⊢ (Q ∗ P) ∗ R := sep_congr_left sep_comm
  _ ⊣⊢ Q ∗ P ∗ R   := sep_assoc

theorem sep_right_comm [BI PROP] {P Q R : PROP} : (P ∗ Q) ∗ R ⊣⊢ (P ∗ R) ∗ Q := calc
  _ ⊣⊢ P ∗ Q ∗ R   := sep_assoc
  _ ⊣⊢ P ∗ R ∗ Q   := sep_congr_right sep_comm
  _ ⊣⊢ (P ∗ R) ∗ Q := sep_assoc.symm

theorem sep_sep_sep_comm [BI PROP] {P Q R S : PROP} : (P ∗ Q) ∗ (R ∗ S) ⊣⊢ (P ∗ R) ∗ (Q ∗ S) := calc
  _ ⊣⊢ P ∗ Q ∗ R ∗ S   := sep_assoc
  _ ⊣⊢ P ∗ R ∗ Q ∗ S   := sep_congr_right sep_left_comm
  _ ⊣⊢ (P ∗ R) ∗ Q ∗ S := sep_assoc.symm

instance [BI PROP] : LeftId (α := PROP) Equivalent emp sep := ⟨emp_sep⟩

theorem sep_emp [BI PROP] {P : PROP} : P ∗ emp ⊣⊢ P := sep_comm.trans emp_sep

instance [BI PROP] : RightId (α := PROP) Equivalent emp sep := ⟨sep_emp⟩

instance bi_sep_monoid [BI PROP] : LawfulBigOp sep (emp : PROP) Equivalent where
  refl := .rfl
  symm h := h.symm
  trans h1 h2 := h1.trans h2
  comm := sep_comm
  assoc := sep_assoc
  left_id := left_id
  congr_l := sep_congr_left

theorem true_sep_mpr [BI PROP] {P : PROP} : P ⊢ True ∗ P :=
  emp_sep.2.trans (sep_mono_left true_intro)

theorem sep_true_mpr [BI PROP] {P : PROP} : P ⊢ P ∗ True :=
  true_sep_mpr.trans sep_comm.mp

theorem wand_intro_left [BI PROP] {P Q R : PROP} (h : Q ∗ P ⊢ R) : P ⊢ Q -∗ R :=
  wand_intro <| sep_symm.trans h

theorem wand_elim_swap [BI PROP] {P Q R : PROP} (h : Q ⊢ P -∗ R) : P ∗ Q ⊢ R :=
  sep_symm.trans (wand_elim h)

theorem wand_elim_left [BI PROP] {P Q : PROP} : (P -∗ Q) ∗ P ⊢ Q := wand_elim .rfl

theorem false_sep [BI PROP] {P : PROP} : False ∗ P ⊣⊢ False :=
  ⟨(sep_mono_left (P' := iprop(P -∗ False)) false_elim).trans wand_elim_left, false_elim⟩

instance [BI PROP] : LeftAbsorb (· ⊣⊢@{PROP} ·) iprop(False) sep where
  left_absorb := false_sep

theorem sep_false [BI PROP] {P : PROP} : P ∗ False ⊣⊢ False := sep_comm.trans false_sep

instance [BI PROP] : RightAbsorb (· ⊣⊢@{PROP} ·) iprop(False) sep where
  right_absorb := sep_false

theorem wand_elim_right [BI PROP] {P Q : PROP} : P ∗ (P -∗ Q) ⊢ Q := wand_elim_swap .rfl

theorem sep_or_left [BI PROP] {P Q R : PROP} : P ∗ (Q ∨ R) ⊣⊢ (P ∗ Q) ∨ (P ∗ R) :=
  ⟨wand_elim_swap <| or_elim (wand_intro_left or_intro_l) (wand_intro_left or_intro_r),
   or_elim (sep_mono_right or_intro_l) (sep_mono_right or_intro_r)⟩

theorem sep_or_right [BI PROP] {P Q R : PROP} : (P ∨ Q) ∗ R ⊣⊢ (P ∗ R) ∨ (Q ∗ R) := calc
  _ ⊣⊢ R ∗ (P ∨ Q)       := sep_comm
  _ ⊣⊢ (R ∗ P) ∨ (R ∗ Q) := sep_or_left
  _ ⊣⊢ (P ∗ R) ∨ (Q ∗ R) := or_congr sep_comm sep_comm

theorem sep_exists_left [BI PROP] [Quantifiers PROP] {P : PROP} {Ψ : α → PROP} : P ∗ (∃ a, Ψ a) ⊣⊢ ∃ a, P ∗ Ψ a :=
  ⟨wand_elim_swap <| exists_elim fun _ =>
    wand_intro_left (exists_intro (Ψ := fun a => iprop(P ∗ Ψ a)) _),
   exists_elim fun _ => sep_mono_right (exists_intro _)⟩

theorem sep_exists_right [BI PROP] [Quantifiers PROP] {Φ : α → PROP} {Q : PROP} : (∃ a, Φ a) ∗ Q ⊣⊢ ∃ a, Φ a ∗ Q := calc
  _ ⊣⊢ Q ∗ ∃ a, Φ a := sep_comm
  _ ⊣⊢ ∃ a, Q ∗ Φ a := sep_exists_left
  _ ⊣⊢ ∃ a, Φ a ∗ Q := exists_congr fun _ => sep_comm

theorem sep_intro_emp_valid_left [BI PROP] {P Q R : PROP} (h1 : ⊢ P) (h2 : R ⊢ Q) : R ⊢ P ∗ Q := calc
  R ⊢ Q       := h2
  _ ⊢ emp ∗ Q := emp_sep.mpr
  _ ⊢ P ∗ Q   := sep_mono_left h1

theorem sep_intro_emp_valid_right [BI PROP] {P Q R : PROP} (h1 : R ⊢ P) (h2 : ⊢ Q) : R ⊢ P ∗ Q := calc
  R ⊢ P       := h1
  _ ⊢ P ∗ emp := sep_emp.mpr
  _ ⊢ P ∗ Q   := sep_mono_right h2

theorem sep_elim_emp_valid_left [BI PROP] {P Q R : PROP} (h1 : ⊢ P) (h2 : P ∗ R ⊢ Q) : R ⊢ Q := calc
  R ⊢ emp ∗ R := emp_sep.mpr
  _ ⊢ P ∗ R   := sep_mono_left h1
  _ ⊢ Q       := h2

theorem sep_elim_emp_valid_right [BI PROP] {P Q R : PROP} (h1 : ⊢ P) (h2 : R ∗ P ⊢ Q) : R ⊢ Q := calc
  R ⊢ R ∗ emp := sep_emp.mpr
  _ ⊢ R ∗ P   := sep_mono_right h1
  _ ⊢ Q       := h2

theorem sep_and_left [BI PROP] {P Q R : PROP} : P ∗ (Q ∧ R) ⊢ (P ∗ Q) ∧ (P ∗ R) :=
  and_intro (sep_mono_right and_elim_l) (sep_mono_right and_elim_r)

theorem sep_and_right [BI PROP] {P Q R : PROP} : (P ∧ Q) ∗ R ⊢ (P ∗ R) ∧ (Q ∗ R) :=
  and_intro (sep_mono_left and_elim_l) (sep_mono_left and_elim_r)

theorem sep_forall_left [BI PROP] [Quantifiers PROP] {P : PROP} {Ψ : α → PROP} : P ∗ (∀ a, Ψ a) ⊢ ∀ a, P ∗ Ψ a :=
  forall_intro (sep_mono_right <| forall_elim ·)

theorem sep_forall_right [BI PROP] [Quantifiers PROP] {Φ : α → PROP} {Q : PROP} : (∀ a, Φ a) ∗ Q ⊢ ∀ a, Φ a ∗ Q :=
  forall_intro (sep_mono_left <| forall_elim ·)

theorem wand_rfl [BI PROP] {P : PROP} : ⊢ P -∗ P := wand_intro emp_sep.1

theorem wand_curry [BI PROP] {P Q R : PROP} : (P -∗ Q -∗ R) ⊣⊢ ((P ∗ Q) -∗ R) := by
  refine ⟨?_, ?_⟩
  · refine wand_intro_left ?_
    calc
      _ ⊢ (Q ∗ P) ∗ (P -∗ Q -∗ R) := sep_mono_left sep_symm
      _ ⊢ Q ∗ P ∗ (P -∗ Q -∗ R)   := sep_assoc.mp
      _ ⊢ R                       := wand_elim_swap <| wand_elim_swap .rfl
  · refine wand_intro_left <| wand_intro_left ?_
    calc
      _ ⊢ (Q ∗ P) ∗ (P ∗ Q -∗ R) := sep_assoc.mpr
      _ ⊢ (P ∗ Q) ∗ (P ∗ Q -∗ R) := sep_mono_left sep_symm
      _ ⊢ R                      := wand_elim_swap .rfl

theorem false_wand [BI PROP] {P : PROP} : (False -∗ P) ⊣⊢ True :=
  ⟨true_intro, wand_intro_left <|
    (sep_mono_left (P' := iprop(True -∗ P)) false_elim).trans wand_elim_left⟩

theorem wand_apply [BI PROP] {P Q R S : PROP} (h1 : P ⊢ Q -∗ R) (h2 : S ⊢ P ∗ Q) : S ⊢ R := calc
  _ ⊢ P ∗ Q        := h2
  _ ⊢ (Q -∗ R) ∗ Q := sep_mono_left h1
  _ ⊢ R            := wand_elim_left

theorem wand_trans [BI PROP] {P Q R : PROP} : (P -∗ Q) ∗ (Q -∗ R) ⊢ (P -∗ R) := by
  refine wand_intro_left ?_
  calc
    _ ⊢ (P ∗ (P -∗ Q)) ∗ (Q -∗ R) := sep_assoc.mpr
    _ ⊢ Q ∗ (Q -∗ R)              := sep_mono_left wand_elim_right
    _ ⊢ R                         := wand_elim_right

theorem wand_frame_left [BI PROP] {P Q R : PROP} : (Q -∗ R) ⊢ (P ∗ Q -∗ P ∗ R) :=
  wand_intro_left <| sep_assoc.1.trans <| sep_mono_right wand_elim_right

theorem wand_frame_right [BI PROP] {P Q R : PROP} : (Q -∗ R) ⊢ (Q ∗ P -∗ R ∗ P) := by
  refine wand_intro_left ?_
  calc
    _ ⊢ (Q -∗ R) ∗ Q ∗ P   := sep_symm
    _ ⊢ ((Q -∗ R) ∗ Q) ∗ P := sep_assoc.mpr
    _ ⊢ R ∗ P              := sep_mono_left wand_elim_left

theorem wand_elim_left_trans [BI PROP] {P Q R : PROP} (h : Q ⊢ P -∗ R) : Q ∗ P ⊢ R :=
  (sep_mono_left h).trans wand_elim_left

@[rw_mono_rule]
theorem wandIff_congr [BI PROP] {P P' Q Q' : PROP} (h1 : P ⊣⊢ Q) (h2 : P' ⊣⊢ Q') :
    (P ∗-∗ P') ⊣⊢ (Q ∗-∗ Q') := and_congr (wand_congr h1 h2) (wand_congr h2 h1)

theorem wandIff_congr_left [BI PROP] {P P' Q : PROP} (h : P ⊣⊢ P') : (P ∗-∗ Q) ⊣⊢ (P' ∗-∗ Q) :=
  wandIff_congr h .rfl

theorem wandIff_congr_right [BI PROP] {P Q Q' : PROP} (h : Q ⊣⊢ Q') : (P ∗-∗ Q) ⊣⊢ (P ∗-∗ Q') :=
  wandIff_congr .rfl h

theorem wandIff_refl [BI PROP] {P : PROP} : ⊢ P ∗-∗ P := and_intro wand_rfl wand_rfl

theorem wandIff_sym [BI PROP] {P Q : PROP} : (P ∗-∗ Q) ⊣⊢ (Q ∗-∗ P) :=
  ⟨and_symm, and_symm⟩

theorem wandIff_trans [BI PROP] {P Q R : PROP} :
    (P ∗-∗ Q) ∗ (Q ∗-∗ R) ⊢ (P ∗-∗ R) := by
  apply and_intro
  · exact (sep_mono and_elim_l and_elim_l).trans wand_trans
  · calc
      _ ⊢ (Q -∗ P) ∗ (R -∗ Q) := sep_mono and_elim_r and_elim_r
      _ ⊢ (R -∗ Q) ∗ (Q -∗ P) := sep_comm.mp
      _ ⊢ R -∗ P              := wand_trans

theorem exists_wand_forall [BI PROP] [Quantifiers PROP] {P : PROP} {Ψ : α → PROP} :
    ((∃ x, Ψ x) -∗ P) ⊣⊢ (∀ x, Ψ x -∗ P) := by
  constructor
  · exact forall_intro (wand_mono_left <| exists_intro ·)
  · apply wand_intro
    refine sep_exists_left.mp.trans ?_
    refine exists_elim fun x => ?_
    exact (sep_mono_left <| forall_elim x).trans wand_elim_left

theorem and_parallel [BI PROP] {P1 P2 Q1 Q2 : PROP} :
    ⊢ (P1 ∧ P2) -∗ ((P1 -∗ Q1) ∧ (P2 -∗ Q2)) -∗ Q1 ∧ Q2 := by
  refine wand_intro <| wand_intro <| and_intro ?_ ?_
  · refine wand_elim <| wand_intro ?_
    calc
      _ ⊢ (emp ∗ P1 ∧ P2) ∗ (P1 -∗ Q1) := sep_mono_right and_elim_l
      _ ⊢ P1 ∗ (P1 -∗ Q1)              := sep_mono_left <| emp_sep.mp.trans and_elim_l
      _ ⊢ Q1                           := wand_elim_right
  · refine wand_elim <| wand_intro ?_
    calc
      _ ⊢ (emp ∗ P1 ∧ P2) ∗ (P2 -∗ Q2) := sep_mono_right and_elim_r
      _ ⊢ P2 ∗ (P2 -∗ Q2)              := sep_mono_left <| emp_sep.mp.trans and_elim_r
      _ ⊢ Q2                           := wand_elim_right

theorem iff_refl_alias [BI PROP] {Q P : PROP} : Q ⊢ iprop(P ↔ P) :=
  true_intro.trans <| and_intro (imp_intro and_elim_r) (imp_intro and_elim_r)

theorem iff_sym [BI PROP] {P Q : PROP} : (P ↔ Q) ⊣⊢ (Q ↔ P) :=
  ⟨and_intro and_elim_r and_elim_l, and_intro and_elim_r and_elim_l⟩

theorem iff_trans [BI PROP] {P Q R : PROP} : (P ↔ Q) ∧ (Q ↔ R) ⊢ (P ↔ R) := by
  apply and_intro
  · exact (and_mono and_elim_l and_elim_l).trans imp_trans
  · calc
      _ ⊢ (Q → P) ∧ (R → Q) := and_mono and_elim_r and_elim_r
      _ ⊢ (R → Q) ∧ (Q → P) := and_comm.mp
      _ ⊢ R → P             := imp_trans

theorem entails_imp [BI PROP] {P Q : PROP} (h : P ⊢ Q) : ⊢ P → Q :=
  imp_intro <| and_elim_r.trans h

theorem imp_entails [BI PROP] {P Q : PROP} [inst : Affine P] (h : ⊢ P → Q) : P ⊢ Q :=
  imp_mp (inst.affine.trans h) .rfl

theorem equiv_iff_thm [BI PROP] {P Q : PROP} (h : P ⊣⊢ Q) : ⊢ iprop(P ↔ Q) := by
  apply and_intro
  · exact imp_intro <| and_elim_r.trans h.mp
  · exact imp_intro <| and_elim_r.trans h.mpr

theorem iff_equiv [BI PROP] {P Q : PROP} [Affine P] [Affine Q] (h : ⊢ iprop(P ↔ Q)) :
    P ⊣⊢ Q := by
  constructor
  · refine (and_intro .rfl ?_).trans imp_elim_right
    calc
      _ ⊢ emp := Affine.affine
      _ ⊢ (P ↔ Q) := h
      _ ⊢ P → Q := and_elim_l
  · refine (and_intro .rfl ?_).trans imp_elim_right
    calc
      _ ⊢ emp := Affine.affine
      _ ⊢ (P ↔ Q) := h
      _ ⊢ Q → P := and_elim_r

theorem wand_entails [BI PROP] {P Q : PROP} (h : ⊢ P -∗ Q) : P ⊢ Q :=
  emp_sep.2.trans (wand_elim h)

theorem wand_entails_emp [BI PROP] {P Q : PROP} (h : (emp ⊢ (P -∗ Q))) : P ⊢ Q :=
 wand_entails h

theorem entails_wand [BI PROP] {P Q : PROP} (h : P ⊢ Q) : ⊢ P -∗ Q :=
  wand_intro (emp_sep.1.trans h)

theorem entails_wand_emp [BI PROP] {P Q : PROP} (h : P ⊢ Q) : emp ⊢ (P -∗ Q) :=
 entails_wand h

theorem equiv_wandIff [BI PROP] {P Q : PROP} (h : P ⊣⊢ Q) : ⊢ P ∗-∗ Q :=
  wandIff_refl.trans (wandIff_congr_left h).2

theorem wandIff_equiv [BI PROP] {P Q : PROP} (h : ⊢ P ∗-∗ Q) : P ⊣⊢ Q :=
  ⟨wand_entails (h.trans and_elim_l), wand_entails (h.trans and_elim_r)⟩

instance bi_or_monoid [BI PROP] : LawfulBigOp or (iprop(False) : PROP) Equivalent where
  refl := .rfl
  symm h := h.symm
  trans h1 h2 := h1.trans h2
  comm := or_comm
  assoc := or_assoc
  left_id := left_id
  congr_l := or_congr_left

/-! # Pure -/

theorem pure_elim [BI PROP] (φ : Prop) {Q R : PROP} (h1 : Q ⊢ ⌜φ⌝) (h2 : φ → Q ⊢ R) : Q ⊢ R :=
  (and_self (PROP := PROP)).2.trans <| imp_elim <| h1.trans <| pure_elim' fun h =>
    imp_intro_swap <| and_elim_l.trans (h2 h)

@[rw_mono_rule]
theorem pure_mono [BI PROP] {φ1 φ2 : Prop} (h : φ1 → φ2) : ⌜φ1⌝ ⊢ (⌜φ2⌝ : PROP) :=
  pure_elim' <| pure_intro ∘ h

theorem pure_congr [BI PROP] {φ1 φ2 : Prop} (h : φ1 ↔ φ2) : ⌜φ1⌝ ⊣⊢ (⌜φ2⌝ : PROP) :=
  ⟨pure_mono h.1,pure_mono h.2⟩

theorem pure_elim_left [BI PROP] {φ : Prop} {Q R : PROP} (h : φ → Q ⊢ R) : ⌜φ⌝ ∧ Q ⊢ R :=
  pure_elim _ and_elim_l <| and_elim_right_trans ∘ h

theorem pure_elim_right [BI PROP] {φ : Prop} {Q R : PROP} (h : φ → Q ⊢ R) : Q ∧ ⌜φ⌝ ⊢ R :=
  and_comm.1.trans (pure_elim_left h)

theorem pure_true [BI PROP] {φ : Prop} (h : φ) : ⌜φ⌝ ⊣⊢ (True : PROP) := eq_true h ▸ .rfl

theorem pure_false [BI PROP] {φ : Prop} (h : ¬ φ) : ⌜φ⌝ ⊣⊢ (False : PROP) := eq_false h ▸ .rfl

theorem pure_iff [BI PROP] {φ1 φ2 : Prop} (h : φ1 ↔ φ2) : ⌜φ1⌝ ⊣⊢ (⌜φ2⌝ : PROP) :=
  ⟨pure_mono h.mp, pure_mono h.mpr⟩

theorem pure_imp_intro [BI PROP] {φ : Prop} {P Q : PROP} (h : φ → P ⊢ Q) : P ⊢ ⌜φ⌝ → Q :=
  imp_intro (pure_elim_right h)

theorem pure_imp_elim [BI PROP] {φ : Prop} {R : PROP} (h : φ) : (⌜φ⌝ → R) ⊢ R :=
  (and_intro .rfl (pure_intro h)).trans imp_elim_left

theorem pure_and [BI PROP] {φ1 φ2 : Prop} : ⌜φ1⌝ ∧ (⌜φ2⌝ : PROP) ⊣⊢ ⌜φ1 ∧ φ2⌝ :=
  ⟨pure_elim φ1 and_elim_l fun h => and_elim_right_trans <| pure_mono <| And.intro h,
   and_intro (pure_mono And.left) (pure_mono And.right)⟩

theorem pure_or [BI PROP] {φ1 φ2 : Prop} : ⌜φ1⌝ ∨ (⌜φ2⌝ : PROP) ⊣⊢ ⌜φ1 ∨ φ2⌝ :=
  ⟨or_elim (pure_mono Or.inl) (pure_mono Or.inr),
   pure_elim' (·.elim (or_intro_left_trans ∘ pure_intro) (or_intro_right_trans ∘ pure_intro))⟩

theorem pure_imp [BI PROP] {φ1 φ2 : Prop} : ⌜φ1 → φ2⌝ ⊣⊢@{PROP} (⌜φ1⌝ → ⌜φ2⌝)   := by
  refine ⟨imp_intro <| pure_and.1.trans <| pure_mono (And.elim id), ?_⟩
  by_cases h : φ1
  · exact (imp_mp .rfl (pure_intro h)).trans (pure_mono fun h _ => h)
  · exact pure_intro h.elim

theorem pure_forall [BI PROP] [Quantifiers PROP] {φ : α → Prop} :  ⌜∀ x, φ x⌝ ⊣⊢@{PROP} (∀ x, ⌜φ x⌝) := by
  refine ⟨forall_intro fun _ => pure_mono (· _), ?_⟩
  by_cases h : ∃ x, ¬φ x
  · let ⟨x, h⟩ := h
    exact (forall_elim x).trans (pure_mono h.elim)
  · exact pure_intro fun x => Classical.not_not.1 <| mt (⟨x, ·⟩) h

theorem pure_exists [BI PROP] [Quantifiers PROP] {φ : α → Prop} : (∃ x, ⌜φ x⌝ : PROP) ⊣⊢ ⌜∃ x, φ x⌝ :=
  ⟨exists_elim fun a => pure_mono (⟨a, ·⟩),
   pure_elim' fun ⟨x, h⟩ => (pure_intro h).trans (exists_intro (Ψ := fun a => iprop(⌜φ a⌝)) x)⟩

theorem pure_alt {PROP : Type _} [BI PROP] [Quantifiers PROP] (φ : Prop) :
    (⌜φ⌝ : PROP) ⊣⊢ ∃ _ : φ, True :=
  (pure_congr ⟨fun h => ⟨h, trivial⟩, fun ⟨h, _⟩ => h⟩).trans pure_exists.symm

theorem pure_wand_forall [BI PROP] [Quantifiers PROP] {φ : Prop} {P : PROP} [Absorbing P] :
    (⌜φ⌝ -∗ P) ⊣⊢ (∀ _ : φ, P) := by
  constructor
  · refine forall_intro fun hφ => ?_
    calc
      _ ⊢ (⌜φ⌝ -∗ P) ∗ emp := sep_emp.mpr
      _ ⊢ (⌜φ⌝ -∗ P) ∗ ⌜φ⌝ := sep_mono_right <| pure_intro hφ
      _ ⊢ P                := wand_elim_left
  · apply wand_intro_left
    apply wand_elim
    refine pure_elim' fun hφ => ?_
    apply wand_intro_left
    calc
      _ ⊢ P ∗ True := sep_mono_left <| forall_elim hφ
      _ ⊢ True ∗ P := sep_comm.mp
      _ ⊢ P        := absorbing

/-! # Affine -/

@[rw_mono_rule]
theorem affinely_congr [BI PROP] {P P' : PROP} (h : P ⊣⊢ P') :
    <affine> P ⊣⊢ <affine> P' := and_congr_right h

theorem affinely_elim_emp [BI PROP] {P : PROP} : <affine> P ⊢ emp := and_elim_l

theorem affinely_elim [BI PROP] {P : PROP} : <affine> P ⊢ P := and_elim_r

@[rw_mono_rule]
theorem affinely_mono [BI PROP] {P Q : PROP} : (P ⊢ Q) → <affine> P ⊢ <affine> Q := and_mono_right

theorem affinely_idem [BI PROP] {P : PROP} : <affine> <affine> P ⊣⊢ <affine> P :=
  and_assoc.symm.trans (and_congr_left and_self)

theorem affinely_intro_of_affinely [BI PROP] {P Q : PROP}
    (h : <affine> P ⊢ Q) : <affine> P ⊢ <affine> Q :=
  affinely_idem.mpr.trans (affinely_mono h)

theorem affinely_intro_affinely [BI PROP] {P Q : PROP} (h : P ⊢ <affine> Q) :
    <affine> P ⊢ <affine> Q := (affinely_mono h).trans affinely_idem.1

theorem affinely_false [BI PROP] : <affine> False ⊣⊢ (False : PROP) := and_false

theorem affinely_emp [BI PROP] : <affine> emp ⊣⊢ (emp : PROP) := and_self

theorem affinely_or [BI PROP] {P Q : PROP} : <affine> (P ∨ Q) ⊣⊢ <affine> P ∨ <affine> Q := and_or_left

theorem affinely_and [BI PROP] {P Q : PROP} : <affine> (P ∧ Q) ⊣⊢ <affine> P ∧ <affine> Q := by
  calc
    _ ⊣⊢ (emp ∧ emp) ∧ P ∧ Q    := and_congr_left and_self.symm
    _ ⊣⊢ emp ∧ emp ∧ P ∧ Q      := and_assoc
    _ ⊣⊢ emp ∧ P ∧ <affine> Q   := and_congr_right ?_
    _ ⊣⊢ (emp ∧ P) ∧ <affine> Q := and_assoc.symm
  calc
    _ ⊣⊢ (emp ∧ P) ∧ Q := and_assoc.symm
    _ ⊣⊢ (P ∧ emp) ∧ Q := and_congr_left and_comm
    _ ⊣⊢ P ∧ emp ∧ Q   := and_assoc

theorem affinely_sep_mpr [BI PROP] {P Q : PROP} : <affine> P ∗ <affine> Q ⊢ <affine> (P ∗ Q) :=
  and_intro
    (sep_mono affinely_elim_emp affinely_elim_emp |>.trans sep_emp.1)
    (sep_mono affinely_elim affinely_elim)

theorem affinely_sep_right [BI PROP] [BIPositive PROP] {P Q : PROP} :
    <affine> (P ∗ Q) ⊢ P ∗ <affine> Q := calc
  _ ⊢ <affine> (Q ∗ P) := affinely_mono sep_symm
  _ ⊢ <affine> Q ∗ P   := affinely_sep_l
  _ ⊢ P ∗ <affine> Q   := sep_symm

theorem affinely_sep [BI PROP] [BIPositive PROP] {P Q : PROP} :
    <affine> (P ∗ Q) ⊣⊢ <affine> P ∗ <affine> Q := by
  refine ⟨?_, affinely_sep_mpr⟩
  calc
    _ ⊢ <affine> <affine> (P ∗ Q) := affinely_idem.mpr
    _ ⊢ <affine> (P ∗ <affine> Q) := affinely_mono affinely_sep_right
    _ ⊢ <affine> P ∗ <affine> Q   := affinely_sep_l

theorem affinely_forall [BI PROP] [Quantifiers PROP] {Φ : α → PROP} : <affine> (∀ a, Φ a) ⊢ ∀ a, <affine> (Φ a) :=
  forall_intro fun a => affinely_mono (forall_elim a)

theorem affinely_exists [BI PROP] [Quantifiers PROP] {Φ : α → PROP} : <affine> (∃ a, Φ a) ⊣⊢ ∃ a, <affine> (Φ a) :=
  and_exists_left

theorem affinely_true [BI PROP] : <affine> True ⊣⊢ (emp : PROP) :=
  ⟨and_elim_l, and_intro .rfl true_intro⟩

theorem affinely_and_left [BI PROP] {P Q : PROP} : <affine> P ∧ Q ⊣⊢ <affine> (P ∧ Q) := and_assoc

theorem affinely_and_right [BI PROP] {P Q : PROP} : P ∧ <affine> Q ⊣⊢ <affine> (P ∧ Q) := calc
  _ ⊣⊢ (P ∧ emp) ∧ Q := and_assoc.symm
  _ ⊣⊢ (emp ∧ P) ∧ Q := and_congr_left and_comm
  _ ⊣⊢ emp ∧ P ∧ Q   := and_assoc

theorem affinely_and_left_right [BI PROP] {P Q : PROP} : <affine> P ∧ Q ⊣⊢ P ∧ <affine> Q :=
  affinely_and_left.trans affinely_and_right.symm

/-! # Affine instances -/

instance emp_affine [BI PROP] : Affine (PROP := PROP) iprop(emp) where
  affine := .rfl

theorem affine_mono [BI PROP] {P Q : PROP} (h : P ⊢ Q) [Affine Q] : Affine P where
  affine := h.trans affine

instance false_affine [BI PROP] : Affine (PROP := PROP) iprop(False) where
  affine := false_elim

instance and_affine_left [BI PROP] (P Q : PROP) [Affine P] : Affine iprop(P ∧ Q) where
  affine := and_elim_l.trans affine

instance and_affine_right [BI PROP] (P Q : PROP) [Affine Q] : Affine iprop(P ∧ Q) where
  affine := and_elim_r.trans affine

instance or_affine [BI PROP] (P Q : PROP) [Affine P] [Affine Q] : Affine iprop(P ∨ Q) where
  affine := or_elim affine affine

instance forall_affine [Inhabited α] [BI PROP] [Quantifiers PROP] (Φ : α → PROP) [∀ x, Affine (Φ x)] :
    Affine iprop(∀ x, Φ x) where
  affine := (forall_elim default).trans affine

instance exists_affine [BI PROP] [Quantifiers PROP] (Φ : α → PROP) [∀ x, Affine (Φ x)] : Affine iprop(∃ x, Φ x) where
  affine := exists_elim fun _ => affine

instance sep_affine [BI PROP] (P Q : PROP) [Affine P] [Affine Q] : Affine iprop(P ∗ Q) where
  affine := (sep_mono affine affine).trans sep_emp.1

instance affinely_affine [BI PROP] (P : PROP) : Affine iprop(<affine> P) where
  affine := affinely_elim_emp

instance [Connectives PROP] : Inhabited PROP where
  default := emp

theorem pure_imp_forall [BI PROP] [Quantifiers PROP] {φ : Prop} {P : PROP} :
    (⌜φ⌝ → P) ⊣⊢ (∀ _ : φ, P) :=
  ⟨forall_intro pure_imp_elim, imp_intro_swap <| pure_elim_left (forall_elim ·)⟩

/-! # Absorbing -/

@[rw_mono_rule]
theorem absorbingly_congr [BI PROP] {P P' : PROP} (h : P ⊣⊢ P') :
    <absorb> P ⊣⊢ <absorb> P' := sep_congr_right h

theorem absorbingly_intro [BI PROP] {P : PROP} : P ⊢ <absorb> P := true_sep_mpr

@[rw_mono_rule]
theorem absorbingly_mono [BI PROP] {P Q : PROP} : (P ⊢ Q) → <absorb> P ⊢ <absorb> Q := sep_mono_right

theorem absorbingly_idem [BI PROP] {P : PROP} : <absorb> <absorb> P ⊣⊢ <absorb> P :=
  ⟨sep_assoc.2.trans (sep_mono_left true_intro), absorbingly_intro⟩

instance absorbingly_absorbing [BI PROP] (P : PROP) : Absorbing iprop(<absorb> P) where
  absorbing := absorbingly_idem.1

theorem absorbingly_pure {φ : Prop} [BI PROP] : <absorb> ⌜φ⌝ ⊣⊢ (⌜φ⌝ : PROP) :=
  ⟨wand_elim_swap <| pure_elim' fun h => wand_intro_left <| pure_intro h, absorbingly_intro⟩

theorem absorbingly_true [BI PROP] : <absorb> True ⊣⊢ (True : PROP) := absorbingly_pure

theorem absorbingly_or [BI PROP] {P Q : PROP} : <absorb> (P ∨ Q) ⊣⊢ <absorb> P ∨ <absorb> Q :=
  sep_or_left

theorem absorbingly_and [BI PROP] {P Q : PROP} : <absorb> (P ∧ Q) ⊢ <absorb> P ∧ <absorb> Q :=
  and_intro (absorbingly_mono and_elim_l) (absorbingly_mono and_elim_r)

theorem absorbingly_forall [BI PROP] [Quantifiers PROP] {Φ : α → PROP} : <absorb> (∀ a, Φ a) ⊢ ∀ a, <absorb> (Φ a) :=
  forall_intro fun a => absorbingly_mono (forall_elim a)

theorem absorbingly_exists [BI PROP] [Quantifiers PROP] {Φ : α → PROP} :
    <absorb> (∃ a, Φ a) ⊣⊢ ∃ a, <absorb> (Φ a) := by
  simp [absorbingly, sep_exists_left]

theorem absorbingly_sep [BI PROP] {P Q : PROP} : <absorb> (P ∗ Q) ⊣⊢ <absorb> P ∗ <absorb> Q := calc
  _ ⊣⊢ True ∗ <absorb> (P ∗ Q) := absorbingly_idem.symm
  _ ⊣⊢ True ∗ P ∗ True ∗ Q     := sep_congr_right sep_left_comm
  _ ⊣⊢ (True ∗ P) ∗ True ∗ Q   := sep_assoc.symm

theorem absorbingly_emp [BI PROP] : <absorb> (emp : PROP) ⊣⊢ True := sep_emp

theorem absorbingly_wand [BI PROP] {P Q : PROP} : <absorb> (P -∗ Q) ⊢ <absorb> P -∗ <absorb> Q :=
  wand_intro_left <| absorbingly_sep.2.trans <| absorbingly_mono wand_elim_right

theorem absorbingly_sep_left [BI PROP] {P Q : PROP} : <absorb> P ∗ Q ⊣⊢ <absorb> (P ∗ Q) := sep_assoc

theorem absorbingly_sep_right [BI PROP] {P Q : PROP} : P ∗ <absorb> Q ⊣⊢ <absorb> (P ∗ Q) :=
  sep_left_comm

theorem absorbingly_sep_left_right [BI PROP] {P Q : PROP} : <absorb> P ∗ Q ⊣⊢ P ∗ <absorb> Q :=
  absorbingly_sep_left.trans absorbingly_sep_right.symm

theorem affinely_absorbingly [BI PROP] [BIPositive PROP] {P : PROP} :
    <affine> <absorb> P ⊣⊢ <affine> P := calc
  _ ⊣⊢ <affine> True ∗ <affine> P := affinely_sep
  _ ⊣⊢ emp ∗ <affine> P           := sep_congr_left affinely_true
  _ ⊣⊢ <affine> P                 := emp_sep

theorem affinely_absorbingly_elim [BI PROP] {P : PROP} [BIPositive PROP] :
    <affine> <absorb> P ⊣⊢ <affine> P :=
  ⟨affinely_absorbingly.mp, affinely_mono absorbingly_intro⟩

/-! # Absorbing instances -/

instance pure_absorbing [BI PROP] (φ : Prop) : Absorbing iprop(⌜φ⌝ : PROP) where
  absorbing := absorbingly_pure.1

instance and_absorbing [BI PROP] (P Q : PROP) [Absorbing P] [Absorbing Q] :
    Absorbing iprop(P ∧ Q) where
  absorbing := absorbingly_and.trans (and_mono absorbing absorbing)

instance or_absorbing [BI PROP] (P Q : PROP) [Absorbing P] [Absorbing Q] :
    Absorbing iprop(P ∨ Q) where
  absorbing := absorbingly_or.1.trans (or_mono absorbing absorbing)

instance forall_absorbing [BI PROP] [Quantifiers PROP] (Φ : α → PROP) [∀ x, Absorbing (Φ x)] :
    Absorbing iprop(∀ x, Φ x) where
  absorbing := absorbingly_forall.trans (forall_mono fun _ => absorbing)

instance exists_absorbing [BI PROP] [Quantifiers PROP] (Φ : α → PROP) [∀ x, Absorbing (Φ x)] :
    Absorbing iprop(∃ x, Φ x) where
  absorbing := absorbingly_exists.1.trans (exists_mono fun _ => absorbing)

instance sep_absorbing_left [BI PROP] (P Q : PROP) [Absorbing P] : Absorbing iprop(P ∗ Q) where
  absorbing := absorbingly_sep_left.2.trans (sep_mono_left absorbing)

instance sep_absorbing_right [BI PROP] (P Q : PROP) [Absorbing Q] : Absorbing iprop(P ∗ Q) where
  absorbing := absorbingly_sep_right.2.trans (sep_mono_right absorbing)

instance (priority := default + 10) bi_affine_absorbing [BI PROP] [BIAffine PROP]
    (P : PROP) : Absorbing P where
  absorbing := (sep_mono_left affine).trans emp_sep.1

/-! # Affine / Absorbing Propositions -/

theorem affine_affinely [BI PROP] (P : PROP) [Affine P] : <affine> P ⊣⊢ P :=
  ⟨affinely_elim, and_intro affine .rfl⟩

theorem biaffine_iff_true_emp [BI PROP] : BIAffine PROP ↔ (True : PROP) ⊢ emp :=
  ⟨fun _ => affine, fun h => ⟨true_intro.trans h⟩⟩

theorem biaffine_of_true_affine [BI PROP] [Affine (iprop(True) : PROP)] : BIAffine PROP :=
  biaffine_iff_true_emp.2 affine

theorem absorbing_absorbingly [BI PROP] {P : PROP} [Absorbing P] : <absorb> P ⊣⊢ P :=
  ⟨absorbing, absorbingly_intro⟩

theorem absorbing_of_emp_absorbing [BI PROP] [Absorbing (emp : PROP)] (P : PROP) : Absorbing P where
  absorbing := calc
    _ ⊢ <absorb> (emp ∗ P) := absorbingly_mono emp_sep.mpr
    _ ⊢ <absorb> emp ∗ P   := absorbingly_sep_left.mpr
    _ ⊢ emp ∗ P            := sep_mono_left absorbing
    _ ⊢ P                  := emp_sep.mp

theorem sep_elim_left [BI PROP] {P Q : PROP} : [TCOr (Affine Q) (Absorbing P)] → P ∗ Q ⊢ P
  | TCOr.l => (sep_mono_right affine).trans sep_emp.1
  | TCOr.r => calc
    _ ⊢ P ∗ True := sep_mono_right true_intro
    _ ⊢ True ∗ P := sep_comm.mp
    _ ⊢ P        := absorbing

theorem sep_elim_right [BI PROP] {P Q : PROP} [TCOr (Affine P) (Absorbing Q)] : P ∗ Q ⊢ Q :=
  sep_comm.1.trans sep_elim_left

instance wand_absorbing_left [BI PROP] (P Q : PROP) [Absorbing P] : Absorbing iprop(P -∗ Q) where
  absorbing := by
    refine wand_intro_left ?_
    calc
      _ ⊢ (P ∗ True) ∗ (P -∗ Q) := sep_assoc.mpr
      _ ⊢ P ∗ (P -∗ Q)          := sep_mono_left sep_elim_left
      _ ⊢ Q                     := wand_elim_right

instance wand_absorbing_right [BI PROP] (P Q : PROP) [Absorbing Q] : Absorbing iprop(P -∗ Q) where
  absorbing := absorbingly_wand.trans (wand_mono absorbingly_intro absorbing)

theorem sep_and [BI PROP] {P Q : PROP}
    [TCOr (Affine P) (Absorbing Q)] [TCOr (Affine Q) (Absorbing P)] : P ∗ Q ⊢ P ∧ Q :=
  and_intro sep_elim_left sep_elim_right

theorem affinely_intro [BI PROP] {P Q : PROP} [Affine P] (h : P ⊢ Q) : P ⊢ <affine> Q :=
  (affine_affinely _).2.trans (affinely_mono h)

theorem emp_and [BI PROP] {P : PROP} [Affine P] : emp ∧ P ⊣⊢ P :=
  ⟨and_elim_r, and_intro affine .rfl⟩

instance emp_and_biaffine [BI PROP] [BIAffine PROP] : LeftId (α := PROP) Equivalent emp and := ⟨emp_and⟩

theorem and_emp [BI PROP] {P : PROP} [Affine P] : P ∧ emp ⊣⊢ P := and_comm.trans emp_and

instance and_emp_biaffine [BI PROP] [BIAffine PROP] : RightId (α := PROP) Equivalent emp and := ⟨and_emp⟩

theorem emp_or [BI PROP] {P : PROP} [Affine P] : emp ∨ P ⊣⊢ emp := ⟨or_elim .rfl affine, or_intro_l⟩

theorem emp_wand [BI PROP] {P : PROP} : (emp -∗ P) ⊣⊢ P :=
  ⟨emp_sep.mpr.trans wand_elim_right, wand_intro_left emp_sep.mp⟩

theorem wandM_sound [BI PROP] {mP : Option PROP} {Q : PROP} :
    (mP -∗? Q) ⊣⊢ (mP.getD emp -∗ Q) := by
  cases mP <;> simp [BIBase.wandM]
  exact emp_wand.symm

theorem or_emp [BI PROP] {P : PROP} [Affine P] : P ∨ emp ⊣⊢ emp := or_comm.trans emp_or

theorem true_emp [BI PROP] [h : BIAffine PROP] : (True : PROP) ⊣⊢ emp :=
  ⟨biaffine_iff_true_emp.1 h, true_intro⟩

theorem pure_emp [BI PROP] [BIAffine PROP] {φ : Prop} (h : φ) : ⌜φ⌝ ⊣⊢ (emp : PROP) :=
  (pure_true h).trans true_emp

theorem True_affine_all_affine [BI PROP] [Affine (iprop(True) : PROP)] (P : PROP) : Affine P where
  affine := true_intro.trans (Affine.affine (P := iprop((True : PROP))))

instance [BI PROP] [BIAffine PROP] (P : PROP) : Absorbing P where
  absorbing := (sep_mono_left affine).trans emp_sep.1

theorem true_sep [BI PROP] {P : PROP} [Absorbing P] : True ∗ P ⊣⊢ P := ⟨absorbing, true_sep_mpr⟩
instance [BI PROP] [BIAffine PROP] : LeftId (α := PROP) Equivalent iprop(True) sep := ⟨true_sep⟩

theorem true_sep_flip [BI PROP] {P : PROP} [Absorbing P] : P ⊣⊢ True ∗ P := true_sep.symm

theorem sep_true [BI PROP] {P : PROP} [Absorbing P] : P ∗ True ⊣⊢ P := sep_comm.trans true_sep
instance [BI PROP] [BIAffine PROP] : RightId (α := PROP) Equivalent iprop(True) sep := ⟨sep_true⟩

theorem sep_true_flip [BI PROP] {P : PROP} [Absorbing P] : P ⊣⊢ P ∗ True :=
  ⟨sep_emp.mpr.trans (sep_mono_right true_intro), sep_comm.mp.trans true_sep.mp⟩

instance bi_affine_positive [BI PROP] [BIAffine PROP] : BIPositive PROP where
  affinely_sep_l := (affine_affinely _).1.trans (sep_mono_left (affine_affinely _).2)

theorem imp_wand_1 [BI PROP] [BIAffine PROP] {P Q : PROP} : (P → Q) ⊢ P -∗ Q :=
  wand_intro <| sep_and.trans imp_elim_left

theorem pure_sep [BI PROP] {φ1 φ2 : Prop} : ⌜φ1⌝ ∗ (⌜φ2⌝ : PROP) ⊣⊢ ⌜φ1 ∧ φ2⌝ :=
  ⟨sep_and.trans pure_and.1, pure_elim' fun ⟨a, b⟩ => by
    rw [eq_true a, eq_true b]; exact true_sep_mpr⟩

theorem pure_wand_mpr [BI PROP] {φ1 φ2 : Prop} : ⌜φ1 → φ2⌝ ⊢ (⌜φ1⌝ -∗ (⌜φ2⌝ : PROP)) :=
  pure_elim' fun a => wand_intro <| absorbing.trans (pure_mono a)

theorem pure_wand [BI PROP] {φ1 φ2 : Prop} : (⌜φ1⌝ -∗ (⌜φ2⌝ : PROP)) ⊣⊢ ⌜φ1 → φ2⌝ := by
  refine ⟨(imp_intro_swap ?_).trans pure_imp.2, pure_wand_mpr⟩
  exact pure_elim_left fun h => true_sep_mpr.trans (eq_true h ▸ wand_elim_right)

/-! # Decidable pure propositions -/

theorem decide_true [BI PROP] (φ : Prop) [Decidable φ] (P : PROP) :
    (if φ then P else iprop(True)) ⊣⊢ (⌜φ⌝ → P) := by
  by_cases h : φ
  · rw [ite_eq_left h]
    exact ((imp_congr_left (pure_true h)).trans true_imp).symm
  · rw [ite_eq_right h]
    exact ((imp_congr_left (pure_false h)).trans false_imp).symm

theorem decide_emp [BI PROP] [BIAffine PROP] (φ : Prop) [Decidable φ] (P : PROP) :
    (if φ then P else iprop(emp)) ⊣⊢ (⌜φ⌝ → P) := by
  by_cases h : φ
  · rw [ite_eq_left h]
    exact ((imp_congr_left <| pure_true h).trans true_imp).symm
  · rw [ite_eq_right h]
    calc
      _ ⊣⊢ True        := true_emp.symm
      _ ⊣⊢ (False → P) := false_imp.symm
      _ ⊣⊢ (⌜φ⌝ → P)   := (imp_congr_left <| pure_false h).symm

/-! # Properties of the persistence modality -/

@[rw_mono_rule]
theorem persistently_congr [BI PROP] [Persistence PROP] {P P' : PROP} (h : P ⊣⊢ P') :
    <pers> P ⊣⊢ <pers> P' := ⟨persistently_mono h.1, persistently_mono h.2⟩

instance persistently_persistent [BI PROP] [Persistence PROP] (P : PROP) : Persistent iprop(<pers> P) where
  persistent := persistently_idem_2

theorem persistently_absorb_right [BI PROP] [Persistence PROP] {P Q : PROP} : P ∗ <pers> Q ⊢ <pers> Q :=
  sep_comm.1.trans persistently_absorb_l

theorem absorbingly_persistently [BI PROP] [Persistence PROP] {P : PROP} : <absorb> <pers> P ⊣⊢ <pers> P :=
  ⟨persistently_absorb_right, absorbingly_intro⟩

instance persistently_absorbing [BI PROP] [Persistence PROP] (P : PROP) : Absorbing iprop(<pers> P) where
  absorbing := absorbingly_persistently.1

theorem persistently_forall_mp [BI PROP] [Quantifiers PROP] [Persistence PROP] {Ψ : α → PROP} : <pers> (∀ a, Ψ a) ⊢ ∀ a, <pers> (Ψ a) :=
  forall_intro fun x => persistently_mono (forall_elim x)

theorem persistently_forall [BI PROP] [Quantifiers PROP] [Persistence PROP] [h : BIPersistentlyForall PROP] {Ψ : α → PROP} :
    <pers> (∀ a, Ψ a) ⊣⊢ ∀ a, <pers> (Ψ a) := by
  refine ⟨persistently_forall_mp, (forall_intro fun _ => imp_intro <| pure_elim_right ?_).trans (h.1 _)⟩
  rintro ⟨_, rfl⟩; apply forall_elim

theorem persistently_exists_mpr [BI PROP] [Quantifiers PROP] [Persistence PROP]
    {Ψ : α → PROP} : (∃ a, <pers> (Ψ a)) ⊢ <pers> (∃ a, Ψ a) :=
  exists_elim fun a => persistently_mono (exists_intro a)

theorem persistently_exists [BI PROP] [Quantifiers PROP] [Persistence PROP] [inst : BIPersistentlyExist PROP]
    {Ψ : α → PROP} : <pers> (∃ a, Ψ a) ⊣⊢ ∃ a, <pers> (Ψ a) := by
  refine ⟨(inst.persistently_sExists_1 _).trans ?_, persistently_exists_mpr⟩
  refine exists_elim fun _ => pure_elim_left fun ⟨_, eq⟩ => eq ▸ sExists_intro ⟨_, rfl⟩

theorem persistently_and [BI PROP] [Persistence PROP] {P Q : PROP} : <pers> (P ∧ Q) ⊣⊢ <pers> P ∧ <pers> Q :=
  ⟨and_intro (persistently_mono and_elim_l) (persistently_mono and_elim_r), persistently_and_2⟩

theorem persistently_ite {p : Bool} [BI PROP] [Persistence PROP] {P Q : PROP} :
    iprop(<pers> if p then P else Q) = iprop(if p then <pers> P else <pers> Q) := by
  cases p <;> simp

theorem persistently_or_mpr [BI PROP] [Persistence PROP] {P Q : PROP} : <pers> P ∨ <pers> Q ⊢ <pers> (P ∨ Q) :=
  or_elim (persistently_mono or_intro_l) (persistently_mono or_intro_r)

theorem persistently_or [BI PROP] [Quantifiers PROP] [Persistence PROP] [BIPersistentlyExist PROP] {P Q : PROP} :
    <pers> (P ∨ Q) ⊣⊢ <pers> P ∨ <pers> Q := calc
  _ ⊣⊢ <pers> ∃ b, if b = true then P else Q := persistently_congr or_exists_ite
  _ ⊣⊢ ∃ a, <pers> if a = true then P else Q := persistently_exists
  _ ⊣⊢ <pers> P ∨ <pers> Q :=
    (or_exists_ite.trans <| exists_congr fun _ => persistently_ite (PROP := PROP) ▸ .rfl).symm

theorem persistently_imp [BI PROP] [Persistence PROP] {P Q : PROP} : <pers> (P → Q) ⊢ (<pers> P → <pers> Q) :=
  imp_intro <| persistently_and.2.trans (persistently_mono imp_elim_left)

theorem persistently_emp_intro [BI PROP] [Persistence PROP] {P : PROP} : P ⊢ <pers> emp :=
  calc P
    _ ⊢ emp ∗ P        := emp_sep.mpr
    _ ⊢ <pers> emp ∗ P := sep_mono_left persistently_emp_2
    _ ⊢ <pers> emp     := persistently_absorb_l (Q := P)

theorem persistently_emp [BI PROP] [Persistence PROP] : <pers> (emp : PROP) ⊣⊢ True :=
  ⟨true_intro, persistently_emp_intro⟩

theorem persistently_true [BI PROP] [Persistence PROP] : <pers> (True : PROP) ⊣⊢ True :=
  ⟨true_intro, persistently_emp.2.trans <| persistently_mono true_intro⟩

theorem persistently_True_emp [BI PROP] [Persistence PROP] : <pers> (True : PROP) ⊣⊢ <pers> emp := by
  refine ⟨?_, persistently_mono true_intro⟩
  exact (persistently_emp_intro : <pers> (True : PROP) ⊢ <pers> emp)

theorem persistently_affinely [BI PROP] [Persistence PROP] {P : PROP} : <pers> <affine> P ⊣⊢ <pers> P :=
  ⟨persistently_mono affinely_elim,
   (and_intro persistently_emp_intro .rfl).trans persistently_and.2⟩

theorem persistently_and_affinely_sep [BI PROP] [Persistence PROP] {P Q : PROP} : <pers> P ∧ Q ⊢ <affine> P ∗ Q :=
  (and_mono_left persistently_affinely.2).trans persistently_and_l

theorem persistently_and_sep_assoc [BI PROP] [Persistence PROP] {P Q R : PROP} :
    <pers> P ∧ (Q ∗ R) ⊣⊢ (<pers> P ∧ Q) ∗ R := by
  constructor
  · calc
      _ ⊢ <pers> <pers> P ∧ Q ∗ R     := and_mono_left persistently_idem_2
      _ ⊢ <affine> <pers> P ∗ Q ∗ R   := persistently_and_affinely_sep
      _ ⊢ (<affine> <pers> P ∗ Q) ∗ R := sep_assoc.mpr
      _ ⊢ (<pers> P ∧ Q) ∗ R          := sep_mono_left <| and_intro ?_ ?_
    · exact (sep_mono_left and_elim_r).trans persistently_absorb_l
    · exact (sep_mono_left and_elim_l).trans emp_sep.1
  · exact and_intro ((sep_mono_left and_elim_l).trans persistently_absorb_l) (sep_mono_left and_elim_r)

theorem intuitionistically_elim [BI PROP] [Persistence PROP] {P : PROP} : □ P ⊢ P := calc
  _ ⊢ <pers> P ∧ emp   := and_comm.mpr
  _ ⊢ <affine> P ∗ emp := persistently_and_affinely_sep
  _ ⊢ <affine> P       := sep_emp.mp
  _ ⊢ P                := affinely_elim

theorem absorbingly_of_persistently [BI PROP] [Persistence PROP] {P : PROP} : <pers> P ⊢ <absorb> P := calc
  _ ⊢ <pers> P ∧ True         := and_true.mpr
  _ ⊢ <pers> P ∧ emp ∗ True   := and_mono_right emp_sep.mpr
  _ ⊢ (<pers> P ∧ emp) ∗ True := persistently_and_sep_assoc.mp
  _ ⊢ P ∗ True                := sep_mono_left <| and_comm.mp.trans intuitionistically_elim
  _ ⊢ True ∗ P                := sep_comm.mp

theorem persistently_elim [BI PROP] [Persistence PROP] {P : PROP} [Absorbing P] : <pers> P ⊢ P :=
  absorbingly_of_persistently.trans absorbing

theorem persistently_idem [BI PROP] [Persistence PROP] {P : PROP} : <pers> <pers> P ⊣⊢ <pers> P :=
  ⟨absorbingly_of_persistently.trans absorbingly_persistently.1, persistently_idem_2⟩

theorem persistently_intro_persistently [BI PROP] [Persistence PROP] {P Q : PROP} (h : <pers> P ⊢ Q) : <pers> P ⊢ <pers> Q :=
 persistently_idem.2.trans (persistently_mono h)

theorem persistently_pure {φ : Prop} [BI PROP] [Persistence PROP] : <pers> ⌜φ⌝ ⊣⊢ (⌜φ⌝ : PROP) :=
  ⟨absorbingly_of_persistently.trans absorbingly_pure.1,
   pure_elim' fun h => persistently_true.2.trans <| persistently_mono <| pure_intro h⟩

theorem persistently_and_imp_sep [BI PROP] [Persistence PROP] {P Q : PROP} : <pers> P ∧ Q ⊢ <pers> P ∗ Q := calc
  _ ⊢ <pers> P ∧ emp ∗ Q   := and_mono_right emp_sep.mpr
  _ ⊢ (<pers> P ∧ emp) ∗ Q := persistently_and_sep_assoc.mp
  _ ⊢ <pers> P ∗ Q         := sep_mono_left and_elim_l

theorem and_persistently_imp_sep [BI PROP] [Persistence PROP] {P Q : PROP} : P ∧ <pers> Q ⊢ P ∗ <pers> Q := calc
  _ ⊢ <pers> Q ∧ P := and_symm
  _ ⊢ <pers> Q ∗ P := persistently_and_imp_sep
  _ ⊢ P ∗ <pers> Q := sep_symm

theorem persistently_sep_persistently [BI PROP] [Persistence PROP] {P : PROP} : <pers> P ∗ <pers> P ⊣⊢ <pers> P :=
  ⟨sep_elim_right, and_self.2.trans persistently_and_imp_sep⟩

theorem persistently_and_sep [BI PROP] [Persistence PROP] {P Q : PROP} : <pers> (P ∧ Q) ⊢ <pers> (P ∗ Q) := by
  calc
    _ ⊢ <pers> P ∧ <pers> Q        := persistently_and.mp
    _ ⊢ <pers> <pers> P ∧ <pers> Q := and_mono_left persistently_idem.mpr
    _ ⊢ <pers> (<pers> P ∧ Q)      := persistently_and.mpr
    _ ⊢ <pers> (P ∗ Q)             := persistently_mono ?_
  calc
    _ ⊢ <pers> P ∧ emp ∗ Q   := and_mono_right emp_sep.mpr
    _ ⊢ (<pers> P ∧ emp) ∗ Q := persistently_and_sep_assoc.mp
    _ ⊢ P ∗ Q                := sep_mono_left <| and_comm.mp.trans intuitionistically_elim

theorem persistently_and_persistently_sep [BI PROP] [Persistence PROP] {P Q : PROP} :
    <pers> P ∧ <pers> Q ⊣⊢ <pers> P ∗ <pers> Q :=
  ⟨persistently_and_imp_sep, and_intro persistently_absorb_l persistently_absorb_right⟩

theorem persistently_sep_mpr [BI PROP] [Persistence PROP] {P Q : PROP} :
    <pers> P ∗ <pers> Q ⊢ <pers> (P ∗ Q) := calc
  _ ⊢ <pers> P ∧ <pers> Q := persistently_and_persistently_sep.mpr
  _ ⊢ <pers> (P ∧ Q)      := persistently_and.mpr
  _ ⊢ <pers> (P ∗ Q)      := persistently_and_sep

theorem persistently_sep [BI PROP] [Persistence PROP] [BIPositive PROP] {P Q : PROP} :
    <pers> (P ∗ Q) ⊣⊢ <pers> P ∗ <pers> Q := by
  refine ⟨persistently_affinely.2.trans ?_, persistently_sep_mpr⟩
  refine persistently_mono affinely_sep.1 |>.trans ?_ |>.trans persistently_and_persistently_sep.1
  exact and_intro
    (persistently_mono <| (sep_mono_right affinely_elim_emp).trans <| sep_emp.1.trans affinely_elim)
    (persistently_mono <| (sep_mono_left affinely_elim_emp).trans <| emp_sep.1.trans affinely_elim)

theorem self_sep_persistently [BI PROP] [Persistence PROP] {P : PROP} : P ∗ <pers> P ⊣⊢ <pers> P :=
  ⟨sep_elim_right, and_self.2.trans persistently_and_l⟩

theorem affinely_sep_persistently [BI PROP] [Persistence PROP] {P : PROP} : <affine> P ∗ <pers> P ⊣⊢ <pers> P :=
  (sep_congr_right persistently_affinely.symm).trans <|
  self_sep_persistently.trans persistently_affinely

theorem persistently_wand [BI PROP] [Persistence PROP] {P Q : PROP} : <pers> (P -∗ Q) ⊢ (<pers> P -∗ <pers> Q) :=
  wand_intro <| persistently_sep_mpr.trans <| persistently_mono wand_elim_left

theorem persistently_entails_left [BI PROP] [Persistence PROP] {P Q : PROP} (h : P ⊢ <pers> Q) : P ⊢ <pers> Q ∗ P :=
  (and_intro h .rfl).trans persistently_and_imp_sep

theorem persistently_entails_right [BI PROP] [Persistence PROP] {P Q : PROP} (h : P ⊢ <pers> Q) : P ⊢ P ∗ <pers> Q :=
  (persistently_entails_left h).trans sep_symm

theorem persistently_imp_wand_mpr [BI PROP] [Persistence PROP] {P Q : PROP} : <pers> (P -∗ Q) ⊢ <pers> (P → Q) :=
  persistently_intro_persistently <| imp_intro <| persistently_and_affinely_sep.trans <|
  (sep_mono_left affinely_elim).trans wand_elim_left

theorem imp_wand_persistently_mpr [BI PROP] [Persistence PROP] {P Q : PROP} : (<pers> P -∗ Q) ⊢ (<pers> P → Q) :=
  imp_intro <| and_persistently_imp_sep.trans wand_elim_left

theorem persistently_emp_affine [BI PROP] [Persistence PROP] [BIAffine PROP] : <pers> (emp : PROP) ⊣⊢ emp :=
  persistently_emp.trans true_emp

theorem persistently_and_iff_sep [BI PROP] [Persistence PROP] [BIAffine PROP] {P Q : PROP} :
    <pers> P ∧ Q ⊣⊢ <pers> P ∗ Q := ⟨persistently_and_imp_sep, sep_and⟩

theorem and_persistently_iff_sep [BI PROP] [Persistence PROP] [BIAffine PROP] {P Q : PROP} :
    P ∧ <pers> Q ⊣⊢ P ∗ <pers> Q := ⟨and_persistently_imp_sep, sep_and⟩

theorem persistently_imp_wand [BI PROP] [Persistence PROP] [BIAffine PROP] {P Q : PROP} :
    <pers> (P → Q) ⊣⊢ <pers> (P -∗ Q) := by
  refine ⟨persistently_intro_persistently (wand_intro ?_), persistently_imp_wand_mpr⟩
  calc
    _ ⊢ <pers> (P → Q) ∧ P := persistently_and_iff_sep.mpr
    _ ⊢ (P → Q) ∧ P        := and_mono_left persistently_elim
    _ ⊢ Q                  := imp_elim_left

theorem imp_wand_persistently [BI PROP] [Persistence PROP] [BIAffine PROP] {P Q : PROP} :
    (<pers> P → Q) ⊣⊢ (<pers> P -∗ Q) := ⟨imp_wand_1, imp_wand_persistently_mpr⟩

theorem wand_iff_exists_persistently [BI PROP] [Quantifiers PROP] [Persistence PROP] [BIAffine PROP] {P Q : PROP} :
    (P -∗ Q) ⊣⊢ ∃ R, R ∗ <pers> (P ∗ R → Q) := by
  constructor
  · refine (sep_true.2.trans ?_).trans (exists_intro iprop(P -∗ Q))
    exact sep_mono_right <| persistently_pure.2.trans <| persistently_intro_persistently <|
      imp_intro <| (and_mono persistently_pure.1 wand_elim_right).trans and_elim_r
  · refine exists_elim fun R => wand_intro_left ?_
    calc
      _ ⊢ (P ∗ R) ∗ <pers> (P ∗ R → Q) := sep_assoc.mpr
      _ ⊢ (P ∗ R) ∧ <pers> (P ∗ R → Q) := and_persistently_iff_sep.mpr
      _ ⊢ (P ∗ R) ∧ (P ∗ R → Q)        := and_mono_right persistently_elim
      _ ⊢ Q                            := imp_elim_right

theorem persistently_and_emp {P : PROP} [BI PROP] [Persistence PROP] : <pers> P ⊣⊢ <pers> (emp ∧ P) :=
  ⟨(and_intro persistently_emp_intro .rfl).trans persistently_and.2,
   (persistently_mono and_elim_r).trans .rfl⟩

theorem persistently_and_sep_elim_emp {P Q : PROP} [BI PROP] [Persistence PROP] : <pers> P ∧ Q ⊢ (emp ∧ P) ∗ Q :=
  (and_mono_left persistently_and_emp.1).trans persistently_and_l

theorem persistently_and_emp_elim {P : PROP} [BI PROP] [Persistence PROP] : emp ∧ <pers> P ⊢ P := calc
  _ ⊢ <pers> P ∧ emp  := and_comm.mp
  _ ⊢ (emp ∧ P) ∗ emp := persistently_and_sep_elim_emp
  _ ⊢ emp ∧ P         := sep_emp.mp
  _ ⊢ P               := and_elim_r

/-! # Persistence instances -/

instance pure_persistent (φ : Prop) [BI PROP] [Persistence PROP] : Persistent (PROP := PROP) iprop(⌜φ⌝) where
  persistent := persistently_pure.2

instance emp_persistent [BI PROP] [Persistence PROP] : Persistent (PROP := PROP) iprop(emp) where
  persistent := persistently_emp_intro

instance and_persistent [BI PROP] [Persistence PROP] (P Q : PROP) [Persistent P] [Persistent Q] :
    Persistent iprop(P ∧ Q) where
  persistent := (and_mono persistent persistent).trans persistently_and.2

instance or_persistent [BI PROP] [Persistence PROP] (P Q : PROP) [Persistent P] [Persistent Q] :
    Persistent iprop(P ∨ Q) where
  persistent := (or_mono persistent persistent).trans persistently_or_mpr

theorem sForall_persistent [BI PROP] [Quantifiers PROP] [Persistence PROP] [h : BIPersistentlyForall PROP] (Ψ : PROP → Prop)
    (H : ∀ p, Ψ p → Persistent p) : Persistent iprop(meet Ψ) where
  persistent := by
    refine (forall_intro fun _ => imp_intro ?_).trans (h.1 _)
    exact pure_elim_right fun h => (sForall_elim h).trans (H _ h).1

instance forall_persistent [BI PROP] [Quantifiers PROP] [Persistence PROP] [BIPersistentlyForall PROP] (Ψ : α → PROP)
    [h : ∀ x, Persistent (Ψ x)] : Persistent iprop(∀ x, Ψ x) :=
  sForall_persistent _ fun _ ⟨_, eq⟩ => eq ▸ h _

theorem sExists_persistent [BI PROP] [Quantifiers PROP] [Persistence PROP] (Ψ : PROP → Prop)
    (H : ∀ p, Ψ p → Persistent p) : Persistent iprop(join Ψ) where
  persistent := sExists_elim fun _ hp => (H _ hp).1.trans (persistently_mono <| sExists_intro hp)

instance exists_persistent [BI PROP] [Quantifiers PROP] [Persistence PROP] (Ψ : α → PROP) [h : ∀ x, Persistent (Ψ x)] :
    Persistent iprop(∃ x, Ψ x) := sExists_persistent _ fun _ ⟨_, eq⟩ => eq ▸ h _

instance sep_persistent [BI PROP] [Persistence PROP] (P Q : PROP) [Persistent P] [Persistent Q] :
    Persistent iprop(P ∗ Q) where
  persistent := (sep_mono persistent persistent).trans persistently_sep_mpr

instance affinely_persistent [BI PROP] [Persistence PROP] (P : PROP) [Persistent P] : Persistent iprop(<affine> P) :=
  inferInstanceAs (Persistent iprop(_ ∧ _))

instance absorbingly_persistent [BI PROP] [Persistence PROP] (P : PROP) [Persistent P] :
    Persistent iprop(<absorb> P) :=
  inferInstanceAs (Persistent iprop(_ ∗ _))

/-! # The intuitionistic modality -/

@[rw_mono_rule]
theorem intuitionistically_congr [BI PROP] [Persistence PROP] {P Q : PROP} (h : P ⊣⊢ Q) : □ P ⊣⊢ □ Q :=
  affinely_congr <| persistently_congr h

@[rw_mono_rule]
theorem intuitionistically_mono [BI PROP] [Persistence PROP] {P Q : PROP} (h : P ⊢ Q) : □ P ⊢ □ Q :=
  affinely_mono <| persistently_mono h

instance intuitionistically_affine [BI PROP] [Persistence PROP] (P : PROP) : Affine iprop(□ P) :=
  inferInstanceAs (Affine iprop(<affine> _))

instance intuitionistically_persistent [BI PROP] [Persistence PROP] (P : PROP) : Persistent iprop(□ P) :=
  inferInstanceAs (Persistent iprop(<affine> _))

instance intuitionisticallyIf_persistent [BI PROP] [Persistence PROP] (P : PROP) : Persistent iprop(□?true P) :=
  inferInstanceAs (Persistent iprop(□ _))

theorem intuitionistically_def [BI PROP] [Persistence PROP] {P : PROP} : iprop(□ P) = iprop(<affine> <pers> P) := rfl

theorem intuitionistically_elim_emp [BI PROP] [Persistence PROP] {P : PROP} : □ P ⊢ emp := affinely_elim_emp

theorem intuitionistically_emp [BI PROP] [Persistence PROP] : □ emp ⊣⊢ (emp : PROP) :=
  (affinely_congr persistently_emp).trans affinely_true

theorem intuitionistically_false [BI PROP] [Persistence PROP] : □ False ⊣⊢ (False : PROP) :=
  (affinely_congr persistently_pure).trans affinely_false

theorem intuitionistically_true [BI PROP] [Persistence PROP] : □ True ⊣⊢ (emp : PROP) :=
  (affinely_congr persistently_true).trans affinely_true

theorem intuitionistically_and [BI PROP] [Persistence PROP] {P Q : PROP} : □ (P ∧ Q) ⊣⊢ □ P ∧ □ Q :=
  (affinely_congr persistently_and).trans affinely_and

theorem intuitionistically_forall [BI PROP] [Quantifiers PROP] [Persistence PROP] {Φ : α → PROP} : □ (∀ x, Φ x) ⊢ ∀ x, □ Φ x :=
  (affinely_mono persistently_forall_mp).trans affinely_forall

theorem intuitionistically_or_mpr [BI PROP] [Persistence PROP] {P Q : PROP} : □ P ∨ □ Q ⊢ □ (P ∨ Q) :=
  affinely_or.2.trans (affinely_mono persistently_or_mpr)

theorem intuitionistically_or [BI PROP] [Quantifiers PROP] [Persistence PROP] [BIPersistentlyExist PROP]
    {P Q : PROP} : □ (P ∨ Q) ⊣⊢ □ P ∨ □ Q :=
  (affinely_congr persistently_or).trans affinely_or

theorem intuitionistically_exists_mpr [BI PROP] [Quantifiers PROP] [Persistence PROP] {Φ : α → PROP} : (∃ x, □ Φ x) ⊢ □ (∃ x, Φ x) :=
  affinely_exists.2.trans (affinely_mono persistently_exists_mpr)

theorem intuitionistically_exists [BI PROP] [Quantifiers PROP] [Persistence PROP] [BIPersistentlyExist PROP]
    {Φ : α → PROP} : □ (∃ x, Φ x) ⊣⊢ ∃ x, □ Φ x :=
  (affinely_congr persistently_exists).trans affinely_exists

theorem intuitionistically_sep_mpr [BI PROP] [Persistence PROP] {P Q : PROP} : □ P ∗ □ Q ⊢ □ (P ∗ Q) :=
  affinely_sep_mpr.trans (affinely_mono persistently_sep_mpr)

theorem intuitionistically_sep [BI PROP] [Persistence PROP] [BIPositive PROP] {P Q : PROP} : □ (P ∗ Q) ⊣⊢ □ P ∗ □ Q :=
  (affinely_congr persistently_sep).trans affinely_sep

theorem intuitionistically_idem [BI PROP] [Persistence PROP] {P : PROP} : □ □ P ⊣⊢ □ P :=
  (affinely_congr persistently_affinely).trans (affinely_congr persistently_idem)

theorem intuitionistically_intro_intuitionistically [BI PROP] [Persistence PROP] {P Q : PROP} (h : □ P ⊢ Q) : □ P ⊢ □ Q :=
  intuitionistically_idem.2.trans (intuitionistically_mono h)

theorem persistently_of_intuitionistically [BI PROP] [Persistence PROP] {P : PROP} : □ P ⊢ <pers> P :=
  affinely_elim

theorem intuitionistically_persistently [BI PROP] [Persistence PROP] {P : PROP} : □ <pers> P ⊣⊢ □ P :=
  affinely_congr persistently_idem

theorem intuitionistically_of_intuitionistic [BI PROP] [Persistence PROP] {P : PROP} [Affine P] [Persistent P] :
    □ P ⊣⊢ P :=
  ⟨intuitionistically_elim, (affine_affinely P).2.trans (affinely_mono persistent)⟩

theorem intuitionistic_intuitionistically_alias [BI PROP] [Persistence PROP] {P : PROP} [Persistent P] [Affine P] :
    □ P ⊣⊢ P :=
  ⟨intuitionistically_elim, (affine_affinely P).mpr.trans (affinely_mono Persistent.persistent)⟩

theorem intuitionistic_alias [BI PROP] [Persistence PROP] {P : PROP} [Persistent P] [Affine P] : P ⊢ □ P :=
  intuitionistic_intuitionistically_alias.mpr

theorem affinely_of_intuitionistically [BI PROP] [Persistence PROP] {P : PROP} : □ P ⊢ <affine> P :=
  and_intro and_elim_l intuitionistically_elim

theorem intuitionistically_affinely [BI PROP] [Persistence PROP] {P : PROP} : □ <affine> P ⊣⊢ □ P :=
  affinely_congr persistently_affinely

theorem persistently_and_intuitionistically_sep_left [BI PROP] [Persistence PROP] {P Q : PROP} :
    <pers> P ∧ Q ⊣⊢ □ P ∗ Q := by
  refine ⟨?_, and_intro ?_ ?_⟩
  · calc
      _ ⊢ <pers> P ∧ emp ∗ Q   := and_mono_right emp_sep.mpr
      _ ⊢ (<pers> P ∧ emp) ∗ Q := persistently_and_sep_assoc.mp
      _ ⊢ (emp ∧ <pers> P) ∗ Q := (sep_congr_left and_comm).mpr
  · exact (sep_mono_left affinely_elim).trans persistently_absorb_l
  · exact (sep_mono_left affinely_elim_emp).trans emp_sep.mp

theorem persistently_and_intuitionistically_sep_right [BI PROP] [Persistence PROP] {P Q : PROP} :
    P ∧ <pers> Q ⊣⊢ P ∗ □ Q := calc
  _ ⊣⊢ <pers> Q ∧ P := and_comm
  _ ⊣⊢ □ Q ∗ P      := persistently_and_intuitionistically_sep_left
  _ ⊣⊢ P ∗ □ Q      := sep_comm

theorem and_sep_intuitionistically [BI PROP] [Persistence PROP] {P Q : PROP} : □ P ∧ □ Q ⊣⊢ □ P ∗ □ Q := calc
  _ ⊣⊢ <affine> (<pers> P ∧ <pers> Q) := affinely_and.symm
  _ ⊣⊢ <pers> P ∧ <affine> <pers> Q   := affinely_and_right.symm
  _ ⊣⊢ □ P ∗ □ Q                      := persistently_and_intuitionistically_sep_left

theorem intuitionistically_and_sep [BI PROP] [Persistence PROP] {P Q : PROP} : □ (P ∧ Q) ⊣⊢ □ P ∗ □ Q :=
  intuitionistically_and.trans and_sep_intuitionistically

theorem intuitionistically_sep_idem [BI PROP] [Persistence PROP] {P : PROP} : □ P ∗ □ P ⊣⊢ □ P :=
  and_sep_intuitionistically.symm.trans and_self

theorem intuitionistically_wand [BI PROP] [Persistence PROP] {P Q : PROP} : (□ P -∗ Q) ⊣⊢ (<pers> P → Q) :=
  ⟨imp_intro <| persistently_and_intuitionistically_sep_right.1.trans wand_elim_left,
   wand_intro <|persistently_and_intuitionistically_sep_right.2.trans imp_elim_left⟩

theorem self_sep_intuitionistically [BI PROP] [Persistence PROP] {P : PROP} :
    □ P ⊣⊢ emp ∧ (P ∗ □ P) := by
  constructor
  · refine and_intro intuitionistically_elim_emp ?_
    exact intuitionistically_sep_idem.mpr.trans <| sep_mono_left intuitionistically_elim
  · refine and_mono_right ?_
    exact (sep_mono_right <| and_elim_r).trans self_sep_persistently.mp

theorem intuitionistically_intro [BI PROP] [Persistence PROP] {P Q : PROP}
    [Affine P] [Persistent P] (h : P ⊢ Q) : P ⊢ □ Q :=
  intuitionistic_alias.trans <| intuitionistically_mono h

theorem affinely_self_sep_intuitionistically [BI PROP] [Persistence PROP] {P : PROP} :
    <affine> (P ∗ □ P) ⊣⊢ □ P :=
  ⟨affinely_mono <| (sep_mono_right persistently_of_intuitionistically).trans self_sep_persistently.1,
   and_intro affinely_elim_emp <|
   intuitionistically_sep_idem.2.trans <| sep_mono_left intuitionistically_elim⟩

theorem intuitionistically_imp_wand [BI PROP] [Persistence PROP] {P Q : PROP} : □ (P -∗ Q) ⊢ □ (P → Q) :=
  affinely_mono persistently_imp_wand_mpr

theorem imp_iff_exists_persistently [BI PROP] [Quantifiers PROP] [Persistence PROP] {P Q : PROP} :
    (P → Q) ⊣⊢ ∃ R, R ∧ <pers> (P ∧ R -∗ Q) := by
  constructor
  · refine (and_true.2.trans ?_).trans (exists_intro iprop(P → Q))
    exact and_mono_right <| persistently_emp.2.trans <| persistently_mono <|
      wand_intro <| emp_sep.1.trans imp_elim_right
  · exact exists_elim fun R => imp_intro_swap <| and_assoc.2.trans <|
      persistently_and_intuitionistically_sep_right.1.trans <|
      (sep_mono_right intuitionistically_elim).trans wand_elim_right

theorem intuitionistically_iff_persistently [BI PROP] [Persistence PROP] [BIAffine PROP]
    {P : PROP} : □ P ⊣⊢ <pers> P := affine_affinely _

theorem intuitionistically_into_persistently [BI PROP] [Persistence PROP] {P : PROP} [BIAffine PROP] : □ P ⊣⊢ <pers> P :=
  ⟨affinely_elim, (affine_affinely _).mpr⟩

/-! # Conditional affinely modality -/

@[simp] theorem affinelyIf_false [BI PROP] (P : PROP) : iprop(<affine>?false P) = P := rfl
@[simp] theorem affinelyIf_true [BI PROP] (P : PROP) :
    iprop(<affine>?true P) = iprop(<affine> P) := rfl

@[rw_mono_rule]
theorem affinelyIf_mono {p : Bool} [BI PROP] {P Q : PROP}
    (h : P ⊢ Q) : <affine>?p P ⊢ <affine>?p Q :=
  match p with
  | true => affinely_mono h
  | false => h

@[rw_mono_rule]
theorem affinelyIf_congr {p : Bool} [BI PROP] {P Q : PROP} (h : P ⊣⊢ Q) :
    <affine>?p P ⊣⊢ <affine>?p Q :=
  ⟨affinelyIf_mono h.1, affinelyIf_mono h.2⟩

instance affinelyIf_affine (p : Bool) [BI PROP] (P : PROP) [Affine P] :
    Affine iprop(<affine>?p P) := by
  cases p <;> simp [affinelyIf] <;> infer_instance

instance affinelyIf_persistent (p : Bool) [BI PROP] [Persistence PROP] (P : PROP) [Persistent P] :
    Persistent iprop(<affine>?p P) := by
  cases p <;> simp [affinelyIf] <;> infer_instance

theorem affinelyIf_flag_mono {p q : Bool} [BI PROP] {P : PROP} (h : q → p) :
    <affine>?p P ⊢ <affine>?q P :=
  match p, q with
  | true, true | false, false => .rfl
  | true, false => affinely_elim
  | false, true => nomatch h rfl

theorem affinelyIf_elim {p : Bool} [BI PROP] {P : PROP} : <affine>?p P ⊢ P :=
  match p with
  | false => .rfl
  | true => affinely_elim

theorem affinely_affinelyIf {p : Bool} [BI PROP] {P : PROP} : <affine> P ⊢ <affine>?p P :=
  match p with
  | true => .rfl
  | false => affinely_elim

theorem affinelyIf_intro_affinelyIf {p : Bool} [BI PROP] {P Q : PROP} :
    (P ⊢ <affine>?p Q) → <affine>?p P ⊢ <affine>?p Q :=
  match p with
  | true => affinely_intro_affinely
  | false => id

theorem affinelyIf_emp {p : Bool} [BI PROP] : (<affine>?p emp : PROP) ⊣⊢ emp :=
  match p with
  | false => .rfl
  | true => affinely_emp

theorem affinelyIf_and {p : Bool} [BI PROP] {P Q : PROP} :
    <affine>?p (P ∧ Q) ⊣⊢ <affine>?p P ∧ <affine>?p Q :=
  match p with
  | false => .rfl
  | true => affinely_and

theorem affinelyIf_or {p : Bool} [BI PROP] {P Q : PROP} :
    <affine>?p (P ∨ Q) ⊣⊢ <affine>?p P ∨ <affine>?p Q :=
  match p with
  | false => .rfl
  | true => affinely_or

theorem affinelyIf_exists {p : Bool} [BI PROP] [Quantifiers PROP] {Ψ : α → PROP} :
    <affine>?p (∃ a, Ψ a) ⊣⊢ ∃ a, <affine>?p (Ψ a) :=
  match p with
  | false => .rfl
  | true => affinely_exists

theorem affinelyIf_forall {p : Bool} [BI PROP] [Quantifiers PROP] {Ψ : α → PROP} :
    <affine>?p (∀ a, Ψ a) ⊢ ∀ a, <affine>?p (Ψ a) :=
  match p with
  | false => .rfl
  | true => affinely_forall

theorem affinelyIf_sep_mpr {p : Bool} [BI PROP] {P Q : PROP} :
    <affine>?p P ∗ <affine>?p Q ⊢ <affine>?p (P ∗ Q) :=
  match p with
  | false => .rfl
  | true => affinely_sep_mpr

theorem affinelyIf_sep {p : Bool} [BI PROP] [BIPositive PROP] {P Q : PROP} :
    <affine>?p (P ∗ Q) ⊣⊢ <affine>?p P ∗ <affine>?p Q :=
  match p with
  | false => .rfl
  | true => affinely_sep

theorem affinelyIf_idem {p : Bool} [BI PROP] [BIPositive PROP] {P : PROP} :
    <affine>?p <affine>?p P ⊣⊢ <affine>?p P :=
  match p with
  | false => .rfl
  | true => affinely_idem

theorem affinely_if_idem [BI PROP] {p : Bool} {P : PROP} : <affine>?p <affine>?p P ⊣⊢ <affine>?p P :=
  match p with | true => affinely_idem | false => .rfl

theorem affinelyIf_and_left {p : Bool} [BI PROP] {P Q : PROP} :
    <affine>?p P ∧ Q ⊣⊢ <affine>?p (P ∧ Q) :=
  match p with
  | false => .rfl
  | true => affinely_and_left

theorem affinelyIf_and_right {p : Bool} [BI PROP] {P Q : PROP} :
    P ∧ <affine>?p Q ⊣⊢ <affine>?p (P ∧ Q) :=
  match p with
  | false => .rfl
  | true => affinely_and_right

theorem affinelyIf_and_left_right {p : Bool} [BI PROP] {P Q : PROP} :
    <affine>?p P ∧ Q ⊣⊢ P ∧ <affine>?p Q :=
  affinelyIf_and_left.trans affinelyIf_and_right.symm

/-! # Conditional absorbingly modality -/

@[simp] theorem absorbinglyIf_false [BI PROP] (P : PROP) : iprop(<absorb>?false P) = P := rfl
@[simp] theorem absorbinglyIf_true [BI PROP] (P : PROP) :
    iprop(<absorb>?true P) = iprop(<absorb> P) := rfl

@[rw_mono_rule]
theorem absorbinglyIf_mono {p : Bool} [BI PROP] {P Q : PROP} (h : P ⊢ Q) :
    <absorb>?p P ⊢ <absorb>?p Q :=
  match p with
  | false => h
  | true => absorbingly_mono h

@[rw_mono_rule]
theorem absorbinglyIf_congr {p : Bool} [BI PROP] {P Q : PROP} (h : P ⊣⊢ Q) :
    <absorb>?p P ⊣⊢ <absorb>?p Q :=
  ⟨absorbinglyIf_mono h.1, absorbinglyIf_mono h.2⟩

instance absorbinglyIf_persistent (p : Bool) [BI PROP] [Persistence PROP] (P : PROP) [Persistent P] :
    Persistent iprop(<absorb>?p P) := by
  cases p <;> simp [absorbinglyIf] <;> infer_instance

theorem absorbingly_of_absorbinglyIf {p : Bool} [BI PROP] {P : PROP} : <absorb>?p P ⊢ <absorb> P :=
  match p with
  | false => absorbingly_intro
  | true => .rfl

theorem absorbinglyIf_intro {p : Bool} [BI PROP] {P : PROP} : P ⊢ <absorb>?p P :=
  match p with
  | false => .rfl
  | true => absorbingly_intro

theorem absorbinglyIf_flag_mono {p q : Bool} [BI PROP] {P : PROP} (h : p → q) :
    <absorb>?p P ⊢ <absorb>?q P :=
  match p, q with
  | true, true | false, false => .rfl
  | false, true => absorbingly_intro
  | true, false => nomatch h rfl

theorem absorbinglyIf_idem {p : Bool} [BI PROP] {P : PROP} :
    <absorb>?p <absorb>?p P ⊣⊢ <absorb>?p P :=
  match p with
  | false => .rfl
  | true => absorbingly_idem

theorem absorbingly_if_absorbingly [BI PROP] {p : Bool} {P : PROP} : <absorb>?p <absorb> P ⊣⊢ <absorb> P :=
  match p with | true => absorbingly_idem | false => .rfl

theorem absorbingly_if_idem [BI PROP] {p : Bool} {P : PROP} : <absorb>?p <absorb>?p P ⊣⊢ <absorb>?p P :=
  match p with | true => absorbingly_idem | false => .rfl

theorem absorbinglyIf_pure {p : Bool} [BI PROP] {φ : Prop} : (<absorb>?p ⌜φ⌝ : PROP) ⊣⊢ ⌜φ⌝ :=
  match p with
  | false => .rfl
  | true => absorbingly_pure

theorem absorbinglyIf_or {p : Bool} [BI PROP] {P Q : PROP} :
    <absorb>?p (P ∨ Q) ⊣⊢ <absorb>?p P ∨ <absorb>?p Q :=
  match p with
  | false => .rfl
  | true => absorbingly_or

theorem absorbinglyIf_and {p : Bool} [BI PROP] {P Q : PROP} :
    <absorb>?p (P ∧ Q) ⊢ <absorb>?p P ∧ <absorb>?p Q :=
  match p with
  | false => .rfl
  | true => absorbingly_and

theorem absorbinglyIf_forall {p : Bool} [BI PROP] [Quantifiers PROP] {Φ : α → PROP} :
    <absorb>?p (∀ a, Φ a) ⊢ ∀ a, <absorb>?p (Φ a) :=
  match p with
  | false => .rfl
  | true => absorbingly_forall

theorem absorbinglyIf_exists {p : Bool} [BI PROP] [Quantifiers PROP] {Φ : α → PROP} :
    <absorb>?p (∃ a, Φ a) ⊣⊢ ∃ a, <absorb>?p (Φ a) :=
  match p with
  | false => .rfl
  | true => absorbingly_exists

theorem absorbinglyIf_sep {p : Bool} [BI PROP] {P Q : PROP} :
    <absorb>?p (P ∗ Q) ⊣⊢ <absorb>?p P ∗ <absorb>?p Q :=
  match p with
  | false => .rfl
  | true => absorbingly_sep

theorem absorbinglyIf_wand {p : Bool} [BI PROP] {P Q : PROP} :
    <absorb>?p (P -∗ Q) ⊢ (<absorb>?p P -∗ <absorb>?p Q) :=
  match p with
  | false => .rfl
  | true => absorbingly_wand

theorem absorbinglyIf_sep_left {p : Bool} [BI PROP] {P Q : PROP} :
    <absorb>?p P ∗ Q ⊣⊢ <absorb>?p (P ∗ Q) :=
  match p with
  | false => .rfl
  | true => absorbingly_sep_left

theorem absorbinglyIf_sep_right {p : Bool} [BI PROP] {P Q : PROP} :
    P ∗ <absorb>?p Q ⊣⊢ <absorb>?p (P ∗ Q) :=
  match p with
  | false => .rfl
  | true => absorbingly_sep_right

theorem absorbinglyIf_sep_left_right {p : Bool} [BI PROP] {P Q : PROP} :
    <absorb>?p P ∗ Q ⊣⊢ P ∗ <absorb>?p Q :=
  absorbinglyIf_sep_left.trans absorbinglyIf_sep_right.symm

theorem affinelyIf_absorbinglyIf {p : Bool} [BI PROP] [BIPositive PROP] {P : PROP} :
    <affine>?p <absorb>?p P ⊣⊢ <affine>?p P :=
  match p with
  | false => .rfl
  | true => affinely_absorbingly

theorem affinely_if_absorbingly_if_elim [BI PROP] {p : Bool} {P : PROP} [BIPositive PROP] :
    <affine>?p <absorb>?p P ⊣⊢ <affine>?p P :=
  match p with | true => affinely_absorbingly_elim | false => .rfl

/-! # Conditional keep -/

@[simp] theorem persistentlyIf_false [BI PROP] [Persistence PROP] (P : PROP) : iprop(<pers>?false P) = P := rfl
@[simp] theorem persistentlyIf_true [BI PROP] [Persistence PROP] (P : PROP) :
    iprop(<pers>?true P) = iprop(<pers> P) := rfl

@[rw_mono_rule]
theorem persistentlyIf_mono {p : Bool} [BI PROP] [Persistence PROP] {P Q : PROP} (h : P ⊢ Q) :
    <pers>?p P ⊢ <pers>?p Q :=
  match p with
  | false => h
  | true => persistently_mono h

@[rw_mono_rule]
theorem persistentlyIf_congr {p : Bool} [BI PROP] [Persistence PROP] {P Q : PROP} (h : P ⊣⊢ Q) :
    <pers>?p P ⊣⊢ <pers>?p Q :=
  ⟨persistentlyIf_mono h.1, persistentlyIf_mono h.2⟩

instance persistentlyIf_absorbing [BI PROP] [Persistence PROP] (P : PROP) (p : Bool) [Absorbing P] :
    Absorbing iprop(<pers>?p P) := by
  cases p <;> simp [persistentlyIf] <;> infer_instance

theorem persistentlyIf_pure {p : Bool} [BI PROP] [Persistence PROP] {φ : Prop} : (<pers>?p ⌜φ⌝ : PROP) ⊣⊢ ⌜φ⌝ :=
  match p with
  | false => .rfl
  | true => persistently_pure

theorem persistentlyIf_and {p : Bool} [BI PROP] [Persistence PROP] {P Q : PROP} :
    <pers>?p (P ∧ Q) ⊣⊢ <pers>?p P ∧ <pers>?p Q :=
  match p with
  | false => .rfl
  | true => persistently_and

theorem persistentlyIf_or_mpr {p : Bool} [BI PROP] [Persistence PROP] {P Q : PROP} :
    <pers>?p P ∨ <pers>?p Q ⊢ <pers>?p (P ∨ Q) :=
  match p with
  | false => .rfl
  | true => persistently_or_mpr

theorem persistentlyIf_or {p : Bool} [BI PROP] [Quantifiers PROP] [Persistence PROP] [BIPersistentlyExist PROP]
    {P Q : PROP} : <pers>?p (P ∨ Q) ⊣⊢ <pers>?p P ∨ <pers>?p Q :=
  match p with
  | false => .rfl
  | true => persistently_or

theorem persistentlyIf_forall {p : Bool} [BI PROP] [Quantifiers PROP] [Persistence PROP] {Φ : α → PROP} :
    <pers>?p (∀ a, Φ a) ⊢ ∀ a, <pers>?p (Φ a) :=
  match p with
  | false => .rfl
  | true => persistently_forall_mp

theorem persistentlyIf_exists_mpr {p : Bool} [BI PROP] [Quantifiers PROP] [Persistence PROP] {Φ : α → PROP} :
    (∃ a, <pers>?p (Φ a)) ⊢ <pers>?p (∃ a, Φ a) :=
  match p with
  | false => .rfl
  | true => persistently_exists_mpr

theorem persistentlyIf_exists {p : Bool} [BI PROP] [Quantifiers PROP] [Persistence PROP] [BIPersistentlyExist PROP]
    {Φ : α → PROP} : <pers>?p (∃ a, Φ a) ⊣⊢ ∃ a, <pers>?p (Φ a) :=
  match p with
  | false => .rfl
  | true => persistently_exists

theorem persistentlyIf_sep_mpr {p : Bool} [BI PROP] [Persistence PROP] {P Q : PROP} :
    <pers>?p P ∗ <pers>?p Q ⊢ <pers>?p (P ∗ Q) :=
  match p with
  | false => .rfl
  | true => persistently_sep_mpr

theorem persistentlyIf_sep {p : Bool} [BI PROP] [Persistence PROP] [BIPositive PROP] {P Q : PROP} :
    <pers>?p (P ∗ Q) ⊣⊢ <pers>?p P ∗ <pers>?p Q :=
  match p with
  | false => .rfl
  | true => persistently_sep

theorem persistentlyIf_idem {p : Bool} [BI PROP] [Persistence PROP] [BIPositive PROP] {P : PROP} :
    <pers>?p <pers>?p P ⊣⊢ <pers>?p P :=
  match p with
  | false => .rfl
  | true => persistently_idem

theorem persistently_if_idem [BI PROP] [Persistence PROP] {p : Bool} {P : PROP} : <pers>?p <pers>?p P ⊣⊢ <pers>?p P :=
  match p with | true => persistently_idem | false => .rfl

theorem persistentlyIf_persistently {p : Bool} [BI PROP] [Persistence PROP] {P : PROP} :
    <pers>?p <pers> P ⊣⊢ <pers> P :=
  match p with
  | false => .rfl
  | true => persistently_idem

theorem persistentlyIf_intutitionistically {p : Bool} [BI PROP] [Persistence PROP] {P : PROP} :
    <pers>?p □ P ⊢ <pers> P :=
  match p with
  | false => persistently_of_intuitionistically
  | true => persistently_mono intuitionistically_elim

/-! # Conditional box -/

@[simp] theorem intuitionisticallyIf_false' [BI PROP] [Persistence PROP] (P : PROP) : iprop(□?false P) = P := rfl
@[simp] theorem intuitionisticallyIf_true [BI PROP] [Persistence PROP] (P : PROP) : iprop(□?true P) = iprop(□ P) := rfl

@[rw_mono_rule]
theorem intuitionisticallyIf_mono {p : Bool} [BI PROP] [Persistence PROP] {P Q : PROP} (h : P ⊢ Q) : □?p P ⊢ □?p Q :=
  match p with
  | false => h
  | true => intuitionistically_mono h

@[rw_mono_rule]
theorem intuitionisticallyIf_congr {p : Bool} [BI PROP] [Persistence PROP] {P Q : PROP}
    (h : P ⊣⊢ Q) : □?p P ⊣⊢ □?p Q :=
  ⟨intuitionisticallyIf_mono h.1, intuitionisticallyIf_mono h.2⟩

instance (priority := default + 10) intuitionisticallyIf_true_affine [BI PROP] [Persistence PROP] (P : PROP) :
    Affine iprop(□?true P) := inferInstanceAs (Affine iprop(□ _))

instance intuitionisticallyIf_affine (p : Bool) [BI PROP] [Persistence PROP] (P : PROP) [Affine P] :
    Affine iprop(□?p P) := by
  cases p <;> simp [intuitionisticallyIf] <;> infer_instance

theorem intuitionisticallyIf_flag_mono {p q : Bool} [BI PROP] [Persistence PROP] {P : PROP} (h : q → p) :
    □?p P ⊢ □?q P :=
  match p, q with
  | true, true | false, false => .rfl
  | true, false => intuitionistically_elim
  | false, true => nomatch h rfl

theorem intuitionisticallyIf_elim {p : Bool} [BI PROP] [Persistence PROP] {P : PROP} : □?p P ⊢ P :=
  match p with
  | false => .rfl
  | true => intuitionistically_elim

theorem intuitionisticallyIf_of_intuitionistically (p : Bool) [BI PROP] [Persistence PROP] {P : PROP} : □ P ⊢ □?p P :=
  match p with
  | true => .rfl
  | false => intuitionistically_elim

theorem intuitionisticallyIf_intro_intuitionisticallyIf {p : Bool} [BI PROP] [Persistence PROP] {P Q : PROP} :
    (□?p P ⊢ Q) → □?p P ⊢ □?p Q :=
  match p with
  | true => intuitionistically_intro_intuitionistically
  | false => id

theorem intuitionisticallyIf_emp {p : Bool} [BI PROP] [Persistence PROP] : (□?p emp : PROP) ⊣⊢ emp :=
  match p with
  | false => .rfl
  | true => intuitionistically_emp

theorem intuitionisticallyIf_false {p : Bool} [BI PROP] [Persistence PROP] : (□?p False : PROP) ⊣⊢ False :=
  match p with
  | false => .rfl
  | true => intuitionistically_false

theorem intuitionisticallyIf_and {p : Bool} [BI PROP] [Persistence PROP] {P Q : PROP} : □?p (P ∧ Q) ⊣⊢ □?p P ∧ □?p Q :=
  match p with
  | false => .rfl
  | true => intuitionistically_and

theorem intuitionisticallyIf_or_mpr (p : Bool) [BI PROP] [Persistence PROP] {P Q : PROP} : □?p P ∨ □?p Q ⊢ □?p (P ∨ Q) :=
  match p with
  | false => .rfl
  | true => intuitionistically_or_mpr

theorem intuitionisticallyIf_or (p : Bool) [BI PROP] [Quantifiers PROP] [Persistence PROP] [BIPersistentlyExist PROP]
    {P Q : PROP} : □?p (P ∨ Q) ⊣⊢ □?p P ∨ □?p Q :=
  match p with
  | false => .rfl
  | true => intuitionistically_or

theorem intuitionisticallyIf_exists_mpr {p : Bool} [BI PROP] [Quantifiers PROP] [Persistence PROP] {Ψ : α → PROP} :
    (∃ a, □?p Ψ a) ⊢ □?p ∃ a, Ψ a :=
  match p with
  | false => .rfl
  | true => intuitionistically_exists_mpr

theorem intuitionisticallyIf_exists {p : Bool} [BI PROP] [Quantifiers PROP] [Persistence PROP] [BIPersistentlyExist PROP]
    {Ψ : α → PROP} : (□?p ∃ a, Ψ a) ⊣⊢ ∃ a, □?p Ψ a :=
  match p with
  | false => .rfl
  | true => intuitionistically_exists

theorem intuitionisticallyIf_sep_mpr {p : Bool} [BI PROP] [Persistence PROP] {P Q : PROP} :
    □?p P ∗ □?p Q ⊢ □?p (P ∗ Q) :=
  match p with
  | false => .rfl
  | true => intuitionistically_sep_mpr

theorem intuitionisticallyIf_sep {p : Bool} [BI PROP] [Persistence PROP] [BIPositive PROP] {P Q : PROP} :
    □?p (P ∗ Q) ⊣⊢ □?p P ∗ □?p Q :=
  match p with
  | false => .rfl
  | true => intuitionistically_sep

theorem intuitionisticallyIf_sep_conj {p1 p2 : Bool} [BI PROP] [Persistence PROP] {P Q : PROP} :
  (□?p1 P ∗ □?p2 Q) ⊢ □?(p1 && p2) (P ∗ Q) :=
  match p1, p2 with
  | false, false => by rfl
  | false, true  => sep_mono_right intuitionisticallyIf_elim
  | true,  false => sep_mono_left intuitionisticallyIf_elim
  | true,  true  => intuitionisticallyIf_sep_mpr

theorem intuitionisticallyIf_idem {p : Bool} [BI PROP] [Persistence PROP] {P : PROP} : □?p □?p P ⊣⊢ □?p P :=
  match p with
  | false => .rfl
  | true => intuitionistically_idem

theorem intuitionisticallyIf_unfold [BI PROP] [Persistence PROP] {p : Bool} {P : PROP} : □?p P ⊣⊢ if p then □ P else P :=
  match p with | true => .rfl | false => .rfl

theorem intuitionisticallyIf_def_iff {p : Bool} [BI PROP] [Persistence PROP] {P : PROP} :
    iprop(□?p P) = iprop(<affine>?p <pers>?p P) := by cases p <;> rfl

theorem intuitionisticallyIf_comm {p q : Bool} [BI PROP] [Persistence PROP] {P : PROP} :
    iprop(□?p □?q P) = iprop(□?q □?p P) := by cases p <;> cases q <;> rfl

theorem intuitionisticallyIf_comm_iff {p q : Bool} [BI PROP] [Persistence PROP] {P : PROP} :
    □?p □?q P ⊣⊢ □?q □?p P := .of_eq intuitionisticallyIf_comm

theorem intuitionisticallyIf_affinely {p : Bool} [BI PROP] [Persistence PROP] {P : PROP} :
    □?p <affine> P ⊣⊢ <affine> □?p P :=
  match p with
  | false => .rfl
  | true =>
    ⟨(intuitionistically_mono affinely_elim).trans (and_intro affinely_elim_emp .rfl),
     affinely_elim.trans intuitionistically_affinely.2⟩

theorem intuitionisticallyIf_intutitionistically {p : Bool} [BI PROP] [Persistence PROP] {P : PROP} : □?p □ P ⊣⊢ □ P :=
  match p with
  | false => .rfl
  | true => intuitionistically_idem

theorem affinelyIf_of_intuitionisticallyIf {p : Bool} [BI PROP] [Persistence PROP] {P : PROP} : □?p P ⊢ <affine>?p P :=
  match p with
  | false => .rfl
  | true => affinely_of_intuitionistically

theorem persistentlyIf_of_intuitionisticallyIf {p : Bool} [BI PROP] [Persistence PROP] {P : PROP} : □?p P ⊢ <pers>?p P :=
  match p with
  | false => .rfl
  | true => persistently_of_intuitionistically

/-! # Properties of persistent propositions -/

theorem persistent_congr [BI PROP] [Persistence PROP] {P Q : PROP} (h : P ⊣⊢ Q) :
    Persistent P ↔ Persistent Q := by
  refine ⟨fun ⟨inst⟩ => ⟨?_⟩, fun ⟨inst⟩ => ⟨?_⟩⟩
  · calc
      Q ⊢ P        := h.mpr
      _ ⊢ <pers> P := inst
      _ ⊢ <pers> Q := persistently_mono h.mp
  · calc
      P ⊢ Q        := h.mp
      _ ⊢ <pers> Q := inst
      _ ⊢ <pers> P := persistently_mono h.mpr

theorem persistently_intro [BI PROP] [Persistence PROP] {P : PROP} [Persistent P] : P ⊢ <pers> P := persistent

theorem persistently_iff [BI PROP] [Persistence PROP] {P : PROP} [Persistent P] [Absorbing P] :
    <pers> P ⊣⊢ P := ⟨persistently_elim, persistent⟩

theorem persistently_intro_of_persistent [BI PROP] [Persistence PROP] {P : PROP} [Persistent P] (h : P ⊢ Q) : P ⊢ <pers> Q :=
  persistent.trans (persistently_mono h)

theorem persistent_and_affinely_sep_left_mp [BI PROP] [Persistence PROP] {P Q : PROP} [Persistent P] :
    P ∧ Q ⊢ <affine> P ∗ Q := calc
  _ ⊢ <pers> P ∧ Q   := and_mono_left persistent
  _ ⊢ □ P ∗ Q        := persistently_and_intuitionistically_sep_left.mp
  _ ⊢ <affine> P ∗ Q := sep_mono_left affinely_of_intuitionistically

theorem persistent_and_affinely_sep_right_mp [BI PROP] [Persistence PROP] {P Q : PROP} [Persistent Q] :
    P ∧ Q ⊢ P ∗ <affine> Q := calc
  _ ⊢ Q ∧ P          := and_comm.mp
  _ ⊢ <affine> Q ∗ P := persistent_and_affinely_sep_left_mp
  _ ⊢ P ∗ <affine> Q := sep_comm.mp

theorem persistent_and_affinely_sep_left [BI PROP] [Persistence PROP] {P Q : PROP} [Persistent P] [Absorbing P] :
    P ∧ Q ⊣⊢ <affine> P ∗ Q :=
  ⟨persistent_and_affinely_sep_left_mp, (sep_mono_left <| affinely_mono persistent).trans <|
    persistently_and_intuitionistically_sep_left.2.trans <| and_mono_left persistently_elim⟩

theorem persistent_and_affinely_sep_right [BI PROP] [Persistence PROP] {P Q : PROP} [Persistent Q] [Absorbing Q] :
    P ∧ Q ⊣⊢ P ∗ <affine> Q := calc
  _ ⊣⊢ Q ∧ P          := and_comm
  _ ⊣⊢ <affine> Q ∗ P := persistent_and_affinely_sep_left
  _ ⊣⊢ P ∗ <affine> Q := sep_comm

theorem persistent_and_sep_mp [BI PROP] [Persistence PROP] {P Q : PROP} :
    [TCOr (Persistent P) (Persistent Q)] → P ∧ Q ⊢ P ∗ Q
  | TCOr.l => persistent_and_affinely_sep_left_mp.trans (sep_mono_left affinely_elim)
  | TCOr.r => persistent_and_affinely_sep_right_mp.trans (sep_mono_right affinely_elim)

theorem persistent_and_sep [BI PROP] [Persistence PROP] [BIAffine PROP] {P Q : PROP} :
    [TCOr (Persistent P) (Persistent Q)] → P ∧ Q ⊣⊢ P ∗ Q
  | TCOr.l => (and_congr_left persistently_iff.symm).trans <|
              persistently_and_iff_sep.trans (sep_congr_left persistently_iff)
  | TCOr.r => (and_congr_right persistently_iff.symm).trans <|
              and_persistently_iff_sep.trans (sep_congr_right persistently_iff)

theorem imp_wand_2 [BI PROP] [Persistence PROP] {P Q : PROP} [Persistent P] :
    (P -∗ Q) ⊢ P → Q := imp_intro <| persistent_and_sep_mp.trans wand_elim_left

theorem imp_wand [BI PROP] [Persistence PROP] [BIAffine PROP] {P Q : PROP} [Persistent P] :
    (P → Q) ⊣⊢ (P -∗ Q) := ⟨imp_wand_1, imp_wand_2⟩

theorem persistent_sep_dup_mp [BI PROP] [Persistence PROP] {P : PROP} [inst : Persistent P] : P ⊢ P ∗ P :=
  and_self.mpr.trans persistent_and_sep_mp

theorem persistent_sep_dup [BI PROP] [Persistence PROP] {P : PROP} [Persistent P]
    [TCOr (Affine P) (Absorbing P)] : P ⊣⊢ P ∗ P :=
  ⟨persistent_sep_dup_mp, sep_elim_left⟩

theorem persistent_and_sep_distrib [BI PROP] [Persistence PROP] {P Q R : PROP} [Persistent P] [Absorbing P] :
    P ∧ (Q ∗ R) ⊢ (P ∧ Q) ∗ (P ∧ R) := calc
  _ ⊢ <affine> P ∗ (Q ∗ R)                := persistent_and_affinely_sep_left.mp
  _ ⊢ (<affine> P ∗ <affine> P) ∗ (Q ∗ R) := sep_mono_left persistent_sep_dup.mp
  _ ⊢ (<affine> P ∗ Q) ∗ (<affine> P ∗ R) := sep_sep_sep_comm.mp
  _ ⊢ (P ∧ Q) ∗ (P ∧ R) :=
      sep_mono persistent_and_affinely_sep_left.mpr persistent_and_affinely_sep_left.mpr

theorem persistent_entails_right [BI PROP] [Persistence PROP] {P Q : PROP} [Persistent Q] (H : P ⊢ Q) : P ⊢ Q ∗ P :=
  (and_intro H .rfl).trans persistent_and_sep_mp

theorem persistent_entails_left [BI PROP] [Persistence PROP] {P Q : PROP} [Persistent Q] (H : P ⊢ Q) : P ⊢ P ∗ Q :=
  (and_intro .rfl H).trans persistent_and_sep_mp

theorem absorbingly_intuitionistically [BI PROP] [Persistence PROP] {P : PROP} : <absorb> □ P ⊣⊢ <pers> P := by
  constructor
  · exact (absorbingly_mono persistently_of_intuitionistically).trans absorbingly_persistently.1
  · calc
      _ ⊢ <pers> P ∧ <pers> P := and_self.mpr
      _ ⊢ <pers> P ∗ □ P      := persistently_and_intuitionistically_sep_right.mp
      _ ⊢ True ∗ □ P          := sep_mono_left true_intro

theorem absorbingly_affinely_intro_of_persistent [BI PROP] [Persistence PROP] {P : PROP} [Persistent P] :
    P ⊢ <absorb> <affine> P := calc
  _ ⊢ <pers> P            := persistent
  _ ⊢ <absorb> □ P        := absorbingly_intuitionistically.mpr
  _ ⊢ <absorb> <affine> P := absorbingly_mono affinely_of_intuitionistically

instance imp_absorbing [BI PROP] [Persistence PROP] (P Q : PROP) [Persistent P] [Absorbing P] [Absorbing Q] :
    Absorbing iprop(P → Q) where
  absorbing := by
    refine imp_intro_swap ?_
    calc
      _ ⊢ <affine> P ∗ <absorb> (P → Q)   := persistent_and_affinely_sep_left.mp
      _ ⊢ <absorb> (<affine> P ∗ (P → Q)) := absorbingly_sep_right.mp
      _ ⊢ <absorb> Q                      := absorbingly_mono <| persistent_and_affinely_sep_left.mpr.trans imp_elim_right
      _ ⊢ Q                               := absorbing

theorem bigOp_sep_nil [BI PROP] : iprop([∗] []) ⊣⊢ (emp : PROP) := .rfl

theorem bigOp_and_nil [BI PROP] : iprop([∧] []) ⊣⊢ (True : PROP) := .rfl

theorem bigOp_sep_cons [BI PROP] {P : PROP} {Ps : List PROP} :
    [∗] (P :: Ps) ⊣⊢ P ∗ [∗] Ps := bigOp_cons

theorem bigOp_and_cons [BI PROP] {P : PROP} {Ps : List PROP} :
    [∧] (P :: Ps) ⊣⊢ P ∧ [∧] Ps := bigOp_cons

theorem persistent_absorbingly_affinely [BI PROP] [Persistence PROP] {P : PROP}
    [Persistent P] [Absorbing P] : <absorb> <affine> P ⊣⊢ P :=
  ⟨(sep_mono_right affinely_elim).trans absorbing, absorbingly_affinely_intro_of_persistent⟩

theorem persistent_and_sep_assoc [BI PROP] [Persistence PROP] {P Q R : PROP}
    [Persistent P] [Absorbing P] : P ∧ (Q ∗ R) ⊣⊢ (P ∧ Q) ∗ R := calc (iprop(P ∧ Q ∗ R) : PROP)
  _ ⊣⊢ <pers> P ∧ Q ∗ R   := and_congr_left persistently_iff.symm
  _ ⊣⊢ (<pers> P ∧ Q) ∗ R := persistently_and_sep_assoc
  _ ⊣⊢ (P ∧ Q) ∗ R        := sep_congr_left <| and_congr_left persistently_iff

theorem persistent_impl_wand_affinely [BI PROP] [Persistence PROP] {P Q : PROP} [Persistent P] [Absorbing P] :
    (P → Q) ⊣⊢ (<affine> P -∗ Q) := by
  constructor
  · exact wand_intro_left <| persistent_and_affinely_sep_left.mpr.trans imp_elim_right
  · exact imp_intro_swap <| persistent_and_affinely_sep_left.mp.trans wand_elim_right

instance from_option_persistent [BI PROP] [Persistence PROP] {P : PROP} {Ψ : α → PROP} {mx : Option α}
    [inst : ∀ x, Persistent (Ψ x)] [Persistent P] : Persistent (mx.elim P Ψ) := by
  cases mx with
  | none => assumption
  | some x => apply inst

theorem iter_modal_intro [BI PROP] (M : PROP → PROP) (n : Nat) {P : PROP} (H : ∀ {Q}, Q ⊢ M Q) :
    P ⊢ n.repeat (fun x => M x) P := by
  induction n with
  | zero => simp [Nat.repeat]
  | succ _ IH => simpa only [Nat.repeat] using IH.trans H

theorem iter_modal_mono [BI PROP] (M : PROP → PROP) (n : Nat) {P Q : PROP}
    (H : ∀ {P Q}, (P -∗ Q) ⊢ M P -∗ M Q) :
    (P -∗ Q) ⊢ n.repeat (fun x => M x) P -∗ n.repeat (fun x => M x) Q := by
  induction n with
  | zero => simp [Nat.repeat]
  | succ _ IH => simpa only [Nat.repeat] using IH.trans H

theorem bi_emp_valid_mono [BI PROP] {P Q : PROP} (h : P ⊢ Q) : (⊢ P) → ⊢ Q := (·.trans h)

theorem bi_emp_valid_flip_mono [BI PROP] {P Q : PROP} (h : P ⊣⊢ Q) : (⊢ P) ↔ ⊢ Q :=
  ⟨(·.trans h.1), (·.trans h.2)⟩

end BI

end Jingle
