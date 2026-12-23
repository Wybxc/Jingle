/-
Copyright (c) The Iris-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Sammler
Modified for Jingle from Iris-Lean (04b7689c). See NOTICE.
-/
module

public import Jingle.BI.DerivedLaws

/-! An optional guarded modality. Separate the ability to state a delayed
assertion from induction and from the interaction with persistence. -/

@[expose] public section
namespace Jingle
open BI

class Later (PROP : Type u) [BI PROP] where
  later : PROP → PROP
  mono {P Q : PROP} : (P ⊢ Q) → later P ⊢ later Q
  intro {P : PROP} : P ⊢ later P
  imp {P Q : PROP} : later iprop(P → Q) ⊢ later P → later Q

syntax:max "▷ " term:40 : term
macro_rules
  | `(iprop(▷%$tk $P)) => ``($(wrapIprop tk ``Later.later) iprop($P))

delab_rule Later.later
  | `($_ $P) => do ``(iprop(▷ $(← unpackIprop P)))

namespace BI

class BILoeb (PROP : Type u) [BI PROP] [Later PROP] : Prop where
  loeb_weak {P : PROP} : (▷ P ⊢ P) → True ⊢ P

class LaterPersistence (PROP : Type u) [BI PROP] [Persistence PROP] [Later PROP] : Prop where
  commute {P : PROP} : ▷ <pers> P ⊢ <pers> ▷ P

variable [BI PROP] [Later PROP]

theorem loeb [BILoeb PROP] {P : PROP} : (▷ P → P) ⊢ P := by
  refine entails_impl_true.mpr <| BILoeb.loeb_weak <| imp_intro ?_
  calc
    _ ⊢ ▷ ((▷ P → P) → P) ∧ (▷ P → P) ∧ (▷ P → P)         := and_mono_right and_self.mpr
    _ ⊢ ▷ ((▷ P → P) → P) ∧ ▷ (▷ P → P) ∧ (▷ P → P)      := and_mono_right (and_mono_left Later.intro)
    _ ⊢ (▷ (▷ P → P) → ▷ P) ∧ ▷ (▷ P → P) ∧ (▷ P → P)   := and_mono_left Later.imp
    _ ⊢ ((▷ (▷ P → P) → ▷ P) ∧ ▷ (▷ P → P)) ∧ (▷ P → P) := and_assoc.mpr
    _ ⊢ ▷ P ∧ (▷ P → P)                                     := and_mono_left imp_elim_left
    _ ⊢ P                                                     := imp_elim_right

theorem loeb_wand_intuitionistically [Persistence PROP] [LaterPersistence PROP] [BILoeb PROP] {P : PROP} :
    □ (□ ▷ P -∗ P) ⊢ P := by
  calc
    _ ⊢ ▷ □ P → □ P := imp_intro_swap ?_
    _ ⊢ □ P          := loeb
    _ ⊢ P            := intuitionistically_elim
  calc
    _ ⊢ ▷ <pers> P ∧ □ (□ ▷ P -∗ P) := and_mono_left <| Later.mono persistently_of_intuitionistically
    _ ⊢ <pers> ▷ P ∧ □ (□ ▷ P -∗ P) := and_mono_left LaterPersistence.commute
    _ ⊢ □ ▷ P ∗ □ (□ ▷ P -∗ P)      := persistently_and_intuitionistically_sep_left.mp
    _ ⊢ □ □ ▷ P ∗ □ (□ ▷ P -∗ P)    := sep_mono_left intuitionistically_idem.mpr
    _ ⊢ □ (□ ▷ P ∗ (□ ▷ P -∗ P))    := intuitionistically_sep_mpr
    _ ⊢ □ P                           := intuitionistically_mono wand_elim_right

end BI
end Jingle
