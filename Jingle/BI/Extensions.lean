/-
Copyright (c) The Iris-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars König
Modified for Jingle from Iris-Lean (04b7689c). See NOTICE.
-/
module

public import Jingle.BI.Classes
public import Jingle.BI.Persistence

@[expose] public section

namespace Jingle.BI

/-- Global weakening gives the per-assertion rule used by search. -/
instance (priority := default + 100) affine_of_global [BI PROP] [BIAffine PROP]
    (P : PROP) : Affine P := ⟨BIAffine.drop⟩

class BIPositive (PROP : Type _) [BI PROP] where
  affinely_sep_l {P Q : PROP} : <affine> (P ∗ Q) ⊢ <affine> P ∗ Q
export BIPositive (affinely_sep_l)

class BIPersistentlyForall (PROP : Type _) [BI PROP] [Quantifiers PROP] [Persistence PROP] where
  persistently_sForall_2 (Ψ : PROP → Prop) : (∀ p, ⌜Ψ p⌝ → <pers> p) ⊢ <pers> (meet Ψ)

class BIPersistentlyExist (PROP : Type _) [BI PROP] [Quantifiers PROP] [Persistence PROP] where
  persistently_sExists_1 (Ψ : PROP → Prop) : <pers> (join Ψ) ⊢ ∃ p, ⌜Ψ p⌝ ∧ <pers> p

section PersistentlyExistDiscrete

/-
A discrete BI whose keep modality is
`<pers> P := ⌜emp ⊢ P⌝` validates `BIPersistentlyExist` as soon as it satisfies the
"existential property" `(emp ⊢ ∃ x, Φ x) → ∃ x, emp ⊢ Φ x`.
-/
theorem BIPersistentlyExist.ofDiscrete {PROP : Type _} [BI PROP] [Quantifiers PROP] [Persistence PROP]
    (existential : ∀ {Ψ : PROP → Prop}, (emp ⊢ join Ψ) → ∃ p, Ψ p ∧ (emp ⊢ p))
    (persistently_eq : ∀ P : PROP, iprop(<pers> P) = iprop(⌜emp ⊢ P⌝)) :
    BIPersistentlyExist PROP where
  persistently_sExists_1 Ψ := by
    rw [persistently_eq]
    refine pure_elim' fun h => ?_
    obtain ⟨p, hΨp, hp⟩ := existential h
    refine BI.entails_trans ?_ (sExists_intro ⟨p, rfl⟩)
    refine and_intro (pure_intro hΨp) ?_
    rw [persistently_eq]
    exact pure_intro hp

end PersistentlyExistDiscrete

end Jingle.BI
