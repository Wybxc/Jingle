/-
Copyright (c) The Iris-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
Modified for Jingle from Iris-Lean (04b7689c). See NOTICE.
-/
module

public import Jingle.BI.Laws

/-! Reusable facts and optional model-specific persistence. -/

@[expose] public section
namespace Jingle
open BI

/-- A closed proof can always be used again. This definition does not install
a persistence instance for the user's logic. -/
@[instance_reducible] def Persistence.validity (PROP : Type u) [BI PROP] : Persistence PROP where
  keep P := iprop(⌜emp ⊢ P⌝)
  mono h := pure_elim' fun hp => pure_intro (entails_trans hp h)
  idem := pure_elim' fun hp => pure_intro (pure_intro hp)
  unit := pure_intro entails_refl
  conj := imp_elim (pure_elim' fun hp => imp_intro
    (entails_trans and_elim_r (pure_elim' fun hq => pure_intro (and_intro hp hq))))
  absorb := wand_elim (pure_elim' fun hp => wand_intro (pure_intro hp))
  split := imp_elim (pure_elim' fun hp => imp_intro
    (entails_trans and_elim_r (entails_trans emp_sep.mpr (sep_mono hp entails_refl))))

namespace BI
variable [BI PROP] [Persistence PROP] {P Q : PROP}

@[rw_mono_rule] theorem persistently_mono (h : P ⊢ Q) :
    <pers> P ⊢ <pers> Q := Persistence.mono h
theorem persistently_idem_2 : <pers> P ⊢ <pers> <pers> P := Persistence.idem
theorem persistently_emp_2 : (emp : PROP) ⊢ <pers> emp := Persistence.unit
theorem persistently_and_2 : (<pers> P) ∧ (<pers> Q) ⊢ <pers> (P ∧ Q) :=
  Persistence.conj
theorem persistently_absorb_l : <pers> P ∗ Q ⊢ <pers> P := Persistence.absorb
theorem persistently_and_l : <pers> P ∧ Q ⊢ P ∗ Q := Persistence.split
end BI
end Jingle
