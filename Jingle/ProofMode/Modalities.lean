/-
Copyright (c) The Iris-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Markus de Medeiros, Michael Sammler
Modified for Jingle from Iris-Lean (04b7689c). See NOTICE.
-/
module

public import Jingle.ProofMode.Context

@[expose] public section

namespace Jingle.ProofMode
open scoped Jingle.Internal
open Jingle.BI

inductive ModalityAction (PROP1 : Type u) : Type u → Type (u + 1) where
| isEmpty {PROP2} : ModalityAction PROP1 PROP2
| forall : (PROP1 → Prop) → ModalityAction PROP1 PROP1
| transform {PROP2} : (PROP2 → PROP1 → Prop) → ModalityAction PROP1 PROP2
| clear {PROP2} : ModalityAction PROP1 PROP2
| id : ModalityAction PROP1 PROP1

namespace ModalityAction

variable [MoBI PROP1] [h2 : MoBI PROP2] (s : ModalityAction PROP1 PROP2)

@[simp]
def action_spec (p : Bool) : (PROP1 → PROP2) → Prop :=
  match s, h2 with
  | .isEmpty, _ => fun _ => True
  | .forall C, _ => fun M =>
      (∀ P, C P → iprop(□?p P) ⊢ M iprop(□?p P))
      -- For p = true, Iris-Rocq also has the following condition, but we don't need it:
      -- ∧ (∀ P Q, iprop(M P ∧ M Q) ⊢ M iprop(P ∧ Q))
  | .transform C, _ => fun M =>
      (∀ P Q, C P Q → iprop(□?p P) ⊢ M iprop(□?p Q))
      -- For p = true, Iris-Rocq also has the following condition, but we don't need it:
      -- ∧ (∀ P Q, iprop(M P ∧ M Q) ⊢ M iprop(P ∧ Q))
  | .clear, _ => fun M => if p then True else ∀ P, Absorbing (M P)
  | .id, _ => fun M => ∀ P, iprop(□?p P) ⊢ M (iprop(□?p P))

end ModalityAction

structure Modality PROP1 PROP2 [MoBI PROP1] [MoBI PROP2] where
  M : PROP1 → PROP2
  action : Bool → ModalityAction PROP1 PROP2
  spec : ∀ p, (action p).action_spec p M
  emp : iprop(emp) ⊢ M iprop(emp)
  mono : ∀ {P Q}, (P ⊢ Q) → M P ⊢ M Q
  sep : ∀ {P Q}, iprop(M P ∗ M Q) ⊢ M iprop(P ∗ Q)

def modality_id [MoBI PROP] : Modality PROP PROP where
  M := id
  action _ := .id
  spec := by simp
  emp := by simp
  mono := by simp
  sep := by simp

attribute [rw_mono_rule] Modality.mono

end ProofMode

end Jingle
