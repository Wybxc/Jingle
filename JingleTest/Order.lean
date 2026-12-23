import Jingle.BI.DerivedLaws

/-! Clients can reason about families before defining a separating monoid. -/
namespace JingleTest.Order
open Jingle BI

variable {A : Type u} [Entailment A] {ι : Sort v}

example [Extensional A] {P Q : A} (h : P ⊣⊢ Q) : P = Q := h.to_eq

variable [Quantifiers A] (F G : ι → A)

example (h : ∀ i, F i ⊢ G i) : (∀ i, F i) ⊢ ∀ i, G i := by
  fail_if_success have _ : Connectives A := inferInstance
  exact forall_mono h

example (h : ∀ i, F i ⊢ G i) : (∃ i, F i) ⊢ ∃ i, G i :=
  exists_elim fun i => exists_intro_trans i (h i)

example (i : ι) : (∀ j, F j) ⊢ ∃ j, F j :=
  (forall_elim i).trans (exists_intro i)

end JingleTest.Order
