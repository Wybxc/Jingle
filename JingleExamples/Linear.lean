import Jingle

/-! An example model under construction. A resource counts consumable units.
Assertions carry an annotation that the semantics ignores. No theorem of
Jingle or of an application importing Jingle depends on this file. -/
namespace JingleExamples.Linear
open Jingle BI

structure Claim where
  holds : Nat → Prop
  highlight : Bool := false

def owns (n : Nat) : Claim := ⟨fun k => k = n, false⟩

def separating (P Q : Claim) : Claim :=
  ⟨fun n => ∃ i j, n = i + j ∧ P.holds i ∧ Q.holds j, false⟩

def residual (P Q : Claim) : Claim :=
  ⟨fun n => ∀ k, P.holds k → Q.holds (n + k), false⟩

/- The operational definitions and theorem statements are fixed.
Only the marked model laws are deferred in this example. -/
instance linearOrderOps : OrderOps Claim where
  entails P Q := ∀ n, P.holds n → Q.holds n

instance counted : BI Claim where
  entails := linearOrderOps.entails
  emp := owns 0
  pure p := ⟨fun _ => p, false⟩
  and P Q := ⟨fun n => P.holds n ∧ Q.holds n, false⟩
  or P Q := ⟨fun n => P.holds n ∨ Q.holds n, false⟩
  imp P Q := ⟨fun n => P.holds n → Q.holds n, false⟩
  sep := separating
  wand := residual
  refl := fun _ h => h
  trans h k := fun n hp => k n (h n hp)
  pure_spec := by
    intro p Q
    constructor
    · intro h pn P n _
      exact h n pn
    · intro h n pn
      exact h pn (owns n) n rfl
  and_spec := by
    intro P Q R
    constructor
    · intro h
      exact ⟨fun n hp => (h n hp).1, fun n hp => (h n hp).2⟩
    · rintro ⟨hQ, hR⟩ n hp
      exact ⟨hQ n hp, hR n hp⟩
  or_spec := by
    intro P Q R
    constructor
    · intro h
      exact ⟨fun n hp => h n (Or.inl hp), fun n hp => h n (Or.inr hp)⟩
    · rintro ⟨hP, hQ⟩ n hp
      rcases hp with hp | hp
      · exact hP n hp
      · exact hQ n hp
  imp_adj := by
    intro P Q R
    constructor
    · intro h n hp hq
      exact h n ⟨hp, hq⟩
    · intro h n ⟨hp, hq⟩
      exact h n hp hq
  unit_equiv := by
    intro P
    refine ⟨?_, ?_⟩
    · intro n h
      rcases h with ⟨i, j, hn, hi, hj⟩
      subst hn
      rcases i with _ | i
      · rw [Nat.zero_add]
        exact hj
      · cases hi
    · intro n hn
      exact ⟨0, n, (Nat.zero_add n).symm, rfl, hn⟩
  comm_equiv := by
    intro P Q
    refine ⟨?_, ?_⟩
    · intro n h
      rcases h with ⟨i, j, hn, hi, hj⟩
      exact ⟨j, i, by omega, hj, hi⟩
    · intro n h
      rcases h with ⟨i, j, hn, hi, hj⟩
      exact ⟨j, i, by omega, hj, hi⟩
  assoc_equiv := by
    intro P Q R
    refine ⟨?_, ?_⟩
    · intro n h
      rcases h with ⟨i, j, hn, hi, hj⟩
      rcases hi with ⟨a, b, hi, ha, hb⟩
      subst hi
      refine ⟨a, b + j, ?_, ha, ⟨b, j, rfl, hb, hj⟩⟩
      exact hn.trans (Nat.add_assoc a b j)
    · intro n h
      rcases h with ⟨i, j, hn, hi, hj⟩
      rcases hj with ⟨b, c, hj, hb, hc⟩
      subst hj
      refine ⟨i + b, c, ?_, ⟨i, b, rfl, hi, hb⟩, hc⟩
      rw [hn, Nat.add_assoc]
  wand_adj := by
    intro P Q R
    constructor
    · intro h n hn j hj
      exact h (n + j) ⟨n, j, rfl, hn, hj⟩
    · intro h n hh
      rcases hh with ⟨i, j, hn, hi, hj⟩
      subst hn
      exact h i hi j hj

/- These computations do not use the instance or any postponed law. -/
theorem cannotDiscard : ¬ (owns 0).holds 1 := Nat.one_ne_zero

theorem cannotCopy : ¬ (separating (owns 1) (owns 1)).holds 1 := by
  rintro ⟨i, j, eq, (hi : i = 1), (hj : j = 1)⟩
  omega

theorem distinct (n : Nat) :
    owns n ≠ { owns n with highlight := true } := by
  intro h
  have : false = true := congrArg Claim.highlight h
  contradiction

/- These are client tests of the provisional model. -/
theorem sameMeaning (n : Nat) :
    owns n ⊣⊢ { owns n with highlight := true } :=
  ⟨fun _ h => h, fun _ h => h⟩

theorem client (P : Claim) : (owns 1 -∗ P) ∗ owns 1 ⊢ P := by
  fail_if_success have _ : Quantifiers Claim := inferInstance
  iintro ⟨Hrun, Hcoin⟩
  fail_if_success iclear Hcoin
  iapply Hrun
  iexact Hcoin

namespace Quantified

/-- Opt into quantification only for proofs using unbounded families. -/
scoped instance bounds : Quantifiers Claim where
  meet S := ⟨fun n => ∀ P, S P → P.holds n, false⟩
  join S := ⟨fun n => ∃ P, S P ∧ P.holds n, false⟩
  meet_spec := by
    intro P S
    change (∀ n : Nat, P.holds n → ∀ Q : Claim, S Q → Q.holds n) ↔
      (∀ Q : Claim, S Q → ∀ n : Nat, P.holds n → Q.holds n)
    constructor
    · intro h Q hQ n hn
      exact h n hn Q hQ
    · intro h n hn Q hQ
      exact h Q hQ n hn
  join_spec := by
    intro S Q
    change (∀ n : Nat, (∃ P : Claim, S P ∧ P.holds n) → Q.holds n) ↔
      (∀ P : Claim, S P → ∀ n : Nat, P.holds n → Q.holds n)
    constructor
    · intro h P hP n hn
      exact h n ⟨P, hP, hn⟩
    · intro h n hn
      rcases hn with ⟨P, hP, hn⟩
      exact h P hP n hn

theorem indexed (P : Nat → Claim) :
    (∃ n, P n) ∗ owns 1 ⊢ ∃ n, owns 1 ∗ P n := by
  iintro ⟨⟨%n, HP⟩, Hcoin⟩
  iexists n
  iframe

end Quantified
end JingleExamples.Linear
