module

/-! # Shared operations

These declarations have no syntax or tactic dependencies. The operation
records separate the order used by fixed point constructions from the
connectives used to compose assertions. A model supplies each head once.
-/

@[expose] public section
namespace Jingle

class OrderOps (PROP : Type u) where
  entails : PROP → PROP → Prop

class Connectives (PROP : Type u) where
  emp : PROP
  pure : Prop → PROP
  and : PROP → PROP → PROP
  or : PROP → PROP → PROP
  imp : PROP → PROP → PROP
  sep : PROP → PROP → PROP
  wand : PROP → PROP → PROP

open OrderOps Connectives

structure Equivalent [OrderOps PROP] (P Q : PROP) : Prop where
  mp : entails P Q
  mpr : entails Q P

section Laws
local infix:26 " ⊢ " => OrderOps.entails
local infix:26 " ⊣⊢ " => Equivalent
local infixr:36 " ∗ " => Connectives.sep
local infixr:27 " -∗ " => Connectives.wand

/-- Entailment is a preorder. -/
class Entailment (PROP : Type u) extends OrderOps PROP where
  refl {P : PROP} : P ⊢ P
  trans {P Q R : PROP} : (P ⊢ Q) → (Q ⊢ R) → P ⊢ R

/-- Optional set-indexed bounds interpret quantifiers over any Lean sort.
Spatial and propositional proofs do not need this class. -/
class Quantifiers (PROP : Type u) [OrderOps PROP] where
  meet : (PROP → Prop) → PROP
  join : (PROP → Prop) → PROP
  meet_spec {P : PROP} {S : PROP → Prop} : (P ⊢ meet S) ↔ ∀ Q, S Q → P ⊢ Q
  join_spec {S : PROP → Prop} {Q : PROP} : (join S ⊢ Q) ↔ ∀ P, S P → P ⊢ Q

/-- Only clients that turn mutual entailment into Lean equality need this. -/
class Extensional (PROP : Type u) [OrderOps PROP] : Prop where
  antisymm {P Q : PROP} : (P ⊢ Q) → (Q ⊢ P) → P = Q

/-- Propositional BI with pure propositions. Both implications are residuals. The monoid laws hold
up to mutual entailment, including in non-antisymmetric models. -/
class BI (PROP : Type u) extends Entailment PROP, Connectives PROP where
  pure_spec {p : Prop} {Q : PROP} : (Connectives.pure p ⊢ Q) ↔ (p → ∀ P : PROP, P ⊢ Q)
  and_spec {P Q R : PROP} : (P ⊢ and Q R) ↔ (P ⊢ Q) ∧ (P ⊢ R)
  or_spec {P Q R : PROP} : (or P Q ⊢ R) ↔ (P ⊢ R) ∧ (Q ⊢ R)
  imp_adj {P Q R : PROP} : (and P Q ⊢ R) ↔ (P ⊢ imp Q R)
  unit_equiv {P : PROP} : emp ∗ P ⊣⊢ P
  comm_equiv {P Q : PROP} : P ∗ Q ⊣⊢ Q ∗ P
  assoc_equiv {P Q R : PROP} : (P ∗ Q) ∗ R ⊣⊢ P ∗ (Q ∗ R)
  wand_adj {P Q R : PROP} : (P ∗ Q ⊢ R) ↔ (P ⊢ Q -∗ R)

end Laws

/-- Quantify over any Lean sort by taking a bound of the range. -/
def all [OrderOps PROP] [Quantifiers PROP] {α : Sort _} (P : α → PROP) : PROP :=
  Quantifiers.meet fun p => ∃ a, P a = p

def someOf [OrderOps PROP] [Quantifiers PROP] {α : Sort _} (P : α → PROP) : PROP :=
  Quantifiers.join fun p => ∃ a, P a = p

def affinely [Connectives PROP] (P : PROP) : PROP := and emp P

/-- Global weakening. Individual assertions can separately be affine. -/
class BIAffine (PROP : Type u) [OrderOps PROP] [Connectives PROP] : Prop where
  drop {P : PROP} : entails P emp

/-- A model-specific operation for storing reusable information. -/
class Persistence (PROP : Type u) [OrderOps PROP] [Connectives PROP] where
  keep : PROP → PROP
  mono {P Q : PROP} : entails P Q → entails (keep P) (keep Q)
  idem {P : PROP} : entails (keep P) (keep (keep P))
  unit : entails emp (keep emp)
  conj {P Q : PROP} : entails (and (keep P) (keep Q)) (keep (and P Q))
  absorb {P Q : PROP} : entails (sep (keep P) Q) (keep P)
  split {P Q : PROP} : entails (and (keep P) Q) (sep P Q)

def box [OrderOps PROP] [Connectives PROP] [Persistence PROP] (P : PROP) : PROP :=
  affinely (Persistence.keep P)

/-- A frame-preserving basic update. -/
class BasicUpdate (PROP : Type u) [OrderOps PROP] [Connectives PROP] where
  upd : PROP → PROP
  intro {P : PROP} : entails P (upd P)
  mono {P Q : PROP} : entails P Q → entails (upd P) (upd Q)
  trans {P : PROP} : entails (upd (upd P)) (upd P)
  frame_right {P R : PROP} : entails (sep (upd P) R) (upd (sep P R))

end Jingle
