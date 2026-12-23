module

public import Jingle.BI
public import Jingle.ProofMode.SynthInstanceAttr

/-! The proof engine carries one dictionary across quotations and subgoals.
Spatial clients supply only a BI. A model may attach its own reusable
fragment by supplying Persistence. -/

@[expose] public section
namespace Jingle

/-- Internal interpretation of the two proof contexts. The derived
interpretation reuses only closed facts. Neither constructor changes the
user's instances for connectives or modalities. -/
class MoBI (PROP : Type u) where
  bi : BI PROP
  reusable : @Persistence PROP bi.toQuantifiedOrder.toOrderOps bi.toConnectives

instance MoBI.ofPersistence [b : BI PROP] [p : Persistence PROP] : MoBI PROP :=
  ⟨b, p⟩

instance (priority := low) MoBI.ofValidity [b : BI PROP] : MoBI PROP :=
  ⟨b, Persistence.validity PROP⟩

/- Restrict the reverse projections to the implementation. In particular
typeclass search outside it cannot invent a user-level box. -/
namespace Internal
attribute [instance_reducible] MoBI.bi MoBI.reusable
attribute [scoped instance] MoBI.bi MoBI.reusable
end Internal

end Jingle
