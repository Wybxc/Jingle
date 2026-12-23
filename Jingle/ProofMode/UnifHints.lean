/-
Copyright (c) The Iris-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars König
Modified for Jingle from Iris-Lean (04b7689c). See NOTICE.
-/
module

public import Jingle.ProofMode.Context

@[expose] public section

namespace Jingle.ProofMode
open scoped Jingle.Internal
open Jingle.BI

/- Importing these unification hints makes some proofs more convenient for the user of the
proof interface. -/

unif_hint [MoBI PROP] (P Q : PROP) where |- iprop(P ↔ Q) ≟ iprop((P → Q) ∧ (Q → P))
unif_hint [MoBI PROP] (P Q : PROP) where |- iprop(P ∗-∗ Q) ≟ iprop((P -∗ Q) ∧ (Q -∗ P))
unif_hint [MoBI PROP] (P   : PROP) where |- iprop(<affine> P) ≟ iprop(emp ∧ P)
unif_hint [MoBI PROP] (P   : PROP) where |- iprop(<absorb> P) ≟ iprop(True ∗ P)
unif_hint [MoBI PROP] (P   : PROP) where |- iprop(□ P) ≟ iprop(<affine> <pers> P)
unif_hint [MoBI PROP] (P   : PROP) where |- iprop(<pers>?false P) ≟ iprop(P)
unif_hint [MoBI PROP] (P   : PROP) where |- iprop(<pers>?true P) ≟ iprop(<pers> P)
unif_hint [MoBI PROP] (P   : PROP) where |- iprop(<affine>?false P) ≟ iprop(P)
unif_hint [MoBI PROP] (P   : PROP) where |- iprop(<affine>?true P) ≟ iprop(<affine> P)
unif_hint [MoBI PROP] (P   : PROP) where |- iprop(<absorb>?false P) ≟ iprop(P)
unif_hint [MoBI PROP] (P   : PROP) where |- iprop(<absorb>?true P) ≟ iprop(<absorb> P)
unif_hint [MoBI PROP] (P   : PROP) where |- iprop(□?false P) ≟ iprop(P)
unif_hint [MoBI PROP] (P   : PROP) where |- iprop(□?true P) ≟ iprop(□ P)

end Jingle.ProofMode
