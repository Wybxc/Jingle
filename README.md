# Jingle

[Design](docs/Design.md) · [Extension guide](docs/Extensions.md) · [Examples](JingleExamples) · [Proof status](docs/Design.md#proof-status)

An extensible BI proof mode for Lean, based on the [MoSeL](https://iris-project.org/pdfs/2018-icfp-mosel-final.pdf) implementation in [Iris-Lean](https://github.com/leanprover-community/iris-lean).
Jingle adapts much of that implementation to a more general BI interface, with optional logical capabilities and support for extensions defined by client logics.

```lean
import Jingle
open Jingle BI

example [BI A] (P Q : A) : P ∗ Q ⊢ Q ∗ P := by
  iintro ⟨HP, HQ⟩
  iframe

example [BI A] [Persistence A] (P Q : A) : (□ P) ∗ Q ⊢ P ∗ Q ∗ P := by
  iintro ⟨#HP, HQ⟩
  iframe ∗ #
```

Jingle handles named resources, context splitting, rule search and proof construction.
A client supplies the interpretation of its assertions. The first example works with linear
resources. The second one explicitly asks for a model's persistence operation.
Neither uses a program logic.

* [BI](Jingle/BI/Base.lean) gives the operations and laws. Entailment is a preorder. Quantifiers and antisymmetry are optional.
* [ProofMode](Jingle/ProofMode.lean) provides tactics and extensible rule classes.
* [Spatial tests](JingleTest/Spatial.lean) and [update tests](JingleTest/Modal.lean) exercise independent capabilities.
* [Guarded induction](JingleTest/Guarded.lean) is an optional import.
* [Noel](https://github.com/Wybxc/Noel) implements a later-free program logic and verification tactics on top of Jingle.

## Extend a logic

[Finite choices](JingleExamples/Finite.lean) use binder tactics with only a propositional BI.
[Rules](JingleExamples/Rules.lean) registers a bundled predicate with `IntoSep` and `FromSep`
and a borrowing modality with `FromModal` and `ElimModal`. The ordinary tactics use them immediately.
[Search](JingleExamples/Search.lean) implements `isupply [HP HQ]` using the named context,
a theorem and [backtracking](Jingle/ProofMode/Search.lean). Failed candidates leave no pending goals.

[Linear](JingleExamples/Linear.lean) models consumable units, including linear and quantified
assertions. Its `counted` and `Quantified.bounds` instances prove all ten BI and bound laws
without `sorry`. Its client demonstrates the interface without importing any model.

## Build

Install [elan](https://github.com/leanprover/elan) and Git. Lean is pinned by [lean-toolchain](lean-toolchain).
Run `lake build` for the library and `lake test` for the examples and regression tests.
[CI](.github/workflows/lean.yml) also checks [proof dependencies](docs/Design.md#proof-status).
The only package dependencies are Qq and Batteries.

This is an early design. The API can change. Pin a commit when using the package.

## Origins

Jingle is an independently maintained derivative of [Iris-Lean](https://github.com/leanprover-community/iris-lean),
whose BI infrastructure and MoSeL proof mode form the basis of much of Jingle's code.
We gratefully acknowledge the Iris-Lean contributors and the authors of MoSeL.
See [Upstream](docs/Upstream.md) for the source revision and details of what has been reused and changed,
[NOTICE](NOTICE) for attribution, and the [Apache 2.0 license](LICENSE).
