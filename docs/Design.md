# Jingle design

[Start a proof](../README.md) · [Extend the proof mode](Extensions.md) · [Source lineage](Upstream.md)

The first test for a general proof mode is whether a linear logic can use its spatial commands with no interpretation of time, update or persistence. The second test is whether a logic such as [Noel](https://github.com/Wybxc/Noel) can add all of its program rules in another package. Jingle tests these two cases with the same context operations and tactic implementations.

## One interpretation per connective

Take a type `A` and a preorder `⊢` on it. Write `P ⊣⊢ Q` for a pair of entailments. A model supplies a separating monoid up to this equivalence, the additive lattice operations, an embedding of Lean propositions, and the two residuals. The laws of the residuals are

$$
(P * Q \vdash R) \iff (P \vdash Q \mathbin{-\!*} R)
\qquad
(P \land Q \vdash R) \iff (P \vdash Q \to R).
$$

For instance, monotonicity of separation follows from these laws and commutativity. See [the signature](../Jingle/BI/Base.lean) and [the derivation](../Jingle/BI/Laws.lean).

The low-level records `OrderOps` and `Connectives` define the names used in terms. `Entailment` adds reflexivity and transitivity. `BI` combines those records with the laws. Tactics, notation, theorems and a model's own rules all use `OrderOps.entails` and `Connectives.sep`. A new model can extend `Jingle.BI` with stronger assumptions. It should define its operations exactly once.

A model may attach data to a proposition that entailment ignores. For example the [linear model](../JingleExamples/Linear.lean) carries a highlighting flag. Changing the flag preserves meaning but changes the Lean value. Ordinary proof rules work with `⊣⊢`. Turning this equivalence into Lean equality requires `Extensional A`. Noel uses that stronger property in fixed point equations.

The order laws also support clients that have yet to define any connectives. With `[Entailment A] [Quantifiers A]`, the same `forall_intro`, `forall_elim`, `exists_intro`, `exists_elim` and monotonicity rules apply to families indexed by any Lean sort. [These tests](../JingleTest/Order.lean) use them without a BI instance. A client that needs equality can add `[Extensional A]` and use `h.to_eq` on mutual entailments.

## Capabilities

Each row describes an additional requirement. Begin a generic proof with `[BI A]`. Add assumptions at the point where a specification or rule needs them.

| Capability | What it provides | Where to look |
| --- | --- | --- |
| `Quantifiers A` | Bounds of sets of assertions, used to interpret arbitrary families by their ranges | [Base](../Jingle/BI/Base.lean), [finite alternatives](../JingleExamples/Finite.lean) |
| `Extensional A` | Antisymmetry of entailment | [Laws](../Jingle/BI/Laws.lean) |
| `BIAffine A` | Every assertion entails `emp` | [Extensions](../Jingle/BI/Extensions.lean) |
| `Persistence A` | A model-specific `keep` operation and its structural laws | [Persistence](../Jingle/BI/Persistence.lean) |
| `BasicUpdate A` | A frame-preserving update `\|==>` | [Updates](../Jingle/BI/Updates.lean) |
| `MaskedUpdate A` | Mask-changing updates over `CoPset` | [Mask](../Jingle/BI/Mask.lean) |
| `BIUpdateFUpdate A` | The explicit law that embeds basic updates in same-mask updates | [Update rules](../Jingle/ProofMode/InstancesUpdates.lean) |
| `Later A` | An optional delayed assertion and laws for its introduction and use | [Later](../Jingle/BI/Later.lean) |
| `BILoeb A`, `LaterPersistence A` | Induction and its interaction with the reusable context | [Guarded test](../JingleTest/Guarded.lean) |

Individual assertions can have `Affine P`, `Absorbing P` or `Persistent P` instances. For example, closing a goal from one hypothesis requires accounting for every other spatial resource. `iexact` checks that either the remainder is affine or the target can absorb it. `iassumption` tries spatial candidates first and checks the remainder before committing. [The regressions](../JingleTest/Spatial.lean) include a goal with both a linear and a reusable copy of the same proposition.

The temporal extension has its own import, `Jingle.ProofMode.Tactics.Loeb`. Attaching a delay alone provides no induction rule. The guarded test checks this failure and a successful induction under the additional laws. The default `import Jingle` contains neither the operation nor the tactic.

## Interpreting reusable facts

An external theorem `h : P ⊢ Q` can always be used twice. This fact says nothing about whether a proof owns two copies of `P`. To avoid imposing a persistence operation on linear models, [the engine](../Jingle/ProofMode/Context.lean) chooses one interpretation of reusable facts when it starts a proof.

* With `Persistence A`, it uses the model's `keep` operation.
* Otherwise the derived interpretation is `keep P = ⌜emp ⊢ P⌝`. This records a closed proof. The laws are proved in [Persistence.validity](../Jingle/BI/Persistence.lean). No global instance of `Persistence A` is created.

The internal record `MoBI` carries this choice and the BI together through typed quotations. Reverse projections are confined to `Jingle.Internal`. Normal proofs never need to open that scope. The notation `□ P` in a user specification requires an actual persistence instance. Its definition is `emp ∧ keep P`, so the reusable part of a proof state supports both duplication and weakening. A standalone `P` stays linear unless its own laws say otherwise.

## A proof state denotes an entailment

The [context tree](../Jingle/ProofMode/Expr.lean) associates each user name with a stable `IVarId`, a flag and an assertion. Its interpretation is a separating conjunction. The empty tree denotes `emp`. A reusable leaf denotes `□ P` and a spatial leaf denotes `P`. Lean locals and pure facts remain in Lean's local context.

The proof marker `entails'` unfolds to ordinary entailment. It lets [the printer](../Jingle/ProofMode/Display.lean) recover names and context markers. The printer has no role in checking a proof. For example, removing a named leaf produces a proof of a split

$$
\Gamma \dashv\vdash \Delta * H.
$$

Here `H` already includes its box when appropriate. A tactic that keeps a reusable hypothesis in `Δ` uses a duplication theorem. A tactic cannot get the corresponding proof for an arbitrary linear leaf. Splitting for two subgoals follows the same principle. The final proof combines an entailment about the partition, a theorem for the selected connective and proofs for the children.

## Dependency boundary

| Import | Intended use |
| --- | --- |
| `Jingle.BI.Base` | Define semantics or implement a BI, with no proof-mode imports |
| `Jingle.BI.Mask` | Add mask data and the update protocol |
| `Jingle.BI` | Use notation, derived laws and ordinary instances |
| `Jingle.ProofMode` or `Jingle` | Interactive proofs and custom automation |
| `Jingle.ProofMode.Tactics.Loeb` | Explicit opt-in to guarded induction |
| `JingleExamples.*` and `JingleTest.*` | Examples and tests, outside the public import graph |

A program logic defines its own state interpretation, WP, evaluation contexts, recursion principle and adequacy. In Noel the [semantic import test](https://github.com/Wybxc/Noel/blob/main/Tests/Boundary.lean) checks that the semantics can use the shared BI laws and standard utilities independently of the proof mode and the optional temporal rules. [Carol](https://github.com/Wybxc/Noel/tree/main/Noel/Carol) uses the tactic engine for program steps. Its [regression test](https://github.com/Wybxc/Noel/blob/main/Tests/BI.lean) compares declaration names to catch duplicate connective heads.

## Proof status

The library, abstract clients and the independent counted-resource model have no proof holes. Its operations and statements are concrete, and the model proves all eight BI laws and both bound laws. Its model-dependent examples establish the intended interface. The tests of the raw count operations do not use these assumptions.

CI runs `lake build --wfail` and `lake test --wfail`, then replays the compiled declarations with Lean's `leanchecker`. The [community axiom auditor](https://github.com/leanprover-community/axiom-audit/tree/v0.1.2) checks transitive dependencies in the library, examples and tests. It allows `propext`, `Classical.choice` and `Quot.sound`. A dependency on `sorryAx` or a new axiom fails the check.

To reproduce the checks, run these commands at the project root. The last three use `axiom-audit` v0.1.2 built with the project's Lean toolchain and available on `PATH`. [CI](../.github/workflows/lean.yml) builds the tool separately, so consumers need no audit dependency.

```sh
lake build --wfail
lake test --wfail
lake env leanchecker Jingle JingleExamples JingleTest
lake env axiom-audit --root Jingle --modules-from Jingle
lake env axiom-audit --root JingleExamples --modules-from JingleExamples
lake env axiom-audit --root JingleTest --modules-from JingleTest
```

The directory checks include the optional guarded rules, which `import Jingle` leaves out. For a single declaration, use `#print axioms JingleExamples.Linear.counted` after importing `JingleExamples.Linear`. The audit concerns proof dependencies. Search completeness and the behavior of arbitrary metaprograms remain separate questions.

Jingle currently covers one commutative propositional BI with an embedding of Lean propositions, plus the extensions above. The masked update protocol fixes a mask representation. The rule engine is heuristic, and typed quotations use Lean's elaborator. Noncommutative contexts, metric rewriting, a universal language of masks and a standalone proof certificate format are outside this design.
