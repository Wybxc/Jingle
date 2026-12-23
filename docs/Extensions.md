# Extending Jingle

[Design](Design.md) · [Rule classes](../Jingle/ProofMode/Classes.lean) · [Programming interface](../Jingle/ProofMode/ProofModeM.lean)

## Choose the smallest extension

| The client needs to… | Start with… |
| --- | --- |
| Destructure a resource or build one from a partition | `IntoSep` and `FromSep` |
| Supply or consume an implication | `FromWand` and `IntoWand` |
| Carry an assertion through an outer connective | `Frame` |
| Supply a witness or expose a hidden one | `FromExists` and `IntoExists` |
| Introduce or specialize a binder | `FromForall` and `IntoForall` |
| Transform a context or change a goal under a modality | `FromModal`, `ElimModal` and `Modality` |
| Match a new domain rule before proposing a partition | `ProofModeM.runTactic`, `Hyps` and `firstMatch?` |
| Teach rule search how to solve a family of class goals | `ipm_tactic_instance` and `SynthTactic` |

## 1. Give an assertion its public proof rules

A semantic conjunction can store the fields of an object in a different order from the order presented by a proof pattern. State the conversion in each supported direction.

```lean
import Jingle
open Jingle BI ProofMode

namespace Guide
variable [BI A]

def entry (key value : A) : A := iprop(value ∗ key)

instance (K V : A) : IntoSep (entry K V) K V := ⟨sep_comm.mp⟩
instance (K V : A) : FromSep (entry K V) K V := ⟨sep_comm.mp⟩

example (K V : A) : entry K V ⊢ entry V K := by
  iintro ⟨Hkey, Hvalue⟩
  isplitl [Hvalue]
  · iexact Hvalue
  · iexact Hkey

end Guide
```

The first rule proves `entry K V ⊢ K ∗ V`. The second proves `K ∗ V ⊢ entry K V`. A one-way interface can supply just one rule. Ordinary Lean instances are enough. Use `scoped instance` in a client namespace when an interpretation should be local to that client.

`iprop(...)` selects assertion syntax where Lean also has a meaning for the same expression, such as `∧` or `→`. The entailment notation already interprets its two sides. An argument to an ordinary Lean function may need its own explicit `iprop(...)`. A program logic may introduce its own notation on top of these operations.

## 2. Give a finite choice binder syntax in proofs

[Finite.lean](../JingleExamples/Finite.lean) represents a binary choice by an ordinary disjunction. It has a witness in `Bool`. The proof rules are enough for `iexists` and `iintro`, even when a model does not have arbitrary joins.

```lean
import Jingle
open Jingle BI ProofMode

namespace Guide
variable [BI A]

def choice (P : Bool → A) : A := iprop(P false ∨ P true)

instance (P : Bool → A) : IntoExists (choice P) P where
  into_exists h := or_elim (h false) (h true)

instance (P : Bool → A) : FromExists (choice P) P where
  from_exists
    | false => or_intro_l
    | true => or_intro_r

example (P : Bool → A) : choice P ⊢ choice (fun b => P (!b)) := by
  iintro ⟨%b, H⟩
  iexists (!b)
  rw [Bool.not_not]
  iexact H

end Guide
```

Here `IntoExists P Φ` accepts a proof of `Φ x ⊢ R` for each witness and returns `P ⊢ R`. `FromExists P Φ` gives `Φ x ⊢ P` for any chosen witness. The two universal rules are dual. This formulation also lets `iintro %hp` introduce a pure premise without constructing a logical universal. For full quantification over an arbitrary Lean sort, supply `Quantifiers A`.

## 3. Introduce and eliminate a modality

[Rules.lean](../JingleExamples/Rules.lean) defines `borrow R P` as `R -∗ P ∗ R`. Introducing it can leave the entire context intact. Eliminating it inside `borrow R Q` composes two uses of the same resource.

The implementation proves a `FromModal` rule with `modality_id` and an `ElimModal` rule indexed by the same `R` on the hypothesis and the goal. The matched-premise flag records whether the hypothesis came from the reusable context. [The class signature](../Jingle/ProofMode/Classes.lean) includes a pure side condition and the new goal. Client code just uses `imod H with HP` and `imodintro`. The negative test checks that a rule for borrowing `R` cannot change the resource to an unrelated `S`.

A rule that talks about both kinds of context can take `[MoBI A]` and locally `open scoped Jingle.Internal` in the implementation section. This gives its quotations the same dictionary as the goal. Keep public propositions on ordinary `[BI A]` and precisely the capabilities they mention. [The example](../JingleExamples/Rules.lean) closes the implementation section before checking the client.

## 4. Implement a tactic with a custom search order

Read [Search.lean](../JingleExamples/Search.lean) from top to bottom. The client command `isupply [HP HQ]` looks for a hypothesis that discharges the left conjunct. Its implementation has five steps.

1. `ProofModeM.runTactic` starts or resumes a proof. It passes the Lean goal and a `ProofGoal` with the carrier, dictionary, context and target.
2. `ProofModeM.trySynthInstanceQ` finds a `FromSep` rule for the target, with metavariables for its two parts.
3. `Hyps.findWithInfo` resolves one name to an identifier. `Hyps.remove false` yields a smaller context, the selected assertion and a proof of the partition. The flag preserves reusable assertions. Use `Hyps.split` to allocate several named resources to a child. [The split tactic](../Jingle/ProofMode/Tactics/Split.lean) shows the latter case.
4. `addBIGoal` creates an obligation for the right conjunct in the remaining context. The example deliberately creates this goal before checking `FromAssumption` for the left. In a failed branch it must disappear.
5. `supplyLeft` combines the partition, the selected instances and the proof of the right goal. The tactic assigns this application to the original goal. Lean checks the result.

[`ProofModeM.firstMatch?`](../Jingle/ProofMode/Search.lean) commits the first `some` result. A normal mismatch returns `none`. The combinator restores Lean's tactic state and the pending proof-mode goals on each miss. It also restores state and rethrows exceptions. A misspelled name remains an error. Keep external side effects outside a speculative branch.

## 5. Control search costs

The default search for rule classes uses Lean instances and the input and output positions declared by the rule. `@[ipm_class]` enables the specialized solver when called by Jingle. Ordinary Lean synthesis remains available to other code. Use `#ipm_synth` for a concrete rule goal. `@[ipm_backtrack]` lets the solver try another instance after matching the head and failing a premise. Scope this permission narrowly in recursive rules.

For a rule whose shape requires term inspection, the [synthesis attributes](../Jingle/ProofMode/SynthInstanceAttr.lean) expose `SynthTactic` and `SynthTacticResult`. See [existential framing](../Jingle/ProofMode/InstancesFrame.lean) for a complete example. Set `jingle.frame.instantiateExists` to `false` to prevent framing from choosing an existential witness. For evaluation order, language expressions or domain-specific recursion, implement the tactic in the client. [Carol's evaluation focus](https://github.com/Wybxc/Noel/blob/main/Noel/Carol/Focus.lean) is an example.

## What an extension should test

* Run the simplest client with only the capabilities its theorem states.
* Check failure on a missing resource, an incompatible mask or a wrong mode.
* Run another tactic after failure to detect changes to the goal or the remaining context.
* For a new syntax form, test the printed goal and its interpretation when reparsed.
* Inspect the transitive axioms of the proof term if the project contains unfinished examples.
