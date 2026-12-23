# Source and attribution

Jingle includes modified Lean code from [Iris-Lean at 04b7689c](https://github.com/leanprover-community/iris-lean/tree/04b7689c294bb1dd6401e2dd53b337871934ea47/Iris/Iris).
See the [upstream notice](https://github.com/leanprover-community/iris-lean/blob/04b7689c294bb1dd6401e2dd53b337871934ea47/NOTICE),
the local [NOTICE](../NOTICE) and [LICENSE](../LICENSE). Adapted files retain author and copyright information.

| Area | What Jingle uses and changes |
| --- | --- |
| `Std` | Selected mask, namespace, set, notation and elaboration support. |
| `BI` | Syntax, derived laws, classes and update rules ported to shared connective heads and a preorder. The BI signature and the dictionary for the proof engine are specific to Jingle. |
| `ProofMode` | Named contexts, quotation, rule search, patterns, display and tactics ported to those interfaces. The optional temporal module contains the guarded induction tactic. |

[MoSeL](https://iris-project.org/pdfs/2018-icfp-mosel-final.pdf) supplies the rule-oriented design.
The [Iris in Lean paper](https://arxiv.org/abs/2609.24252) describes the upstream project.
Jingle is maintained independently. It has no Lake dependency on a particular model,
program logic or the upstream repository.

When importing an upstream change, record the source revision and the affected files,
keep the licensing notices, check the capability requirements and run the positive and
negative examples. A tactic for one specific logic belongs in that client.
