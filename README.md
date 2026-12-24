# Jump-count ordering beyond total positivity in weighted increasing paths

Lean 4 companion to Ben Hardisty’s manuscript, **version 19 (23 December 2026)**. The numbering below follows **Remark 3.12** of that version. The manuscript cites [source revision `a2f19a9`](https://github.com/Priceeqn1/bridge-count-ordering-lean/tree/a2f19a951087c827b0967eadfc18772d0c2b455c) in reference [18].

For weighted increasing paths, total positivity of order two (TP₂) of the jump kernel implies coefficientwise TP₂ of the prefix and suffix visit-count arrays. Lean also verifies that the converse fails. In the Toeplitz family of Theorem 4.7, the arrays retain this property for **1/2 ≤ θ < 1** even though the kernel fails TP₂.

[General theorems](CommonTime/Targets.lean) · [Theorem 4.7](CommonTime/Theorem47.lean) · [Build cited in the paper](https://github.com/Priceeqn1/bridge-count-ordering-lean/actions/runs/44678555412) · [Workflow history](https://github.com/Priceeqn1/bridge-count-ordering-lean/actions/workflows/lean.yml)

## What Lean verifies

All declarations below belong to the `CommonTime` namespace. The six general targets are collected in [Targets.lean](CommonTime/Targets.lean). Theorem 4.7 has its own [combined declaration](CommonTime/Theorem47.lean).

| Manuscript v19 | Statement | Lean declaration |
| --- | --- | --- |
| Lemma 3.8 | Backward time–state minors for positive state indices under positive-column TP₂ | `backward_time_state_minor_positive` |
| Lemma 3.8 | Backward time–state minors including state zero under full TP₂ | `backward_time_state_minor_full` |
| Lemma 3.9 | Common-time crossing minors under positive-column TP₂, including the cut at zero | `crossing_time_minor` |
| Theorem 3.10 | Coefficientwise TP₂ of prefix-count arrays under positive-column TP₂ | `prefix_count_array_TP2` |
| Theorem 3.10 | Coefficientwise TP₂ of suffix-count arrays under full TP₂ | `suffix_count_array_TP2` |
| Corollary 3.11 | Coefficientwise log-concavity of jump-count weights under full TP₂ | `jump_count_logconcavity` |
| Theorem 4.7(a) | Sharp threshold for kernel TP₂ | [`theorem_4_7_a`](CommonTime/ToeplitzTP2.lean) |
| Theorem 4.7(b) | Sharp threshold for coefficientwise TP₂ of both count arrays | [`theorem_4_7_b`](CommonTime/Theorem47.lean) |

### Reading the definitions

An increasing path starts at 0 and ends at an arbitrary finite endpoint `k`. A row indexed by `r` intermediate vertices corresponds to `r + 1` jumps. The counted sites are the prefix `[1, q]` or the suffix `[q, k − 1]`. Both include `q`.

In [Definitions.lean](CommonTime/Definitions.lean), `PositiveColumnTP2` tests ordered kernel minors whose column indices are both positive. `FullTP2` also tests minors involving column zero. The strictly lower-triangular kernel has positive weights on admissible jumps. Independent site activities are represented by `MvPolynomial (Fin (k+1)) ℝ`. The predicate `CoeffNonneg` requires a nonnegative coefficient for every monomial.

### The sharp thresholds in Theorem 4.7

For the Toeplitz kernel with unit jumps of weight 1 and longer jumps of weight θ > 0, [`CommonTime.theorem_4_7`](CommonTime/Theorem47.lean) combines two equivalences.

- For each finite truncation with `k ≥ 4`, the kernel is TP₂ exactly when `θ ≥ 1`.
- All ordered 2 × 2 minors of the prefix and suffix count arrays are coefficientwise nonnegative simultaneously for every endpoint and every cut `1 ≤ q < k` exactly when `θ ≥ 1/2`.

For necessity in the second statement, [`witness_coeff`](CommonTime/Witness.lean) gives the coefficient of `a₁ a₃ a₄` in the prefix minor at `k = 5`, `q = 1`, rows `(1, 2)` and columns `(0, 1)`. It equals `θ²(2θ − 1)`, which is negative for `0 < θ < 1/2`.

Lean proves the general suffix result directly. For Theorem 4.7 it groups pairs of paths by their activity monomial and uses a coupled binary-chain recursion. The manuscript gives separate proofs of the run and convolution lemmas in their wider ranges and of the classical Toeplitz log-concavity criterion.

## Scope of the manuscript’s other results

The table above defines the scope of the Lean certificate. In particular, **Section 4.4 is outside this formalization**.

- **Theorem 4.10** gives the two-threshold criterion for all row pairs and the consequences of testing consecutive rows. Its coupling argument and Propositions 4.11–4.12 are proved in the manuscript.
- **Theorem 4.13** separates consecutive-row tail ordering from coefficientwise count-array TP₂. The manuscript proves the reduction to finite checks and the minimality of endpoint seven. The accompanying **manuscript supplement** contains `reproducibility/verify_tail_separation.py` and `reproducibility/independent_check.py`. These check the finite inequalities and the coefficient `−1/1350` at endpoint seven.
- The evaluated interval in Proposition 4.5, the score results in Section 5, the repair application in Theorem 6.1 and the appendices also lie outside the Lean certificate.

The repository’s optional [finite polynomial checks](scripts/independent_poly_checks.py) concern the general count-array results. Use the manuscript supplement for the endpoint-seven certificate.

## Reproduce the checks

The project pins [Lean 4](lean-toolchain) and [mathlib](lakefile.toml) to **v4.35.0**. Install Git, Python 3 and [elan](https://lean-lang.org/install/manual/). Start with a fresh clone. Run the source scan before Lake downloads dependencies because the scan recursively reads Lean files under the project root.

```bash
git clone https://github.com/Priceeqn1/bridge-count-ordering-lean.git
cd bridge-count-ordering-lean
# To reproduce the source cited in reference [18], uncomment the next line.
# git switch --detach a2f19a951087c827b0967eadfc18772d0c2b455c
python3 scripts/check_no_gaps.py
lake update
lake exe cache get
lake build
```

The two main audit files print the axiom dependencies of the declarations in the table.

```bash
lake env lean ProofAudit.lean
lake env lean ProofAuditTheorem47.lean
```

To run every focused audit, including the two above, use Bash from the repository root.

```bash
(
  set -eo pipefail
  for audit in ProofAudit*.lean; do
    lake env lean "$audit"
  done | tee lean-axioms.log
  if grep -nF 'sorryAx' lean-axioms.log; then
    exit 1
  fi
)
```

Inspect the reported dependencies. The [November 20 build cited in v19](https://github.com/Priceeqn1/bridge-count-ordering-lean/actions/runs/44678555412) reported only subsets of `propext`, `Classical.choice` and `Quot.sound` for the audited declarations. The [workflow](.github/workflows/lean.yml) also rejects `sorryAx` in the audit output. The source scan is a separate syntactic check.

For optional finite examples, run `python3 scripts/independent_poly_checks.py`. This regenerates [finite_check_report.json](finite_check_report.json). The negative controls deliberately test suffix inequalities under weaker hypotheses.

## Verification history

- [Original six targets](https://github.com/Priceeqn1/bridge-count-ordering-lean/actions/runs/43680554382) and [the original statement map](FORMALIZATION_MAP.md).
- [Theorem 4.7 integration](THEOREM47_INTEGRATION.md), [comparison with the manuscript](https://github.com/Priceeqn1/bridge-count-ordering-lean/pull/1#issuecomment-7031387629) and [merged pull request](https://github.com/Priceeqn1/bridge-count-ordering-lean/pull/1).
- [Post-merge validation](https://github.com/Priceeqn1/bridge-count-ordering-lean/actions/runs/44682196989) and [validation with the explicit axiom guard](https://github.com/Priceeqn1/bridge-count-ordering-lean/actions/runs/44773911551).

The historical records refer to the manuscript drafts used during formalization. The v19 numbering above identifies the same formal statements. The formalization was developed with AI assistance and checked by the Lean kernel.
