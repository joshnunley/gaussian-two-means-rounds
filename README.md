# Gaussian Two-Means and the Cost of Product Rounds

Proof companion to Joshua Nunley's paper. For independent standard Gaussian rows with dimension divided by sample size tending to a fixed positive number, the paper studies both absolute projection and two free centers. It proves stable attainment to fixed accuracy, balance and a common limiting projection law for every near optimum, and a sharp loss proportional to the reciprocal of the round count. Dimension tends to infinity first.

## What is proved in Lean

| Paper | Lean | Status |
|---|---|---|
| Theorem 1, limits of the best absolute score, sign score and two-center gain, and their attainment with a fixed number of matrix products, a stable direction and $O(nd)$ real operations | `optimization` | Proved from the hypothesis below |
| Theorem 3, the exact leading losses $C_u/m$ of the absolute score and $2AC_u/m$ of the training gain after $m$ rounds, with $C_u>0$, also when the centers are returned within the budget | `product_rounds` | Proved without hypotheses |
| Theorem 3, the best values for $m$ rounds as limits for actual procedures | `round_upper`, `round_attained`, `gain_upper`, `gain_attained`, `centers_upper`, `centers_attained` | Proved without hypotheses |
| Inequality (8), curvature on an interval of constant slope, with $\ge$ in place of $>$, for finitely many slopes and a smoothed absolute value, and the shape it gives for the absolute value itself | `smooth_curved`, `swing` | Proved without hypotheses |
| Theorem 2, shape of every near optimum: one limiting law with its density bound, symmetry and exact support, convergence in Wasserstein distance, balance and positions of the centers, test loss, and the smallest margins of exact fits | `near_optima` | Proved from the hypothesis below |
| Theorem 2, description (10) of the limiting law by the end of a diffusion | `near_optima`, `diffuse_law` | Proved from the hypothesis below, for every Brownian motion in the sense of Mathlib |
| Section 5, the final value $R(1)=u^2/A$ of the optimal price | `final_width` | Proved without hypotheses |

The one hypothesis is `PressureFormula`. It is Theorem 1 of the companion paper on [Gaussian projection pursuit](https://github.com/joshnunley/gaussian-projection-pursuit), for one projection without marks, and its Lean proof is not complete. It is stated as a proposition and assumed by name, never as an axiom.

The results on matrix products come from the companion library on [projection access](https://github.com/joshnunley/projection-access), where they are proved without hypotheses. The [statement guide](SCOPE.md) explains the definitions, the order of the proof and what remains written.

## Reproduce

With Git, Python 3.10 or newer and elan's Lean and Lake shims, run from the top directory

```sh
python3 verify.py
```

* [Reproduction](REPRODUCE.md) explains the pinned versions, online and offline modes, checks and expected results.
* [Statement listing](logs/statements.log), [axiom reports](logs/lean.log) and [module audit](logs/inspection.log) give the reference output.

A round allows one forward and then one transpose request, with either empty. The asymptotic equivalents concern a bound on rounds of sublinear width. They give no rate for a round count increasing jointly with dimension and no claim for Lloyd iteration.

Joshua Nunley directed the research. OpenAI Codex (GPT-6) contributed to mathematical development, drafting, formalization, proof review and verification. OpenAI Codex (GPT-6) developed the first version of the companion. Claude (Anthropic) formalized Theorems 1, 2 and 3 in Lean, working from the written proofs by OpenAI Codex (GPT-6).
