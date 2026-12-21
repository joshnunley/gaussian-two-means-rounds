# Gaussian Two-Means and the Cost of Product Rounds

Proof companion to Joshua Nunley's paper. For independent standard Gaussian rows with dimension divided by sample size tending to a fixed positive number, the paper studies both absolute projection and two free centers. It proves stable attainment to fixed accuracy, balance and a common limiting projection law for every near optimum, and a sharp loss proportional to the reciprocal of the round count. Dimension tends to infinity first.

This repository checks **selected analytical reductions in Lean**. Examples include exclusion of an affine interval from covariance bounds, the assigned-center identity, two nonnegative price losses and the shifted predictor's exact cost. Theorems 1–3 also use written arguments, including projection results, diffusion estimates and limit passages. There are no numerical inputs to certify.

## Reproduce

With Git, Python 3.10 or newer and elan's Lean and Lake shims, run from the top directory

```sh
python3 verify.py
```

* [Statement guide](SCOPE.md) maps paper equations to exact declarations, hypotheses and written steps.
* [Reproduction](REPRODUCE.md) explains the pinned versions, online and offline modes, checks and expected results.
* [Lean statement listing](logs/statements.log), [named axiom reports](logs/lean.log) and [declaration audit](logs/inspection.log) give the reference output.

A round allows one forward and then one transpose request, with either empty. The asymptotic equivalents concern a bound on rounds of sublinear width. They give no rate for a round count increasing jointly with dimension and no claim for Lloyd iteration.

Joshua Nunley directed the research. OpenAI Codex (GPT-6) contributed to mathematical development, drafting, formalization, proof review and verification.
