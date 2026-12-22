import RoundExact
import RoundDiffuse

/-! Theorem 2 as one statement: the shape of all near optimal directions and centers. The loss is measured
from the largest value over all directions, or over all pairs of centers, of the same sample. -/

open MeasureTheory ProbabilityTheory Set Filter Matrix
open scoped Topology ENNReal NNReal

noncomputable section

namespace GaussianRounds

open Access.Exposure

variable {u : ℝ} {n d : ℕ → ℕ}

/-- A direction within `ε` of the largest absolute score of the sample. -/
def TopScore (ε : ℝ) {n d : ℕ} (X : Matrix (Fin n) (Fin d) ℝ) (q : Matrix (Fin d) (Fin 1) ℝ) : Prop :=
  qᵀ * q = 1 ∧ ∀ q' : Matrix (Fin d) (Fin 1) ℝ, q'ᵀ * q' = 1 → absScore (X * q') - ε ≤ absScore (X * q)

/-- Two centers within `ε` of the largest training gain of the sample. -/
def TopGain (ε : ℝ) {n d : ℕ} (X : Matrix (Fin n) (Fin d) ℝ) (cp cm : EuclideanSpace ℝ (Fin d)) : Prop :=
  ∀ cp' cm', trained (rows X) cp' cm' - ε ≤ trained (rows X) cp cm

/-- Near optima of the sample are near optimal for the limits of Theorem 1. -/
lemma top_near (hP : PressureFormula) (hu : 0 < u) (hg : Access.Growing n d u) (hd : ∀ k, 1 ≤ d k)
    {ε : ℝ} (hε : 0 < ε) : Tendsto (fun k => gmat (Fin (n k)) (Fin (d k))
      {X | (∃ q, TopScore (ε / 2) X q ∧ absScore (X * q) < best u - ε) ∨
        ∃ cp cm, TopGain (ε / 2) X cp cm ∧ trained (rows X) cp cm < u ^ 2 + best u ^ 2 - ε})
      atTop (𝓝 0) := by
  obtain ⟨-, -, -, m, P, -, -, att⟩ := optimization hP hu hg hd (half_pos hε)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds att (fun _ => bot_le) fun k =>
    measure_mono ?_
  rintro X (⟨q, hq, h⟩ | ⟨cp, cm, hc, h⟩)
  · refine Or.inl ?_
    linarith [hq.2 ((P k).output m () X) ((P k).orth _)]
  · refine Or.inr (Or.inr ?_)
    linarith [hc (middle (rows X) + best u • column ((P k).output m () X))
      (middle (rows X) - best u • column ((P k).output m () X))]

/-- **Theorem 2**, from the pressure formula of the companion paper. There is one probability law `ν` on the
line, symmetric, with a density at most `1 / √(2π)` and support exactly `{x | u ^ 2 / A ≤ |x|}`, where
`A = best u` is the limit of the largest absolute score. It is the law of formula (10) of the paper:
for every price `R` of least total cost, falling at rate `γ`, every Brownian motion `B`, and every solution
`X` of `X t = B t + ∫ s in 0..t, γ s * v_x (s, X s)`, where `v` is the value function of `R`, the sum of `B 1`
and the predictor `guess R γ X` has the law `ν`. For samples of growing size and every accuracy
`δ` there is a loss `ε > 0` such that, with probability tending to one, simultaneously for all choices:
* the projections on every direction within `ε` of the largest absolute score have an empirical law
  within `δ` of `ν` in quadratic Wasserstein distance;
* for any two centers within `ε` of the largest gain, with `q` the unit vector from `cm` to `cp`, every
  assignment to nearest centers has shares within `δ` of one half, the centers are within `δ` of
  `X̄ ± A q`, the projection of `X̄` on `q` is at most `δ`, and the projections on `q` have an empirical
  law within `δ` of `ν` (this is `Placed`);
* the expected squared loss of these centers on an independent standard Gaussian observation exceeds
  the least possible one by `u ^ 2 + (A - √(2 / π)) ^ 2` up to `δ`;
* for exact maximizers, the smallest absolute projection, and the smallest distance of a point to the
  bisector of the two centers, are within `δ` of `u ^ 2 / A`. -/
theorem near_optima (hP : PressureFormula) (hu : 0 < u) : ∃ ν : Measure ℝ,
    IsProbabilityMeasure ν ∧
    (∃ f : ℝ → ℝ≥0∞, Measurable f ∧ (∀ x, f x ≤ ENNReal.ofReal (1 / √(2 * Real.pi))) ∧
      ν = volume.withDensity f) ∧
    ν.support = {x | u ^ 2 / best u ≤ |x|} ∧ ν.map (fun x => -x) = ν ∧
    (∀ R γ : ℝ → ℝ, Best u R → Falls R γ → ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω)
      (B : ℝ≥0 → Ω → ℝ) (X : ℝ → Ω → ℝ), IsBrownianReal B P →
        (∀ᵐ ω ∂P, Solves R γ (along B ω) (X · ω)) →
          P.map (fun ω => B 1 ω + guess R γ (X · ω)) = ν) ∧
    ∀ n d : ℕ → ℕ, Access.Growing n d u → (∀ k, 1 ≤ d k) → ∀ δ > 0, ∃ ε > 0,
      Tendsto (fun k => gmat (Fin (n k)) (Fin (d k)) {X | ∃ q, TopScore ε X q ∧
        ENNReal.ofReal δ < Access.W2 (Access.rowLaw (X * q)) (upright ν)}) atTop (𝓝 0) ∧
      Tendsto (fun k => gmat (Fin (n k)) (Fin (d k)) {X | ∃ cp cm, TopGain ε X cp cm ∧
        ¬ Placed u ν δ X cp cm}) atTop (𝓝 0) ∧
      Tendsto (fun k => gmat (Fin (n k)) (Fin (d k)) {X | ∃ cp cm, TopGain ε X cp cm ∧
        δ < |testLoss cp cm - bestTest (d k) - (u ^ 2 + (best u - √(2 / Real.pi)) ^ 2)|}) atTop (𝓝 0) ∧
      Tendsto (fun k => gmat (Fin (n k)) (Fin (d k)) {X | ∃ q, TopScore 0 X q ∧
        δ ≤ |(⨅ i, |(X * q) i 0|) - u ^ 2 / best u|}) atTop (𝓝 0) ∧
      Tendsto (fun k => gmat (Fin (n k)) (Fin (d k)) {X | ∃ cp cm, TopGain 0 X cp cm ∧
        δ ≤ |(⨅ i, Metric.infDist (rows X i) (bisector cp cm)) - u ^ 2 / best u|}) atTop (𝓝 0) := by
  obtain ⟨ν, hν, uniq⟩ := limit_law hP hu
  refine ⟨ν, hν.prob, hν.density, hν.supp, hν.even, fun R γ hR hγ Ω _ P B X hB hX =>
    uniq _ (diffuse_law hP hu hR hγ hB hX).2, fun n d hg hd δ hδ => ?_⟩
  obtain ⟨ε₁, e1, H1⟩ := law_near hP hu hg hd hν hδ
  obtain ⟨ε₂, e2, H2⟩ := centers_near hP hu hg hd hν hδ
  obtain ⟨ε₃, e3, H3⟩ := test_excess hP hu hg hd hδ
  set ε := min ε₁ (min ε₂ ε₃)
  have ε0 : 0 < ε := by positivity
  have l1 : ε ≤ ε₁ := min_le_left _ _
  have l2 : ε ≤ ε₂ := (min_le_right _ _).trans (min_le_left _ _)
  have l3 : ε ≤ ε₃ := (min_le_right _ _).trans (min_le_right _ _)
  have top := top_near hP hu hg hd ε0
  have join : ∀ {s t : ∀ k, Set (Matrix (Fin (n k)) (Fin (d k)) ℝ)},
      Tendsto (fun k => gmat (Fin (n k)) (Fin (d k)) (t k)) atTop (𝓝 0) →
      (∀ k, s k ⊆ {X | (∃ q, TopScore (ε / 2) X q ∧ absScore (X * q) < best u - ε) ∨
        ∃ cp cm, TopGain (ε / 2) X cp cm ∧ trained (rows X) cp cm < u ^ 2 + best u ^ 2 - ε} ∪ t k) →
      Tendsto (fun k => gmat (Fin (n k)) (Fin (d k)) (s k)) atTop (𝓝 0) := fun ht sub => by
    have lim := top.add ht
    rw [add_zero] at lim
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds lim (fun _ => bot_le)
      fun k => (measure_mono (sub k)).trans (measure_union_le _ _)
  refine ⟨ε / 2, half_pos ε0, join H1 fun k => ?_, join H2 fun k => ?_, join H3 fun k => ?_, ?_, ?_⟩
  · rintro X ⟨q, hq, h⟩
    by_cases c : absScore (X * q) < best u - ε
    · exact Or.inl (Or.inl ⟨q, hq, c⟩)
    · exact Or.inr ⟨q, hq.1, by linarith [not_lt.1 c], h⟩
  · rintro X ⟨cp, cm, hc, h⟩
    by_cases c : trained (rows X) cp cm < u ^ 2 + best u ^ 2 - ε
    · exact Or.inl (Or.inr ⟨cp, cm, hc, c⟩)
    · exact Or.inr ⟨cp, cm, by linarith [not_lt.1 c], h⟩
  · rintro X ⟨cp, cm, hc, h⟩
    by_cases c : trained (rows X) cp cm < u ^ 2 + best u ^ 2 - ε
    · exact Or.inl (Or.inr ⟨cp, cm, hc, c⟩)
    · exact Or.inr ⟨cp, cm, by linarith [not_lt.1 c], h⟩
  · simpa only [TopScore, sub_zero, and_assoc] using direction_margin hP hu hg hd hδ
  · simpa only [TopGain, sub_zero] using center_margin hP hu hg hd hδ

end GaussianRounds

#print axioms GaussianRounds.near_optima
