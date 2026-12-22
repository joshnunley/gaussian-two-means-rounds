import RoundFit
import RoundWass

/-! With probability tending to one, any two centers with nearly the largest gain are close to the two
points at distance `A` from the mean on a line whose projections are close to the limit law. -/

open MeasureTheory ProbabilityTheory Set Filter Matrix
open scoped Topology ENNReal

noncomputable section

namespace GaussianRounds

open Access.Exposure

variable {u : ℝ} {n d : ℕ → ℕ} {ν : Measure ℝ}

lemma upright_prob (hν : LimitLaw u ν) : IsProbabilityMeasure (upright ν) := by
  have := hν.prob
  exact Measure.isProbabilityMeasure_map (by fun_prop)

lemma upright_mem (hν : LimitLaw u ν) : MemLp (fun x : Fin 1 → ℝ => x 0) 2 (upright ν) := by
  have := hν.prob
  have m : Measurable fun (x : ℝ) (_ : Fin 1) => x := by fun_prop
  rw [upright, memLp_map_measure_iff (measurable_pi_apply 0).aestronglyMeasurable m.aemeasurable]
  exact (memLp_two_iff_integrable_sq measurable_id.aestronglyMeasurable).2 hν.sq

lemma upright_int (ν : Measure ℝ) {f : ℝ → ℝ} (hf : Measurable f) :
    ∫ x, f (x 0) ∂(upright ν) = ∫ x, f x ∂ν := by
  have m : Measurable fun (x : ℝ) (_ : Fin 1) => x := by fun_prop
  exact integral_map m.aemeasurable (hf.comp (measurable_pi_apply 0)).aestronglyMeasurable

/-- The limit law is centered. -/
lemma law_mean (hν : LimitLaw u ν) : ∫ x, x ∂ν = 0 := by
  have a : ∫ x, x ∂(ν.map fun x => -x) = ∫ x, -x ∂ν :=
    integral_map measurable_neg.aemeasurable measurable_id.aestronglyMeasurable
  rw [hν.even, integral_neg] at a
  linarith

/-- Projections close to the limit law have a small mean. -/
lemma mean_small (hν : LimitLaw u ν) {n : ℕ} (Y : Matrix (Fin n) (Fin 1) ℝ) {δ : ℝ} (hδ : 0 < δ)
    (h : Access.W2 (Access.rowLaw Y) (upright ν) < ENNReal.ofReal δ) :
    |(n : ℝ)⁻¹ * ∑ i, Y i 0| ≤ δ := by
  have := upright_prob hν
  have l1 : Lip 1 fun x : ℝ => x := fun x y => by rw [one_mul]
  have l2 : Lip 1 fun x : ℝ => -x := fun x y => by
    rw [one_mul, ← neg_sub', abs_neg]
  have a := lip_near l1 (upright_mem hν) hδ h
  have b := lip_near l2 (upright_mem hν) hδ h
  have c : ∫ x, x 0 ∂(upright ν) = ∫ x, x ∂ν := upright_int ν measurable_id
  rw [integral_neg, integral_neg] at b
  rw [c, law_mean hν, ← mean_eq] at a b
  exact abs_le.2 ⟨by linarith, by linarith⟩

/-- Two centers within `δ` of `X̄ ± A q`, where the projections on `q` are within `δ` of `ν`, with groups
whose shares are within `δ` of one half. -/
def Placed (u : ℝ) (ν : Measure ℝ) (δ : ℝ) {n d : ℕ} (X : Matrix (Fin n) (Fin d) ℝ)
    (cp cm : EuclideanSpace ℝ (Fin d)) : Prop :=
  ∃ (q : EuclideanSpace ℝ (Fin d)) (r : ℝ), ‖q‖ = 1 ∧ 0 < r ∧ cp - cm = r • q ∧
    (∀ S, Nearest (rows X) cp cm S → |share S - 1 / 2| ≤ δ) ∧
    ‖cp - (middle (rows X) + best u • q)‖ ≤ δ ∧ ‖cm - (middle (rows X) - best u • q)‖ ≤ δ ∧
    |Inner.inner ℝ q (middle (rows X))| ≤ δ ∧ best u - δ ≤ absScore (X * single q) ∧
    Access.W2 (Access.rowLaw (X * single q)) (upright ν) ≤ ENNReal.ofReal δ

/-- **Centers with nearly the largest gain.** For every accuracy there is a loss of gain below which, with
probability tending to one, all pairs of centers have the stated shape. -/
theorem centers_near (hP : PressureFormula) (hu : 0 < u) (hg : Access.Growing n d u)
    (hd : ∀ k, 1 ≤ d k) (hν : LimitLaw u ν) {δ : ℝ} (hδ : 0 < δ) : ∃ ε > 0,
    Tendsto (fun k => gmat (Fin (n k)) (Fin (d k)) {X | ∃ cp cm,
      u ^ 2 + best u ^ 2 - ε ≤ trained (rows X) cp cm ∧ ¬ Placed u ν δ X cp cm}) atTop (𝓝 0) := by
  have gt := best_gt hu
  have A0 : 0 < best u := hu.trans gt
  obtain ⟨ε₁, e1, far⟩ := law_near hP hu hg hd hν (half_pos hδ)
  set A := best u with hA
  set C := 6 * A + 2 * u ^ 2 + 14
  have C1 : 1 ≤ C := by have := sq_nonneg u; linarith
  set β := min (min (1 / 8) (A / 2)) (min (δ / C) (ε₁ / C))
  have β0 : 0 < β := by positivity
  have b1 : β ≤ 1 / 8 := (min_le_left _ _).trans (min_le_left _ _)
  have b2 : β ≤ A / 2 := (min_le_left _ _).trans (min_le_right _ _)
  have b3 : C * β ≤ δ := by
    have := (min_le_right (min (1 / 8) (A / 2)) _).trans (min_le_left (δ / C) (ε₁ / C))
    rwa [le_div_iff₀' (by linarith)] at this
  have b4 : C * β ≤ ε₁ := by
    have := (min_le_right (min (1 / 8) (A / 2)) _).trans (min_le_right (δ / C) (ε₁ / C))
    rwa [le_div_iff₀' (by linarith)] at this
  have b5 : β ≤ δ := by nlinarith
  obtain ⟨g, g0, gA, even⟩ := contrast_even hP hu hg β0
  -- the loss
  obtain ⟨e, e0, x1, x2, x3, x4⟩ : ∃ e > 0, 2 * e < g * (2 * A - g) ∧ 2 * e ≤ A * β ∧
      4 * (2 * e + 2 * A * e + e ^ 2) ≤ β ^ 2 ∧ e ≤ β := by
    have p1 : 0 < g * (2 * A - g) := mul_pos g0 (by linarith)
    have p2 := mul_pos A0 β0
    set e := min (min (g * (2 * A - g) / 4) (A * β / 2)) (min (β ^ 2 / (4 * (3 + 2 * A))) (min β 1))
    have h1 : e ≤ g * (2 * A - g) / 4 := (min_le_left _ _).trans (min_le_left _ _)
    have h2 : e ≤ A * β / 2 := (min_le_left _ _).trans (min_le_right _ _)
    have h3 : e ≤ β ^ 2 / (4 * (3 + 2 * A)) := (min_le_right _ _).trans (min_le_left _ _)
    have h4 : e ≤ β := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
    have h5 : e ≤ 1 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
    have h6 : 0 < e := by positivity
    rw [le_div_iff₀ (by positivity)] at h3
    exact ⟨e, h6, by linarith, by linarith, by nlinarith, h4⟩
  have T1 := middle_limit hu hg e0
  have T2 := contrast_top hP hu hg e0
  have lim := (T1.add T2).add (even.add far)
  simp only [add_zero] at lim
  refine ⟨e, e0, tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds lim (fun _ => bot_le)
    fun k => ?_⟩
  refine le_trans (measure_mono ?_) ((measure_union_le _ _).trans (add_le_add
    (measure_union_le _ _) (measure_union_le _ _)))
  rintro X ⟨cp, cm, hT, hX⟩
  by_contra hc
  simp only [mem_union, not_or] at hc
  obtain ⟨⟨c1, c2⟩, c3, c4⟩ := hc
  rw [mem_ofPred_eq, not_le] at c1
  have hn := hg.pos k
  obtain ⟨q, r, hq, r0, hr, sh, p1, p2, sc⟩ := fit_shape (x := rows X) hn (g := g) A0 β0 b1 b2 e0 x1 x2 x3
    x4 c1.le (fun S h1 h2 q hq => by
      by_contra h; exact c2 ⟨S, h1, h2, q, hq, (not_le.1 h).le⟩)
    (fun S h1 h2 h3 q hq => by
      by_contra h; exact c3 ⟨S, h1, h2, h3, q, hq, (not_le.1 h).le⟩) hT
  have sc' : A - C * β ≤ absScore (X * single q) := by
    simpa only [absScore, single_inner] using sc
  have W : Access.W2 (Access.rowLaw (X * single q)) (upright ν) ≤ ENNReal.ofReal (δ / 2) := by
    by_contra h
    exact c4 ⟨single q, single_orth hq, by linarith, not_le.1 h⟩
  have lt : ENNReal.ofReal (δ / 2) < ENNReal.ofReal δ :=
    (ENNReal.ofReal_lt_ofReal_iff hδ).2 (by linarith)
  refine hX ⟨q, r, hq, r0, hr, fun S hS => (sh S hS).trans b5, p1.trans b3, p2.trans b3, ?_,
    by linarith, W.trans lt.le⟩
  have m := mean_small hν (X * single q) hδ (W.trans_lt lt)
  rw [middle, real_inner_smul_right, inner_sum]
  simpa only [single_inner] using m

end GaussianRounds

#print axioms GaussianRounds.centers_near
