import RoundShadow
import RoundBrown
import RoundSolve

/-! Formula (10) of the paper: the limit law of Theorem 2 is the law of the end of a diffusion driven by
a Brownian motion, pushed away from zero by the last value of the price. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal Topology

noncomputable section

namespace GaussianRounds

variable {R γ : ℝ → ℝ} {u : ℝ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}
  {X : ℝ → Ω → ℝ}

/-- The value function starts at the value of the sign problem. -/
theorem front_value (h : Cone R) : front R 0 0 + R 1 / 2 = value R := by
  have a : Tendsto (fun T : ℕ => level R T) atTop (𝓝 (front R 0 0 + R 1 / 2)) := by
    have := (front_lim h (left_mem_Icc.2 (zero_le_one (α := ℝ))) 0).add_const (R 1 / 2)
    refine this.congr fun T => ?_
    rw [zero_mul, Nat.floor_zero, wave, Nat.sub_zero, level]
  refine le_antisymm (le_of_tendsto a ?_) (le_of_forall_pos_le_add fun ε hε => ?_)
  · filter_upwards [eventually_gt_atTop 0] with T hT using level_le_value h hT
  · obtain ⟨N, hN, M0, H⟩ := near_value h hε
    have b : Tendsto (fun M : ℕ => N * M) atTop atTop := tendsto_id.const_mul_atTop' hN
    have c := ge_of_tendsto (a.comp b) (b := value R - ε) (by
      filter_upwards [eventually_ge_atTop (max M0 1)] with M hM
      have M1 : 0 < M := lt_of_lt_of_le one_pos ((le_max_right _ _).trans hM)
      obtain ⟨S, hS, q⟩ := H M ((le_max_left _ _).trans hM) M1 (canon (N * M) (mesh (N * M)))
      exact q.trans (score_le_level h (Nat.mul_pos hN M1) _ hS))
    linarith

omit [MeasurableSpace Ω] in
lemma along_cont {ω : Ω} (h : Continuous (B · ω)) : Continuous (along B ω) :=
  h.comp continuous_real_toNNReal

/-- **The diffusion exists** for every Brownian motion and every price. -/
theorem diffuse_exists (h : Cone R) (hγ : Falls R γ) (hB : IsBrownianReal B P) :
    ∃ X : ℝ → Ω → ℝ, ∀ᵐ ω ∂P, Solves R γ (along B ω) (X · ω) := by
  classical
  refine ⟨fun t ω => if q : ∃ x, Solves R γ (along B ω) x then q.choose t else 0, ?_⟩
  filter_upwards [hB.cont] with ω hω
  have q : ∃ x, Solves R γ (along B ω) x := solve h hγ (along_cont hω).continuousOn
  simp only [q, dif_pos]
  exact q.choose_spec

/-- Time-stepped paths of guided feedbacks converge to the end of the diffusion. -/
lemma diffuse_lim (h : Cone R) (hγ : Falls R γ) (hB : IsBrownianReal B P)
    (hX : ∀ᵐ ω ∂P, Solves R γ (along B ω) (X · ω)) {K M : ℕ → ℕ} {p : ℕ → ℕ → ℝ → ℝ}
    (hK : ∀ j, j ≤ K j) (hM : ∀ j, 0 < M j) (hp : ∀ j k x, |p j k x| ≤ 1)
    (gd : ∀ j : ℕ, Guided R (K j) (M j) (1 / (j + 1)) (p j)) : ∀ᵐ ω ∂P,
      Tendsto (fun j => trace (fun i => slope R (K j) (i / M j)) (mesh (K j * M j)) (p j)
        (jumps (along B ω) (K j * M j)) (K j * M j)) atTop (𝓝 (X 1 ω)) := by
  filter_upwards [hX, hB.toIsPreBrownianReal.eval_zero_ae_eq_zero] with ω hω h0
  have b0 : along B ω 0 = 0 := by rw [along, Real.toNNReal_zero]; exact h0
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨K0, -, η, hη, H⟩ := trace_end h hγ hω b0 (half_pos hε)
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hη
  refine ⟨max K0 n, fun j hj => ?_⟩
  have j1 : K0 ≤ j := (le_max_left _ _).trans hj
  have j2 : n ≤ j := (le_max_right _ _).trans hj
  have small : (1 : ℝ) / (j + 1) ≤ η := by
    refine le_trans ?_ hn.le
    gcongr
  rw [Real.dist_eq]
  exact (H (K j) (j1.trans (hK j)) (M j) (hM j) (p j) (hp j) ((gd j).mono small)).trans_lt
    (half_lt_self hε)

/-- The end of the diffusion has the law before the push. -/
theorem Core.diffuse {κ : Measure ℝ} (k : Core u R κ) (h : Cone R) (hγ : Falls R γ)
    (hB : IsBrownianReal B P) (hX : ∀ᵐ ω ∂P, Solves R γ (along B ω) (X · ω)) :
    AEMeasurable (X 1) P ∧ P.map (X 1) = κ := by
  have := k.prob
  have pr : IsProbabilityMeasure P :=
    hB.toIsPreBrownianReal.isGaussianProcess.isProbabilityMeasure
  obtain ⟨K, M, p, U, hU, hj, lim⟩ := k.paths
  set T : ℕ → Ω → ℝ := fun j ω => trace (fun i => slope R (K j) (i / M j)) (mesh (K j * M j)) (p j)
    (jumps (along B ω) (K j * M j)) (K j * M j) with hT
  have conv : ∀ᵐ ω ∂P, Tendsto (fun j => T j ω) atTop (𝓝 (X 1 ω)) :=
    diffuse_lim h hγ hB hX (fun j => (hj j).1) (fun j => (hj j).2.2.1) (fun j => (hj j).2.2.2.2.1)
      fun j => (hj j).2.2.2.2.2
  have law := fun j => trace_law (l := fun i => slope R (K j) (i / M j)) hB.toIsPreBrownianReal
    (fun i => ((hj j).2.2.2.1 i).measurable)
    (Nat.mul_pos (by have := (hj j).2.1; omega) (hj j).2.2.1 : 0 < K j * M j) _ le_rfl
  have mX : AEMeasurable (X 1) P := aemeasurable_of_tendsto_metrizable_ae atTop (fun j => (law j).1) conv
  refine ⟨mX, ?_⟩
  have := Measure.isProbabilityMeasure_map mX
  refine law_unique fun ψ hψ h0 h1 => ?_
  have cψ : Continuous ψ := hψ.short.cont
  have bd : ∀ x, |ψ x| ≤ 1 := fun x => by rw [abs_of_nonneg (h0 x)]; exact h1 x
  have a := lim ψ cψ 1 bd
  have e : ∀ j, ∫ x, ψ x ∂(trail (fun i => slope R (K j) (i / M j)) (mesh (K j * M j)) (p j)
      (K j * M j)) = ∫ ω, ψ (T j ω) ∂P := fun j => by
    rw [← (law j).2, integral_map (law j).1 cψ.measurable.aestronglyMeasurable]
  simp only [e] at a
  have b : Tendsto (fun j => ∫ ω, ψ (T j ω) ∂P) atTop (𝓝 (∫ ω, ψ (X 1 ω) ∂P)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => 1)
      (fun j => (cψ.measurable.comp_aemeasurable (law j).1).aestronglyMeasurable)
      (integrable_const _) (fun j => Eventually.of_forall fun ω => bd _) ?_
    filter_upwards [conv] with ω hω using (cψ.tendsto _).comp hω
  rw [integral_map mX cψ.measurable.aestronglyMeasurable]
  exact tendsto_nhds_unique (b.mono_left hU) a

/-- The predictor of formula (10): the integral of `γ s * b s` plus the last value of the price times
the last sign, where `b s` is the slope of the value function along the diffusion. -/
def guess (R γ : ℝ → ℝ) (x : ℝ → ℝ) : ℝ :=
  R 1 * sgn (x 1) + ∫ s in (0 : ℝ)..1, γ s * drift R s (x s)

/-- **Formula (10).** Let `R` be the optimal price and let `γ` be the rate at which it falls. For every
Brownian motion `B` and every solution `X` of `X t = B t + ∫ s in 0..t, γ s * v_x (s, X s)`, the sum of
`B 1` and the predictor is `X 1` pushed away from zero by `R 1`, and its law is the limit law. -/
theorem diffuse_law (hP : PressureFormula) (hu : 0 < u) (h : Best u R) (hγ : Falls R γ)
    (hB : IsBrownianReal B P) (hX : ∀ᵐ ω ∂P, Solves R γ (along B ω) (X · ω)) :
    (∀ᵐ ω ∂P, B 1 ω + guess R γ (X · ω) = X 1 ω + R 1 * sgn (X 1 ω)) ∧
      LimitLaw u (P.map fun ω => B 1 ω + guess R γ (X · ω)) := by
  have eq : ∀ᵐ ω ∂P, B 1 ω + guess R γ (X · ω) = X 1 ω + R 1 * sgn (X 1 ω) := by
    filter_upwards [hX] with ω hω
    have a := hω.eq 1 (right_mem_Icc.2 zero_le_one)
    rw [along, Real.toNNReal_one] at a
    rw [guess]
    linarith
  refine ⟨eq, ?_⟩
  obtain ⟨κ, k⟩ := core_exists hP h hu
  obtain ⟨mX, e⟩ := k.diffuse h.1.toCone hγ hB hX
  have l := k.law h hu
  rw [← e, AEMeasurable.map_map_of_aemeasurable (push_meas _).aemeasurable mX] at l
  rw [Measure.map_congr eq]
  exact l

end GaussianRounds

#print axioms GaussianRounds.front_value
#print axioms GaussianRounds.diffuse_exists
#print axioms GaussianRounds.diffuse_law
