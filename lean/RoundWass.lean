import RoundShadow
import RoundWeak

/-! The projections on every near optimal direction are close in quadratic Wasserstein distance to
the limit law, with probability tending to one. -/

open MeasureTheory ProbabilityTheory Set Filter Matrix
open Projection.Law
open scoped NNReal Topology Interval ENNReal

noncomputable section

namespace GaussianRounds

open Access.Exposure

variable {u : ℝ} {n d : ℕ → ℕ}

/-- Empirical law of the entries of a column. -/
def colLaw {n : ℕ} (Y : Matrix (Fin n) (Fin 1) ℝ) : Measure ℝ := (Access.unif n).map fun i => Y i 0

section col
variable {n : ℕ} (hn : 0 < n) (Y : Matrix (Fin n) (Fin 1) ℝ)

lemma col_meas : Measurable fun i => Y i 0 := measurable_of_countable _

include hn in
lemma colLaw_prob : IsProbabilityMeasure (colLaw Y) := by
  have := Access.unif_prob hn
  exact Measure.isProbabilityMeasure_map (col_meas Y).aemeasurable

lemma colLaw_int {f : ℝ → ℝ} (hf : Measurable f) : ∫ x, f x ∂(colLaw Y) = meanOf f Y := by
  rw [colLaw, integral_map (col_meas Y).aemeasurable hf.aestronglyMeasurable, Access.integral_unif]
  rfl

include hn in
lemma colLaw_sq : Integrable (fun x => x ^ 2) (colLaw Y) := by
  have := Access.unif_prob hn
  rw [colLaw, integrable_map_measure (by fun_prop) (col_meas Y).aemeasurable]
  exact Integrable.of_finite

lemma colLaw_up : upright (colLaw Y) = Access.rowLaw Y := by
  have m : Measurable fun (x : ℝ) (_ : Fin 1) => x := by fun_prop
  rw [upright, colLaw, Measure.map_map m (col_meas Y), Access.rowLaw]
  congr 1
  funext i j
  rw [Subsingleton.elim j 0]; rfl

lemma colLaw_spill (T : ℝ) : spill T (colLaw Y) =
    (n : ℝ)⁻¹ * ∑ i ∈ Finset.univ.filter (fun i => T < Y i 0 ^ 2), Y i 0 ^ 2 := by
  have m : Measurable ({x : ℝ | T < x ^ 2}.indicator fun x => x ^ 2) :=
    (measurable_id.pow_const 2).indicator (spill_set T)
  rw [spill, colLaw_int Y m, meanOf, Finset.sum_filter]
  rfl

end col

/-- The operator bound fails with vanishing probability. -/
lemma op_fail (hg : Access.Growing n d u) (hu : 0 < u) :
    Tendsto (fun k => gmat (Fin (n k)) (Fin (d k))
      {X : Matrix (Fin (n k)) (Fin (d k)) ℝ | ¬ Op (opConst (2 * u ^ 2)) X}) atTop (𝓝 0) := by
  have big := tendsto_natCast_atTop_atTop (R := ℝ).comp (rows_large hg hu)
  have a := ENNReal.tendsto_ofReal (Real.tendsto_exp_neg_atTop_nhds_zero.comp big)
  rw [ENNReal.ofReal_zero] at a
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds a
    (Eventually.of_forall fun _ => bot_le) ?_
  filter_upwards [(ratio_sq hg).eventually (gt_mem_nhds (show u ^ 2 < 2 * u ^ 2 by
    nlinarith [sq_pos_of_pos hu]))] with k hk
  have hn : (0 : ℝ) < n k := by exact_mod_cast hg.pos k
  exact op_measure (by positivity) ((div_lt_iff₀ hn).1 hk).le

/-- A positive number below finitely many positive numbers. -/
lemma low_all {f : ℕ → ℝ} (h : ∀ j, 0 < f j) (J : ℕ) : ∃ ε > 0, ∀ j ≤ J, ε ≤ f j := by
  induction J with
  | zero => exact ⟨f 0, h 0, fun j hj => by rw [Nat.le_zero.1 hj]⟩
  | succ J ih =>
    obtain ⟨ε, e0, he⟩ := ih
    refine ⟨min ε (f (J + 1)), lt_min e0 (h _), fun j hj => ?_⟩
    rcases Nat.le_succ_iff.1 hj with q | q
    · exact (min_le_left _ _).trans (he j q)
    · rw [q]; exact min_le_right _ _

/-- Directions within `ε` of the optimum whose projections are farther than `δ` from `ν`. -/
def Stray (u ε : ℝ) (ν : Measure ℝ) (δ : ℝ) (n d : ℕ) : Set (Matrix (Fin n) (Fin d) ℝ) :=
  {X | ∃ q : Matrix (Fin d) (Fin 1) ℝ, qᵀ * q = 1 ∧ best u - ε ≤ absScore (X * q) ∧
    ENNReal.ofReal δ < Access.W2 (Access.rowLaw (X * q)) (upright ν)}

/-- **Convergence of the projections in Wasserstein distance**, uniformly over near optimal
directions. -/
theorem law_near (hP : PressureFormula) (hu : 0 < u) (hg : Access.Growing n d u) (hd : ∀ k, 1 ≤ d k)
    {ν : Measure ℝ} (hν : LimitLaw u ν) {δ : ℝ} (hδ : 0 < δ) : ∃ ε > 0,
    Tendsto (fun k => gmat (Fin (n k)) (Fin (d k)) (Stray u ε ν δ (n k) (d k))) atTop (𝓝 0) := by
  have := hν.prob
  set C := opConst (2 * u ^ 2)
  have C0 : 0 < C := by unfold C opConst; positivity
  choose ε ε0 ρ ρ0 esc using fun i : ℕ =>
    no_escape hP hu hg hd (show (0 : ℝ) < 1 / ((i : ℝ) + 1) by positivity)
  obtain ⟨e, he⟩ := exists_surjective_nat (ℚ × ℚ × ℕ)
  obtain ⟨J, hJ⟩ := few_tests hν.sq (fun i => C ^ 2 / ρ i) he hδ
  obtain ⟨ε₁, e1, gath⟩ := hν.gathers (1 / ((J : ℝ) + 1)) (by positivity)
  obtain ⟨ε₂, e2, le2⟩ := low_all ε0 J
  refine ⟨min ε₁ ε₂, lt_min e1 e2, ?_⟩
  have t1 := tendsto_finsetSum (Finset.range (J + 1)) fun j _ =>
    gath _ (probeOf_good (e j)).1 (probeOf_good (e j)).2.1 (probeOf_good (e j)).2.2 n d hg
  have t2 := tendsto_finsetSum (Finset.range (J + 1)) fun i _ => esc i
  have t3 := ((op_fail hg hu).add t1).add t2
  simp only [Finset.sum_const_zero, add_zero] at t3
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds t3 (fun _ => bot_le) fun k => ?_
  refine (measure_mono ?_).trans ((measure_union_le _ _).trans (add_le_add ((measure_union_le _ _).trans
    (add_le_add le_rfl (measure_biUnion_finset_le _ _))) (measure_biUnion_finset_le _ _)))
  rintro X ⟨q, hq, near, far⟩
  by_contra hX
  simp only [mem_union, mem_iUnion, not_or, not_exists] at hX
  obtain ⟨⟨x1, x2⟩, x3⟩ := hX
  have x1' : Op C X := not_not.1 x1
  have hn := hg.pos k
  have hn' : (0 : ℝ) < n k := by exact_mod_cast hn
  refine absurd far (not_lt.2 ?_)
  rw [← colLaw_up]
  refine hJ (colLaw (X * q)) (colLaw_prob hn _) (colLaw_sq hn _) (fun j hj => ?_) fun i hi => ?_
  · rw [colLaw_int _ (probeOf_good (e j)).1.short.cont.measurable]
    by_contra hc
    exact x2 j (Finset.mem_range.2 (by omega)) ⟨q, hq, by linarith [min_le_left ε₁ ε₂], not_le.1 hc⟩
  · rw [colLaw_spill]
    by_contra hc
    have hc' := not_le.1 hc
    set F := Finset.univ.filter fun r => C ^ 2 / ρ i < (X * q) r 0 ^ 2
    refine x3 i (Finset.mem_range.2 (by omega)) ⟨q, hq, by linarith [min_le_right ε₁ ε₂, le2 i hi], F, ?_, ?_⟩
    · have en := energy_le_op X hq x1'
      have a : (F.card : ℝ) * (C ^ 2 / ρ i) ≤ ∑ r, (X * q) r 0 ^ 2 := by
        rw [← nsmul_eq_mul, ← Finset.sum_const]
        refine (Finset.sum_le_sum fun r hr => (Finset.mem_filter.1 hr).2.le).trans ?_
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun r _ _ => sq_nonneg _
      have b := a.trans en
      have r0 := ρ0 i
      have c : (F.card : ℝ) * (C ^ 2 / ρ i) * (ρ i / C ^ 2) ≤ C ^ 2 * n k * (ρ i / C ^ 2) := by gcongr
      have d1 : (F.card : ℝ) * (C ^ 2 / ρ i) * (ρ i / C ^ 2) = F.card := by field_simp
      have d2 : C ^ 2 * n k * (ρ i / C ^ 2) = ρ i * n k := by field_simp
      rwa [d1, d2] at c
    · rw [inv_mul_eq_div, lt_div_iff₀ hn'] at hc'
      exact hc'.le

end GaussianRounds

#print axioms GaussianRounds.law_near
