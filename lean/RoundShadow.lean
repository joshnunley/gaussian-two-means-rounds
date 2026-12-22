import RoundHalf
import RoundLaw
import Mathlib.MeasureTheory.Measure.Support

/-! The limit law of the projections on near optimal directions: it has a density at most
`1 / √(2π)`, it is symmetric, and its support is exactly the set of points at distance at least
`u² / A` from zero. -/

open MeasureTheory ProbabilityTheory Set Filter Matrix
open scoped NNReal Topology Interval ENNReal

noncomputable section

namespace GaussianRounds

variable {R : ℝ → ℝ} {u : ℝ}

/-- The limit law of Theorem 2. The bound `dens` says that the law has a density at most `1 / √(2π)`,
see `LimitLaw.density`. By `gathers`, the averages of bounded Lipschitz functions over every near
optimal direction are close to the averages over the law, with probability tending to one. -/
structure LimitLaw (u : ℝ) (ν : Measure ℝ) : Prop where
  prob : IsProbabilityMeasure ν
  dens : ν ≤ ENNReal.ofReal (1 / √(2 * Real.pi)) • (volume : Measure ℝ)
  supp : ν.support = {x | u ^ 2 / best u ≤ |x|}
  even : ν.map (fun x => -x) = ν
  sq : Integrable (fun x => x ^ 2) ν
  gathers : ∀ η > 0, ∃ ε > 0, ∀ ψ : ℝ → ℝ, Lip 1 ψ → (∀ x, 0 ≤ ψ x) → (∀ x, ψ x ≤ 1) →
    Gathers u ε ψ (∫ x, ψ x ∂ν) η

theorem LimitLaw.density {ν : Measure ℝ} (h : LimitLaw u ν) :
    ∃ f : ℝ → ℝ≥0∞, Measurable f ∧ (∀ x, f x ≤ ENNReal.ofReal (1 / √(2 * Real.pi))) ∧
      ν = volume.withDensity f := by
  have := h.prob
  set C := ENNReal.ofReal (1 / √(2 * Real.pi))
  have hC : C ≠ ⊤ := ENNReal.ofReal_ne_top
  have sf : SigmaFinite (C • (volume : Measure ℝ)) := by
    have : C • (volume : Measure ℝ) = (C.toNNReal : ℝ≥0) • volume := by
      rw [← ENNReal.coe_toNNReal hC]; rfl
    rw [this]; infer_instance
  have ac : ν ≪ C • (volume : Measure ℝ) := Measure.absolutelyContinuous_of_le h.dens
  set g := ν.rnDeriv (C • (volume : Measure ℝ))
  have mg : Measurable g := Measure.measurable_rnDeriv _ _
  have g1 : g ≤ᵐ[C • (volume : Measure ℝ)] 1 := Measure.rnDeriv_le_one_of_le h.dens
  refine ⟨fun x => C * min (g x) 1, (mg.min measurable_const).const_mul C, fun x => ?_, ?_⟩
  · calc C * min (g x) 1 ≤ C * 1 := by gcongr; exact min_le_right _ _
      _ = C := mul_one C
  · have e : ν = (C • (volume : Measure ℝ)).withDensity fun x => min (g x) 1 := by
      have a := (Measure.withDensity_rnDeriv_eq ν (C • (volume : Measure ℝ)) ac).symm
      refine a.trans (withDensity_congr_ae ?_)
      filter_upwards [g1] with x hx
      exact (min_eq_left hx).symm
    have a : volume.withDensity (fun x => C * min (g x) 1) =
        C • volume.withDensity fun x => min (g x) 1 :=
      withDensity_smul C (mg.min measurable_const)
    rw [a, ← withDensity_smul_measure]
    exact e

lemma push_abs {c : ℝ} (hc : 0 ≤ c) (x : ℝ) : |push c x| = |x| + c := by
  unfold push sgn
  rcases le_or_gt 0 x with h | h
  · rw [if_pos h, mul_one, abs_of_nonneg h, abs_of_nonneg (by linarith)]
  · rw [if_neg (not_le.2 h), abs_of_neg h, abs_of_neg (by linarith)]; ring

lemma push_neg {x : ℝ} (c : ℝ) (hx : x ≠ 0) : push c (-x) = -push c x := by
  unfold push sgn
  rcases lt_or_gt_of_ne hx with h | h
  · rw [if_pos (by linarith), if_neg (by linarith)]; ring
  · rw [if_neg (by linarith), if_pos h.le]; ring

/-- Pushing away from zero does not raise a density bound. -/
lemma push_dens {κ : Measure ℝ} {C : ℝ≥0∞} (h : κ ≤ C • (volume : Measure ℝ)) {c : ℝ} (hc : 0 ≤ c) :
    κ.map (push c) ≤ C • (volume : Measure ℝ) := by
  refine Measure.le_iff.2 fun s hs => ?_
  rw [Measure.map_apply (push_meas c) hs]
  refine (h _).trans ?_
  rw [Measure.smul_apply, Measure.smul_apply, smul_eq_mul, smul_eq_mul]
  refine mul_le_mul_right ?_ C
  have sub : push c ⁻¹' s ⊆ (fun x => x + c) ⁻¹' (s ∩ Ici c) ∪ (fun x => x + -c) ⁻¹' (s ∩ Iio (-c)) := by
    intro x hx
    have hx' : push c x ∈ s := hx
    unfold push sgn at hx'
    rcases le_or_gt 0 x with p | p
    · rw [if_pos p, mul_one] at hx'
      exact Or.inl ⟨hx', by simpa using p⟩
    · rw [if_neg (not_le.2 p), mul_neg, mul_one] at hx'
      exact Or.inr ⟨hx', by simpa using p⟩
  refine (measure_mono sub).trans ((measure_union_le _ _).trans ?_)
  rw [measure_preimage_add_right, measure_preimage_add_right, ← measure_union ?_ (hs.inter measurableSet_Iio)]
  · exact measure_mono (union_subset inter_subset_left inter_subset_left)
  · refine disjoint_left.2 fun x h1 h2 => ?_
    have a : c ≤ x := h1.2
    have b : x < -c := h2.2
    linarith

/-- Pushing by `c` a law that charges every interval gives a law that charges exactly the
neighborhoods of points at distance at least `c` from zero. -/
lemma push_supp {κ : Measure ℝ} [IsProbabilityMeasure κ]
    (h : ∀ m r : ℝ, 0 < r → 0 < κ.real {x | |x - m| ≤ r}) {c : ℝ} (hc : 0 ≤ c) :
    (κ.map (push c)).support = {x | c ≤ |x|} := by
  ext x
  constructor
  · intro hx
    by_contra hn
    have hn' : |x| < c := not_le.1 hn
    refine (Measure.notMem_support_iff_exists.2 ⟨{y | |y| < c},
      (isOpen_lt continuous_abs continuous_const).mem_nhds hn', ?_⟩) hx
    rw [Measure.map_apply (push_meas c) (measurableSet_lt continuous_abs.measurable measurable_const)]
    have : push c ⁻¹' {y | |y| < c} = ∅ := by
      ext y
      simp only [mem_preimage, mem_ofPred_eq, mem_empty_iff_false, iff_false, not_lt]
      rw [push_abs hc]; linarith [abs_nonneg y]
    rw [this, measure_empty]
  · intro hx
    by_contra hn
    obtain ⟨U, hU, zero⟩ := Measure.notMem_support_iff_exists.1 hn
    obtain ⟨r, r0, hr⟩ := Metric.mem_nhds_iff.1 hU
    have hx' : c ≤ |x| := hx
    -- an interval on the right side of zero whose image is near `x`
    obtain ⟨m, hm⟩ : ∃ m : ℝ, ∀ y, |y - m| ≤ r / 4 → |push c y - x| < r := by
      rcases le_or_gt 0 x with p | p
      · rw [abs_of_nonneg p] at hx'
        refine ⟨x - c + r / 2, fun y hy => ?_⟩
        have q := abs_le.1 hy
        unfold push sgn
        rw [if_pos (by linarith [q.1]), abs_lt]
        constructor <;> linarith [q.1, q.2]
      · rw [abs_of_neg p] at hx'
        refine ⟨x + c - r / 2, fun y hy => ?_⟩
        have q := abs_le.1 hy
        unfold push sgn
        rw [if_neg (by linarith [q.2]), abs_lt]
        constructor <;> linarith [q.1, q.2]
    have pos := h m (r / 4) (by positivity)
    have sub : {y | |y - m| ≤ r / 4} ⊆ push c ⁻¹' Metric.ball x r := fun y hy => by
      rw [mem_preimage, Metric.mem_ball, Real.dist_eq]; exact hm y hy
    have z : (κ.map (push c)) (Metric.ball x r) = 0 := measure_mono_null hr zero
    rw [Measure.map_apply (push_meas c) measurableSet_ball] at z
    rw [measureReal_def, measure_mono_null sub z] at pos
    simp at pos

/-- The limit law, from the law before the push. -/
theorem Core.law {κ : Measure ℝ} (k : Core u R κ) (h : Best u R) (hu : 0 < u) :
    LimitLaw u (κ.map (push (R 1))) := by
  have := k.prob
  have c0 : 0 ≤ R 1 := (best_last h hu).le
  have mp := push_meas (R 1)
  have null : κ {0} = 0 := by
    have a := k.dens {0}
    rw [Measure.smul_apply, Real.volume_singleton, smul_zero] at a
    exact le_antisymm a bot_le
  have cr : crest = 1 / √(2 * Real.pi) := by simp only [crest, one_div]
  refine ⟨Measure.isProbabilityMeasure_map mp.aemeasurable, cr ▸ push_dens k.dens c0, ?_, ?_, ?_, ?_⟩
  · rw [push_supp k.charge c0, final_width h hu]
  · have mn : Measurable fun x : ℝ => -x := measurable_neg
    rw [Measure.map_map mn mp]
    have e : (fun x : ℝ => -x) ∘ push (R 1) =ᵐ[κ] push (R 1) ∘ fun x => -x := by
      have : ∀ᵐ x ∂κ, x ≠ 0 := by
        rw [ae_iff]; simpa using null
      filter_upwards [this] with x hx
      exact (push_neg (R 1) hx).symm
    rw [Measure.map_congr e, ← Measure.map_map mp mn, k.even]
  · rw [integrable_map_measure (by fun_prop) mp.aemeasurable]
    refine Integrable.mono' ((k.sq.const_mul 2).add (integrable_const (2 * R 1 ^ 2)))
      ((measurable_id.pow_const 2).comp mp).aestronglyMeasurable (Eventually.of_forall fun x => ?_)
    simp only [Function.comp_apply]
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs, push_abs c0]
    have := sq_nonneg (|x| - R 1)
    simp only [Pi.add_apply]
    nlinarith [sq_abs x]
  · intro η hη
    obtain ⟨ε, hε, H⟩ := k.gathers η hη
    refine ⟨ε, hε, fun ψ hψ h0 h1 => ?_⟩
    have := H ψ hψ h0 h1
    rwa [← integral_map mp.aemeasurable hψ.short.cont.measurable.aestronglyMeasurable] at this

/-- **The limit law exists and is unique**, from the pressure formula. -/
theorem limit_law (hP : PressureFormula) (hu : 0 < u) : ∃! ν, LimitLaw u ν := by
  obtain ⟨R, h, -⟩ := exists_best hu
  obtain ⟨κ, k⟩ := core_exists hP h hu
  refine ⟨κ.map (push (R 1)), k.law h hu, fun ν hν => ?_⟩
  have l := k.law h hu
  have := l.prob
  have := hν.prob
  refine law_unique fun ψ hψ h0 h1 => ?_
  have near : ∀ η > 0, |∫ x, ψ x ∂ν - ∫ x, ψ x ∂(κ.map (push (R 1)))| ≤ η := fun η hη => by
    obtain ⟨ε, hε, H⟩ := hν.gathers (η / 2) (by positivity)
    obtain ⟨ε', hε', H'⟩ := l.gathers (η / 2) (by positivity)
    exact (meet hP hu hε hε' (H ψ hψ h0 h1) (H' ψ hψ h0 h1)).trans (add_halves η).le
  have := le_of_forall_pos_le_add fun η hη => (near η hη).trans (zero_add η).ge
  exact sub_eq_zero.1 (abs_nonpos_iff.1 this)

end GaussianRounds

#print axioms GaussianRounds.LimitLaw.density
#print axioms GaussianRounds.limit_law
