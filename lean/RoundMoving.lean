import RoundLead
import RoundExist
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.Real.Pi.Bounds

/-! The optimal reciprocal price is not constant, so the constant of Theorem 3 is positive. A constant
price is compared to a price with a small slope. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal Topology

noncomputable section

namespace GaussianRounds

/-- First absolute moment of a standard Gaussian variable. -/
lemma abs_moment : ∫ x, |x| ∂(gau 1) = √(2 / Real.pi) := by
  have h : ∫ r in Ioi (0 : ℝ), r * Real.exp (-(1 / 2) * r ^ 2) = 1 := by
    have a := integral_mul_cexp_neg_mul_sq (b := (1 / 2 : ℂ)) (by norm_num)
    have e : ∀ r : ℝ, (r : ℂ) * Complex.exp (-(1 / 2 : ℂ) * (r : ℂ) ^ 2) =
        ((r * Real.exp (-(1 / 2) * r ^ 2) : ℝ) : ℂ) := by
      intro r; push_cast; rfl
    simp_rw [e] at a
    rw [integral_complex_ofReal] at a
    have b : ((∫ r in Ioi (0 : ℝ), r * Real.exp (-(1 / 2) * r ^ 2) : ℝ) : ℂ) = ((1 : ℝ) : ℂ) := by
      rw [a]; norm_num
    exact_mod_cast b
  unfold gau
  rw [integral_gaussianReal_eq_integral_smul one_ne_zero]
  have e : ∀ x : ℝ, gaussianPDFReal 0 1 x • |x| =
      (fun r : ℝ => (√(2 * Real.pi))⁻¹ * (r * Real.exp (-(1 / 2) * r ^ 2))) |x| := by
    intro x
    simp only [gaussianPDFReal, smul_eq_mul, sub_zero, NNReal.coe_one, mul_one, sq_abs]
    rw [show -x ^ 2 / 2 = -(1 / 2) * x ^ 2 by ring]; ring
  simp_rw [e]
  rw [integral_comp_abs (f := fun r : ℝ => (√(2 * Real.pi))⁻¹ * (r * Real.exp (-(1 / 2) * r ^ 2))),
    integral_const_mul, h, mul_one]
  have p := Real.pi_pos
  have s : 0 < √(2 * Real.pi) := Real.sqrt_pos.2 (by positivity)
  rw [eq_comm, Real.sqrt_eq_iff_mul_self_eq (by positivity) (by positivity)]
  have q := Real.mul_self_sqrt (by positivity : (0 : ℝ) ≤ 2 * Real.pi)
  field_simp
  nlinarith

/-- Second-order bound for the smoothed absolute value with a small slope. -/
lemma back_small : ∃ C, 0 ≤ C ∧ ∀ δ : ℝ, 0 < δ → δ ≤ 1 → back δ 1 (fun x => |x|) 0 ≤
    √(2 / Real.pi) + δ / 2 * (1 - 2 / Real.pi) + C * δ ^ 2 := by
  set a := √(2 / Real.pi) with ha
  have a0 : 0 ≤ a := Real.sqrt_nonneg _
  have a2 : a ^ 2 = 2 / Real.pi := Real.sq_sqrt (by positivity)
  have ma : Mild fun x : ℝ => |x| := lip_abs.short.mild
  have me : Mild fun x : ℝ => |x| ^ 3 * Real.exp |x| := by
    have := (ma.mul (ma.mul ma)).mul (lip_abs.short.exp 1)
    refine (congrArg Mild (funext fun x => ?_)).mp this
    rw [one_mul]; ring
  set C := ∫ x, |x| ^ 3 * Real.exp |x| ∂(gau 1) with hC
  have C0 : 0 ≤ C := integral_nonneg fun x => by positivity
  refine ⟨C, C0, fun δ hδ hδ1 => ?_⟩
  have pt : ∀ x : ℝ, Real.exp (δ * |x|) ≤
      1 + δ * |x| + δ ^ 2 / 2 * x ^ 2 + δ ^ 3 * (|x| ^ 3 * Real.exp |x|) := by
    intro x
    have y0 : 0 ≤ δ * |x| := by positivity
    have b := Complex.norm_exp_sub_sum_le_norm_mul_exp ((δ * |x| : ℝ) : ℂ) 3
    have s : ∑ m ∈ Finset.range 3, ((δ * |x| : ℝ) : ℂ) ^ m / (m.factorial : ℂ) =
        ((1 + δ * |x| + (δ * |x|) ^ 2 / 2 : ℝ) : ℂ) := by
      simp [Finset.sum_range_succ, Nat.factorial]
    rw [s, ← Complex.ofReal_exp, ← Complex.ofReal_sub, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg y0] at b
    have c := (le_abs_self _).trans b
    have d : Real.exp (δ * |x|) ≤ Real.exp |x| :=
      Real.exp_le_exp.2 (mul_le_of_le_one_left (abs_nonneg _) hδ1)
    have f : (δ * |x|) ^ 3 * Real.exp (δ * |x|) ≤ (δ * |x|) ^ 3 * Real.exp |x| := by gcongr
    have g : (δ * |x|) ^ 2 = δ ^ 2 * x ^ 2 := by rw [mul_pow, sq_abs]
    rw [g] at c
    nlinarith
  have i1 := ma.int 1
  have i2 := Mild.id.sq.int 1
  have i3 := me.int 1
  have var : ∫ x : ℝ, x ^ 2 ∂(gau 1) = 1 := by
    have := variance_fun_id_gaussianReal (μ := 0) (v := 1)
    rw [variance_eq_integral measurable_id'.aemeasurable] at this
    simpa [integral_id_gaussianReal] using this
  have mom : ∫ x, Real.exp (δ * |x|) ∂(gau 1) ≤ 1 + δ * a + δ ^ 2 / 2 + δ ^ 3 * C := by
    have j1 : Integrable (fun x : ℝ => 1 + δ * |x|) (gau 1) := (integrable_const 1).add (i1.const_mul δ)
    have j2 : Integrable (fun x : ℝ => 1 + δ * |x| + δ ^ 2 / 2 * x ^ 2) (gau 1) :=
      j1.add (i2.const_mul _)
    have j3 : Integrable (fun x : ℝ => 1 + δ * |x| + δ ^ 2 / 2 * x ^ 2 +
        δ ^ 3 * (|x| ^ 3 * Real.exp |x|)) (gau 1) := j2.add (i3.const_mul _)
    refine (integral_mono ((lip_abs.short.exp δ).int 1) j3 pt).trans (le_of_eq ?_)
    rw [integral_add j2 (i3.const_mul _), integral_add j1 (i2.const_mul _),
      integral_add (integrable_const 1) (i1.const_mul δ), integral_const_mul, integral_const_mul,
      integral_const_mul, var, abs_moment, integral_const]
    simp only [probReal_univ, one_smul, mul_one]
    ring
  set w := δ * a + δ ^ 2 / 2 * (1 - 2 / Real.pi) + C * δ ^ 3 with hw
  have w1 : δ * a ≤ w := by
    have : 2 / Real.pi ≤ 1 := (div_le_one Real.pi_pos).2 Real.two_le_pi
    have : 0 ≤ δ ^ 2 / 2 * (1 - 2 / Real.pi) := mul_nonneg (by positivity) (by linarith)
    have : 0 ≤ C * δ ^ 3 := by positivity
    linarith
  have w0 : 0 ≤ w := (by positivity : 0 ≤ δ * a).trans w1
  have up : 1 + δ * a + δ ^ 2 / 2 + δ ^ 3 * C ≤ Real.exp w := by
    refine le_trans ?_ (Real.quadratic_le_exp_of_nonneg w0)
    have b : (δ * a) ^ 2 ≤ w ^ 2 := by gcongr
    rw [mul_pow, a2] at b
    rw [hw] at b ⊢
    linarith
  have pos : 0 < ∫ x, Real.exp (δ * |x|) ∂(gau 1) := by
    have := heat_exp_pos lip_abs.short δ 1 0
    simpa [heat] using this
  have lg : Real.log (∫ x, Real.exp (δ * |x|) ∂(gau 1)) ≤ w :=
    (Real.log_le_iff_le_exp pos).2 (mom.trans up)
  unfold back
  rw [if_neg hδ.ne']
  simp only [heat, zero_add]
  calc _ ≤ δ⁻¹ * w := mul_le_mul_of_nonneg_left lg (by positivity)
    _ = _ := by rw [hw]; field_simp

/-- Linear prices. -/
lemma ramp_rate {c δ : ℝ} (hc : 0 < c) (hδ : 0 ≤ δ) : Rate fun t => c + δ * (1 - t) where
  conc := by
    refine ⟨convex_Icc 0 1, fun x _ y _ a b _ _ hab => le_of_eq ?_⟩
    simp only [smul_eq_mul]
    linear_combination (c + δ) * hab
  anti s _ t _ hst := by
    have := mul_le_mul_of_nonneg_left hst hδ
    simp only; linarith
  cont := by fun_prop
  last := by simp [hc.le]
  pos t ht := by have := mul_nonneg hδ (sub_nonneg.2 ht.2.le); linarith
  inv := by
    refine ContinuousOn.intervalIntegrable ?_
    refine continuousOn_const.div (by fun_prop) fun t ht => ?_
    rw [uIcc_of_le zero_le_one] at ht
    have := mul_nonneg hδ (sub_nonneg.2 ht.2)
    exact (by linarith : 0 < c + δ * (1 - t)).ne'

/-- Value of a linear price. -/
lemma ramp_value {c δ : ℝ} (hc : 0 < c) (hδ : 0 ≤ δ) :
    value (fun t => c + δ * (1 - t)) = back δ 1 (fun x => |x|) 0 + c / 2 := by
  have C := (ramp_rate hc hδ).toCone
  have lv : ∀ N : ℕ, 0 < N → level (fun t => c + δ * (1 - t)) N = back δ 1 (fun x => |x|) 0 + c / 2 := by
    intro N hN
    have n0 : (0 : ℝ) < N := by exact_mod_cast hN
    unfold level
    rw [run_merge lip_abs.short (a := δ) (b := 1 / N) N 0 fun i _ hi => ⟨?_, rfl⟩]
    · have : ((N : ℝ≥0) * (1 / N) : ℝ≥0) = 1 := by
        have : (N : ℝ≥0) ≠ 0 := by exact_mod_cast hN.ne'
        field_simp
      rw [this]
      simp only [sub_self, mul_zero, add_zero]
    · unfold slope
      rw [node_of_le (by omega), node_of_le (by omega)]
      push_cast; field_simp; ring
  refine le_antisymm (le_of_forall_pos_le_add fun ε hε => ?_) (lv 1 one_pos ▸ level_le_value C one_pos)
  obtain ⟨N, hN, h⟩ := value_near C hε
  rw [lv N hN] at h
  linarith

/-- **An optimal price is not constant.** -/
theorem not_flat {R : ℝ → ℝ} {u c : ℝ} (h : Best u R) (hu : 0 < u) (hc : 0 < c)
    (e : ∀ t ∈ Icc (0 : ℝ) 1, R t = c) : False := by
  set a := √(2 / Real.pi) with ha
  have flat : ∀ b : ℝ, 0 < b → total u (fun t => b + 0 * (1 - t)) = u ^ 2 / 2 * (1 / b) + a + b / 2 := by
    intro b hb
    unfold total
    rw [ramp_value hb le_rfl, back, if_pos rfl]
    have : heat 1 (fun x : ℝ => |x|) 0 = a := by simp only [heat, zero_add]; exact abs_moment
    rw [this]
    simp; ring
  have tR : total u R = u ^ 2 / 2 * (1 / c) + a + c / 2 := by
    rw [← flat c hc]
    unfold total
    rw [value_congr (ramp_rate hc le_rfl).toCone (β' := R) fun t ht => by rw [e t ht]; ring]
    congr 2
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [uIcc_of_le zero_le_one] at ht
    simp only; rw [e t ht]; ring
  have cu : c = u := by
    have b := h.2 _ (ramp_rate hu (le_refl (0 : ℝ)))
    rw [tR, flat u hu] at b
    have b1 : u ^ 2 / 2 * (1 / c) + c / 2 = u + (u - c) ^ 2 / (2 * c) := by field_simp; ring
    have b2 : u ^ 2 / 2 * (1 / u) + u / 2 = u := by field_simp; ring
    have b3 : (u - c) ^ 2 / (2 * c) ≤ 0 := by linarith
    have b4 : (u - c) ^ 2 = 0 := by
      refine le_antisymm ?_ (sq_nonneg _)
      by_contra b5
      exact absurd b3 (not_le.2 (div_pos (not_le.1 b5) (by positivity)))
    have := pow_eq_zero_iff (two_ne_zero) |>.1 b4
    linarith
  subst cu
  obtain ⟨C, C0, small⟩ := back_small
  -- the price with slope δ
  have cmp : ∀ δ : ℝ, 0 < δ → δ ≤ 1 → 0 ≤ (1 / 4 - 1 / Real.pi) + (C + 1 / c) * δ := by
    intro δ hδ hδ1
    have b := h.2 _ (ramp_rate hu hδ.le)
    rw [tR] at b
    unfold total at b
    rw [ramp_value hu hδ.le] at b
    have s := small δ hδ hδ1
    have int : ∫ t in (0 : ℝ)..1, 1 / (c + δ * (1 - t)) ≤ 1 / c - δ / (2 * c ^ 2) + δ ^ 2 / c ^ 3 := by
      have g : ∫ t in (0 : ℝ)..1, (1 / c - δ / c ^ 2 * (1 - t) + δ ^ 2 / c ^ 3) =
          1 / c - δ / (2 * c ^ 2) + δ ^ 2 / c ^ 3 := by
        rw [intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _) (by simp),
          intervalIntegral.integral_sub (by simp) (Continuous.intervalIntegrable (by fun_prop) _ _), intervalIntegral.integral_const_mul, intervalIntegral.integral_sub (by simp)
          (by simp), integral_id]
        simp only [intervalIntegral.integral_const, smul_eq_mul]
        field_simp; ring
      rw [← g]
      refine intervalIntegral.integral_mono_on zero_le_one (ramp_rate hu hδ.le).inv
        (Continuous.intervalIntegrable (by fun_prop) _ _)
        fun t ht => ?_
      have x0 : 0 ≤ δ * (1 - t) := mul_nonneg hδ.le (sub_nonneg.2 ht.2)
      have x1 : δ * (1 - t) ≤ δ := mul_le_of_le_one_right hδ.le (by linarith [ht.1])
      set x := δ * (1 - t)
      have : 1 / (c + x) ≤ 1 / c - x / c ^ 2 + x ^ 2 / c ^ 3 := by
        rw [div_le_iff₀ (by linarith)]
        have : (1 / c - x / c ^ 2 + x ^ 2 / c ^ 3) * (c + x) = 1 + x ^ 3 / c ^ 3 := by field_simp; ring
        rw [this]
        have : 0 ≤ x ^ 3 / c ^ 3 := by positivity
        linarith
      refine this.trans ?_
      have q : x ^ 2 / c ^ 3 ≤ δ ^ 2 / c ^ 3 := by gcongr
      have r : x / c ^ 2 = δ / c ^ 2 * (1 - t) := by simp only [x]; ring
      rw [r]; linarith
    have m := mul_le_mul_of_nonneg_left int (by positivity : 0 ≤ c ^ 2 / 2)
    have m1 : c ^ 2 / 2 * (1 / c - δ / (2 * c ^ 2) + δ ^ 2 / c ^ 3) =
        c ^ 2 / 2 * (1 / c) - δ / 4 + δ ^ 2 / (2 * c) := by field_simp; ring
    rw [m1] at m
    have f : 0 ≤ δ * ((1 / 4 - 1 / Real.pi) + (C + 1 / c) * δ) := by
      have f1 : δ ^ 2 / (2 * c) ≤ δ ^ 2 * (1 / c) := by
        rw [mul_one_div]; gcongr; linarith
      have f2 : δ / 2 * (1 - 2 / Real.pi) = δ / 2 - δ * (1 / Real.pi) := by ring
      nlinarith
    exact nonneg_of_mul_nonneg_right f hδ
  have neg : (1 / 4 : ℝ) - 1 / Real.pi < 0 :=
    sub_neg.2 (one_div_lt_one_div_of_lt Real.pi_pos (by linarith [Real.pi_lt_d2]))
  have lim : Tendsto (fun δ : ℝ => (1 / 4 - 1 / Real.pi) + (C + 1 / c) * δ) (𝓝[>] 0)
      (𝓝 ((1 / 4 - 1 / Real.pi) + (C + 1 / c) * 0)) :=
    tendsto_nhdsWithin_of_tendsto_nhds (Continuous.tendsto (by fun_prop) 0)
  rw [mul_zero, add_zero] at lim
  have e2 : ∀ᶠ δ : ℝ in 𝓝[>] 0, δ ≤ 1 :=
    (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id).eventually_le_const one_pos
  obtain ⟨δ, ⟨d1, d2⟩, d3⟩ := (((lim.eventually_lt_const neg).and e2).and self_mem_nhdsWithin).exists
  exact absurd (cmp δ d3 d2) (not_le.2 d1)

variable {R γ : ℝ → ℝ} {u : ℝ}

/-- **The leading integral is positive.** -/
theorem lead_pos (h : Best u R) (hu : 0 < u) (h1 : 0 < R 1) (hγ : Wedge γ)
    (e : ∀ t ∈ Icc (0 : ℝ) 1, R t = tail (R 1) γ t) :
    0 < ∫ t in (0 : ℝ)..1, 1 / R t * √(γ t) := by
  have hf := hγ.sqrt.price h.1 h1
  have ev : ∀ᵐ t ∂volume.restrict (Ioc (0 : ℝ) 1), t ∈ Ioo (0 : ℝ) 1 := by
    refine (ae_restrict_iff' measurableSet_Ioc).2 ?_
    filter_upwards [Measure.ae_ne volume (1 : ℝ)] with t ht hm
    exact ⟨hm.1, hm.2.lt_of_ne ht⟩
  have nn : 0 ≤ᵐ[volume.restrict (Ioc (0 : ℝ) 1)] fun t => 1 / R t * √(γ t) := by
    filter_upwards [ev] with t ht using hf.nonneg t ht
  have ge : 0 ≤ ∫ t in (0 : ℝ)..1, 1 / R t * √(γ t) := by
    rw [intervalIntegral.integral_of_le zero_le_one]; exact integral_nonneg_of_ae nn
  refine lt_of_le_of_ne ge fun z => ?_
  have a := (intervalIntegral.integral_eq_zero_iff_of_le_of_nonneg_ae zero_le_one nn hf.int).1 z.symm
  have g0 : ∀ᵐ t : ℝ, t ∈ Ioo (0 : ℝ) 1 → γ t = 0 := by
    have b := (ae_restrict_iff' measurableSet_Ioc).1 a
    filter_upwards [b] with t ht hm
    have c := ht (Ioo_subset_Ioc_self hm)
    have r := (low_price h.1 h1 (Ioo_subset_Icc_self hm)).2
    have s : √(γ t) = 0 := (mul_eq_zero.1 c).resolve_left (by positivity)
    exact (Real.sqrt_eq_zero (hγ.nonneg t hm)).1 s
  refine not_flat h hu h1 fun t ht => ?_
  rw [e t ht, tail]
  have : ∫ s in t..1, γ s = ∫ _ in t..1, (0 : ℝ) := by
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [g0, Measure.ae_ne volume (1 : ℝ)] with s hs hs1 hm
    rw [uIoc_of_le ht.2] at hm
    exact hs ⟨ht.1.trans_lt hm.1, hm.2.lt_of_ne hs1⟩
  rw [this]; simp

/-- The constant in terms of the derivative of the price. -/
theorem lead_eq (hγ : Wedge γ) (e : ∀ t ∈ Icc (0 : ℝ) 1, R t = tail (R 1) γ t) :
    leading u R = u ^ 2 / 2 * (∫ t in (0 : ℝ)..1, 1 / R t * √(γ t)) ^ 2 := by
  unfold leading
  congr 2
  refine intervalIntegral.integral_congr_ae ?_
  filter_upwards [hγ.int.ae_hasDerivAt_integral, Measure.ae_ne volume (1 : ℝ)] with t ht h1 hm
  rw [uIoc_of_le zero_le_one] at hm
  have ho : t ∈ Ioo (0 : ℝ) 1 := ⟨hm.1, hm.2.lt_of_ne h1⟩
  have a := ht (by rw [uIcc_of_le zero_le_one]; exact Ioo_subset_Icc_self ho) 1
    (by rw [uIcc_of_le zero_le_one]; exact right_mem_Icc.2 zero_le_one)
  have b : HasDerivAt (fun x => R 1 - ∫ s in (1 : ℝ)..x, γ s) (-γ t) t := a.const_sub (R 1)
  have c : R =ᶠ[𝓝 t] fun x => R 1 - ∫ s in (1 : ℝ)..x, γ s := by
    filter_upwards [Ioo_mem_nhds ho.1 ho.2] with x hx
    rw [e x (Ioo_subset_Icc_self hx), tail, intervalIntegral.integral_symm 1 x]; ring
  rw [(b.congr_of_eventuallyEq c).deriv, neg_neg]; ring

end GaussianRounds
