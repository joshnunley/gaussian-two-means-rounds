import RoundWidth

/-! The final value of the optimal reciprocal price is `u² / A`. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal Topology Interval ENNReal

set_option linter.unusedSectionVars false

noncomputable section

namespace GaussianRounds

variable {R : ℝ → ℝ} {u : ℝ}

/-- Integral of the price up to a time. -/
def area (R : ℝ → ℝ) (x : ℝ) : ℝ := ∫ s in (0 : ℝ)..x, 1 / R s

section area
variable (h : Best u R) (hu : 0 < u)
include h hu

lemma inv_cont : ContinuousOn (fun s => 1 / R s) (Icc 0 1) :=
  continuousOn_const.div h.1.toCone.cont fun _ hs => ((best_last h hu).trans_le (best_low h hs)).ne'

lemma inv_mono {s t : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1) (hst : s ≤ t) :
    1 / R s ≤ 1 / R t :=
  one_div_le_one_div_of_le ((best_last h hu).trans_le (best_low h ht)) (h.1.toCone.anti hs ht hst)

lemma inv_int {x y : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) (hy : y ∈ Icc (0 : ℝ) 1) :
    IntervalIntegrable (fun s => 1 / R s) volume x y :=
  ((inv_cont h hu).mono (ordConnected_Icc.uIcc_subset hx hy)).intervalIntegrable

lemma area_sub {x y : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) (hy : y ∈ Icc (0 : ℝ) 1) :
    area R y - area R x = ∫ s in x..y, 1 / R s := by
  have := intervalIntegral.integral_add_adjacent_intervals
    (inv_int h hu (left_mem_Icc.2 zero_le_one) hx) (inv_int h hu hx hy)
  unfold area; linarith

lemma area_deriv {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) : HasDerivAt (area R) (1 / R t) t := by
  have c := (inv_cont h hu).mono Ioo_subset_Icc_self
  exact intervalIntegral.integral_hasDerivAt_right
    (inv_int h hu (left_mem_Icc.2 zero_le_one) (Ioo_subset_Icc_self ht))
    (c.stronglyMeasurableAtFilter isOpen_Ioo t ht) (c.continuousAt (isOpen_Ioo.mem_nhds ht))

/-- Mean price after `t`. -/
lemma area_rest {t : ℝ} (h0 : 0 ≤ t) (h1 : t < 1) :
    1 / R t ≤ (area R 1 - area R t) / (1 - t) ∧ (area R 1 - area R t) / (1 - t) ≤ 1 / R 1 := by
  have m1 := right_mem_Icc.2 (zero_le_one (α := ℝ))
  have mt : t ∈ Icc (0 : ℝ) 1 := ⟨h0, h1.le⟩
  have p : 0 < 1 - t := by linarith
  rw [area_sub h hu mt m1, le_div_iff₀ p, div_le_iff₀ p]
  have i := inv_int h hu mt m1
  have inn : ∀ s ∈ Icc t 1, s ∈ Icc (0 : ℝ) 1 := fun s hs => ⟨h0.trans hs.1, hs.2⟩
  constructor
  · have := intervalIntegral.integral_mono_on h1.le (f := fun _ => 1 / R t) (by simp) i
      fun s hs => inv_mono h hu mt (inn s hs) hs.1
    rw [intervalIntegral.integral_const, smul_eq_mul] at this; linarith
  · have := intervalIntegral.integral_mono_on h1.le i (g := fun _ => 1 / R 1) (by simp)
      fun s hs => inv_mono h hu (inn s hs) m1 hs.2
    rw [intervalIntegral.integral_const, smul_eq_mul] at this; linarith

/-- Load of the optimal price itself. -/
lemma load_self : ∫ s in (0 : ℝ)..1, R s * pace u R s = u ^ 2 * area R 1 := by
  rw [area, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun s hs => ?_
  rw [uIcc_of_le zero_le_one] at hs
  have : 0 < R s := (best_last h hu).trans_le (best_low h hs)
  simp only [pace]; field_simp

/-- Load of the price after a change of time. -/
lemma warp_low {t x : ℝ} (t0 : 0 < t) (t1 : t < 1) (x0 : 0 < x) (x1 : x < 1) :
    u ^ 2 * (2 * area R 1 - (t / x * area R x + (1 - t) / (1 - x) * (area R 1 - area R x))) ≤
      ∫ s in (0 : ℝ)..1, R (warp t x s) * pace u R s := by
  have m0 := left_mem_Icc.2 (zero_le_one (α := ℝ))
  have m1 := right_mem_Icc.2 (zero_le_one (α := ℝ))
  have c := inv_cont h hu
  have maps : MapsTo (warp t x) (Icc 0 1) (Icc 0 1) := fun s hs => warp_mem t0 t1 x0 x1 hs
  have cw : ContinuousOn (fun s => 1 / R (warp t x s)) (Icc 0 1) := c.comp warp_cont.continuousOn maps
  have cF : ContinuousOn (fun s => R (warp t x s)) (Icc 0 1) :=
    h.1.toCone.cont.comp warp_cont.continuousOn maps
  have iw : IntervalIntegrable (fun s => 1 / R (warp t x s)) volume 0 1 := by
    apply ContinuousOn.intervalIntegrable; rwa [uIcc_of_le zero_le_one]
  have ip : IntervalIntegrable (fun s => R (warp t x s) * pace u R s) volume 0 1 := by
    apply ContinuousOn.intervalIntegrable; rw [uIcc_of_le zero_le_one]; exact cF.mul (pace_cont h hu)
  have w := warp_int t0 t1 x0 x1 c
  have e : u ^ 2 * (2 * area R 1 - (t / x * area R x + (1 - t) / (1 - x) * (area R 1 - area R x))) =
      ∫ s in (0 : ℝ)..1, u ^ 2 * (2 * (1 / R s) - 1 / R (warp t x s)) := by
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_sub
      ((inv_int h hu m0 m1).const_mul 2) iw, intervalIntegral.integral_const_mul, w,
      area_sub h hu ⟨x0.le, x1.le⟩ m1]
    rfl
  rw [e]
  refine intervalIntegral.integral_mono_on zero_le_one
    ((((inv_int h hu m0 m1).const_mul 2).sub iw).const_mul _) ip fun s hs => ?_
  have p1 : 0 < R s := (best_last h hu).trans_le (best_low h hs)
  have p2 : 0 < R (warp t x s) := (best_last h hu).trans_le (best_low h (maps hs))
  have : R (warp t x s) * pace u R s - u ^ 2 * (2 * (1 / R s) - 1 / R (warp t x s)) =
      u ^ 2 * (R (warp t x s) - R s) ^ 2 / (R (warp t x s) * R s ^ 2) := by
    unfold pace; field_simp; ring
  have : 0 ≤ u ^ 2 * (R (warp t x s) - R s) ^ 2 / (R (warp t x s) * R s ^ 2) := by positivity
  linarith

end area

/-- Slopes along any sequence of steps. -/
lemma slope_lim {f : ℝ → ℝ} {f' t : ℝ} (hf : HasDerivAt f f' t) (h0 : f t = 0) {v : ℕ → ℝ}
    (hv : Tendsto v atTop (𝓝 0)) (hv' : ∀ n, v n ≠ 0) :
    Tendsto (fun n => (v n)⁻¹ * f (t + v n)) atTop (𝓝 f') := by
  have a := hasDerivAt_iff_tendsto_slope_zero.1 hf
  have b : Tendsto v atTop (𝓝[≠] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨hv, Eventually.of_forall fun n => hv' n⟩
  have c := a.comp b
  simpa only [Function.comp_def, h0, sub_zero, smul_eq_mul] using c

/-- **Condition for the best speed.** -/
theorem speed_test (h : Best u R) (hu : 0 < u) {q : ℕ} (hq : 1 ≤ q) {t δ : ℝ}
    (ht : t = 1 - 1 / 2 ^ q) (hl : Calm R t δ) :
    |value R - u ^ 2 * area R 1 / 2 + u ^ 2 * area R t -
      u ^ 2 * t * ((area R 1 - area R t) / (1 - t))| ≤ δ := by
  have Q0 : (0 : ℝ) < 1 / 2 ^ q := by positivity
  have Q1 : (1 : ℝ) / 2 ^ q ≤ 1 / 2 := by
    apply one_div_le_one_div_of_le two_pos
    calc (2 : ℝ) = 2 ^ 1 := (pow_one _).symm
      _ ≤ 2 ^ q := pow_le_pow_right₀ one_le_two hq
  have t0 : 0 < t := by linarith
  have t1 : t < 1 := by linarith
  have t1' : 0 < 1 - t := by linarith
  set A := value R - u ^ 2 * area R 1 / 2
  set ψ : ℝ → ℝ := fun x => (√(x / t) - 1) * A +
    u ^ 2 / 2 * (area R 1 - (t / x * area R x + (1 - t) / (1 - x) * (area R 1 - area R x)))
  set χ : ℝ → ℝ := fun x => √((1 - x) / (1 - t)) - √(x / t)
  have key : ∀ m k₁ : ℕ, q + 2 ≤ m → 0 < k₁ → k₁ < 2 ^ m →
      ψ ((k₁ : ℝ) / 2 ^ m) ≤ |χ ((k₁ : ℝ) / 2 ^ m)| * (δ * (1 - t)) := fun m k₁ hm h1 h1' => by
    have e := dyadic_node (q := q) (i := m) (by omega)
    have z : 0 < 2 ^ m - 2 ^ (m - q) := Nat.sub_pos_of_lt (Nat.pow_lt_pow_right (by norm_num) (by omega))
    have P0 : (0 : ℝ) < 2 ^ m := by positivity
    have a := speed_change h hu z (Nat.sub_lt (by positivity) (by positivity)) h1 h1' (t := t)
      (x := (k₁ : ℝ) / 2 ^ m) (by rw [e, ht]; field_simp) rfl hl
    have x0 : 0 < (k₁ : ℝ) / 2 ^ m := by have : (0 : ℝ) < k₁ := by exact_mod_cast h1
                                         positivity
    have x1 : (k₁ : ℝ) / 2 ^ m < 1 := by rw [div_lt_one P0]; exact_mod_cast h1'
    have b := warp_low h hu t0 t1 x0 x1
    rw [load_self h hu] at a
    simp only [ψ, χ, A]
    linarith
  -- derivatives at t
  have q1 : √(t / t) = 1 := by rw [div_self t0.ne', Real.sqrt_one]
  have q2 : √((1 - t) / (1 - t)) = 1 := by rw [div_self t1'.ne', Real.sqrt_one]
  have dt : HasDerivAt (fun x : ℝ => √(x / t)) (1 / t / (2 * √(t / t))) t :=
    ((hasDerivAt_id t).div_const t).sqrt (by simp [t0.ne'])
  have dt' : HasDerivAt (fun x : ℝ => √((1 - x) / (1 - t))) (-1 / (1 - t) / (2 * √((1 - t) / (1 - t)))) t :=
    (((hasDerivAt_id t).const_sub 1).div_const (1 - t)).sqrt (by simp [t1'.ne'])
  have dG := area_deriv h hu ⟨t0, t1⟩
  have p2 : HasDerivAt (fun x : ℝ => t / x) ((0 * t - t * 1) / t ^ 2) t :=
    (hasDerivAt_const t t).div (hasDerivAt_id t) t0.ne'
  have p3 : HasDerivAt (fun x : ℝ => (1 - t) / (1 - x))
      ((0 * (1 - t) - (1 - t) * (-1)) / (1 - t) ^ 2) t :=
    (hasDerivAt_const t (1 - t)).div ((hasDerivAt_id t).const_sub 1) t1'.ne'
  rw [q1] at dt
  rw [q2] at dt'
  have Rt : 0 < R t := (best_last h hu).trans_le (best_low h ⟨t0.le, t1.le⟩)
  have dψ : HasDerivAt ψ (1 / (2 * t) * (A + u ^ 2 * area R t -
      u ^ 2 * t * ((area R 1 - area R t) / (1 - t)))) t := by
    have p1 := ((dt.sub_const 1).mul_const A)
    have p4 := ((p2.mul dG).add (p3.mul (dG.const_sub (area R 1)))).const_sub (area R 1)
    have p5 := p1.add (p4.const_mul (u ^ 2 / 2))
    refine HasDerivAt.congr_deriv p5 ?_
    rw [div_self t0.ne', div_self t1'.ne']; field_simp; ring
  have dχ : HasDerivAt χ (-(1 / (2 * t * (1 - t)))) t := by
    refine HasDerivAt.congr_deriv (dt'.sub dt) ?_
    field_simp; ring
  have ψ0 : ψ t = 0 := by
    simp only [ψ]; rw [div_self t0.ne', div_self t1'.ne', Real.sqrt_one]; ring
  have χ0 : χ t = 0 := by simp only [χ]; rw [div_self t0.ne', div_self t1'.ne', sub_self]
  have v0 : Tendsto (fun n : ℕ => (1 : ℝ) / 2 ^ (n + q + 2)) atTop (𝓝 0) := by
    have a := (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num))
    have b := a.comp (tendsto_add_atTop_nat (q + 2))
    refine b.congr fun n => ?_
    simp only [Function.comp_def, one_div, inv_pow, add_assoc]
  have big : ∀ n : ℕ, 2 ^ (n + q + 2) = 2 ^ q * 2 ^ (n + 2) := fun n => by rw [← pow_add]; congr 1; omega
  have four : ∀ n : ℕ, 4 ≤ 2 ^ (n + 2) := fun n => by
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ (n + 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have up : ∀ n : ℕ, ψ (t + 1 / 2 ^ (n + q + 2)) ≤ |χ (t + 1 / 2 ^ (n + q + 2))| * (δ * (1 - t)) := by
    intro n
    have e := dyadic_node (q := q) (i := n + q + 2) (by omega)
    have e' : n + q + 2 - q = n + 2 := by omega
    rw [e'] at e
    have lt : 2 ^ (n + 2) < 2 ^ (n + q + 2) := Nat.pow_lt_pow_right (by norm_num) (by omega)
    have := key (n + q + 2) (2 ^ (n + q + 2) - 2 ^ (n + 2) + 1) (by omega) (by omega)
      (by have := four n; omega)
    have P0 : (0 : ℝ) < 2 ^ (n + q + 2) := by positivity
    have c : ((2 ^ (n + q + 2) - 2 ^ (n + 2) + 1 : ℕ) : ℝ) / 2 ^ (n + q + 2) =
        t + 1 / 2 ^ (n + q + 2) := by
      rw [Nat.cast_add, e, ht, Nat.cast_one, add_div, mul_div_cancel_right₀ _ P0.ne']
    rwa [c] at this
  have down : ∀ n : ℕ, ψ (t + -(1 / 2 ^ (n + q + 2))) ≤
      |χ (t + -(1 / 2 ^ (n + q + 2)))| * (δ * (1 - t)) := by
    intro n
    have e := dyadic_node (q := q) (i := n + q + 2) (by omega)
    have e' : n + q + 2 - q = n + 2 := by omega
    rw [e'] at e
    have lt : 2 * 2 ^ (n + 2) ≤ 2 ^ (n + q + 2) := by
      rw [← pow_succ']; exact Nat.pow_le_pow_right (by norm_num) (by omega)
    have f := four n
    have := key (n + q + 2) (2 ^ (n + q + 2) - 2 ^ (n + 2) - 1) (by omega) (by omega) (by omega)
    have P0 : (0 : ℝ) < 2 ^ (n + q + 2) := by positivity
    have c : ((2 ^ (n + q + 2) - 2 ^ (n + 2) - 1 : ℕ) : ℝ) / 2 ^ (n + q + 2) =
        t + -(1 / 2 ^ (n + q + 2)) := by
      rw [Nat.cast_sub (by omega), e, ht, Nat.cast_one, sub_div, mul_div_cancel_right₀ _ P0.ne']; ring
    rwa [c] at this
  have side : ∀ s : ℝ, (∀ n : ℕ, s ≠ 0 ∧ |s| = 1) → (∀ n : ℕ, ψ (t + s * (1 / 2 ^ (n + q + 2))) ≤
      |χ (t + s * (1 / 2 ^ (n + q + 2)))| * (δ * (1 - t))) →
      s * (1 / (2 * t) * (A + u ^ 2 * area R t - u ^ 2 * t * ((area R 1 - area R t) / (1 - t)))) ≤
        1 / (2 * t * (1 - t)) * (δ * (1 - t)) := by
    intro s hs hle
    have s0 := (hs 0).1
    have s1 := (hs 0).2
    have ss : s * s = 1 := by rw [← abs_mul_abs_self, s1, one_mul]
    have si : s⁻¹ = s := by field_simp; rw [pow_two, ss]
    have v1 : Tendsto (fun n : ℕ => s * ((1 : ℝ) / 2 ^ (n + q + 2))) atTop (𝓝 0) := by
      simpa using v0.const_mul s
    have ne : ∀ n : ℕ, s * ((1 : ℝ) / 2 ^ (n + q + 2)) ≠ 0 := fun n => mul_ne_zero s0 (by positivity)
    have l1 := (slope_lim dψ ψ0 v1 ne).const_mul s
    have l2 := ((slope_lim dχ χ0 v1 ne).abs).mul_const (δ * (1 - t))
    have e : |-(1 / (2 * t * (1 - t)))| = 1 / (2 * t * (1 - t)) := by
      rw [abs_neg, abs_of_pos (by positivity)]
    rw [e] at l2
    refine le_of_tendsto_of_tendsto' l1 l2 fun n => ?_
    have P0 : (0 : ℝ) < 2 ^ (n + q + 2) := by positivity
    rw [mul_inv, abs_mul, abs_mul, si, s1, one_mul, inv_div, div_one, abs_of_pos P0, ← mul_assoc,
      ← mul_assoc, ss, one_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hle n) P0.le
  have f1 := side 1 (fun _ => ⟨one_ne_zero, abs_one⟩) fun n => by simpa only [one_mul] using up n
  have f2 := side (-1) (fun _ => ⟨by norm_num, by norm_num⟩) fun n => by
    simpa only [neg_mul, one_mul] using down n
  have r : 1 / (2 * t * (1 - t)) * (δ * (1 - t)) = 1 / (2 * t) * δ := by field_simp
  rw [r] at f1 f2
  have pt : 0 < 1 / (2 * t) := by positivity
  rw [one_mul] at f1
  rw [neg_one_mul, ← mul_neg] at f2
  rw [abs_le]
  exact ⟨by linarith [le_of_mul_le_mul_left f2 pt], le_of_mul_le_mul_left f1 pt⟩

/-- **The final reciprocal price is `u² / A`.** -/
theorem final_price (h : Best u R) (hu : 0 < u) : best u = u ^ 2 / R 1 := by
  have c0 := best_last h hu
  have m1 := right_mem_Icc.2 (zero_le_one (α := ℝ))
  set t : ℕ → ℝ := fun n => 1 - 1 / 2 ^ (n + 1)
  have t1 : ∀ n, t n < 1 := fun n => by
    have : (0 : ℝ) < 1 / 2 ^ (n + 1) := by positivity
    simp only [t]; linarith
  have t0 : ∀ n, 0 ≤ t n := fun n => by
    have : (1 : ℝ) / 2 ^ (n + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]; exact one_le_pow₀ one_le_two
    simp only [t]; linarith
  have lt : Tendsto t atTop (𝓝 1) := by
    have a := (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num))
    have b := (a.comp (tendsto_add_atTop_nat 1)).const_sub 1
    rw [sub_zero] at b
    exact b.congr fun n => by simp only [Function.comp_def, one_div, inv_pow, t]
  have lt' : Tendsto t atTop (𝓝[Icc 0 1] 1) :=
    tendsto_nhdsWithin_iff.2 ⟨lt, Eventually.of_forall fun n => ⟨t0 n, (t1 n).le⟩⟩
  have li : Tendsto (fun n => 1 / R (t n)) atTop (𝓝 (1 / R 1)) :=
    ((inv_cont h hu) 1 m1).tendsto.comp lt'
  have lm : Tendsto (fun n => (area R 1 - area R (t n)) / (1 - t n)) atTop (𝓝 (1 / R 1)) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le li tendsto_const_nhds
      (fun n => (area_rest h hu (t0 n) (t1 n)).1) fun n => (area_rest h hu (t0 n) (t1 n)).2
  have la : Tendsto (fun n => area R (t n)) atTop (𝓝 (area R 1)) := by
    have a := (lm.mul (lt.const_sub 1)).const_sub (area R 1)
    rw [sub_self, mul_zero, sub_zero] at a
    refine a.congr fun n => ?_
    have : 1 - t n ≠ 0 := (sub_pos.2 (t1 n)).ne'
    field_simp; ring
  have lE := (((la.const_mul (u ^ 2)).const_add (value R - u ^ 2 * area R 1 / 2)).sub
    ((lt.const_mul (u ^ 2)).mul lm)).abs
  have z : |value R - u ^ 2 * area R 1 / 2 + u ^ 2 * area R 1 - u ^ 2 * 1 * (1 / R 1)| ≤ 0 := by
    refine le_of_forall_pos_le_add fun δ hδ => ?_
    obtain ⟨τ₀, τ0, -, H⟩ := last_small h hu hδ
    refine le_of_tendsto lE ?_
    filter_upwards [lt.eventually (lt_mem_nhds (show 1 - τ₀ < 1 by linarith))] with n hn
    rw [zero_add]
    exact speed_test h hu (q := n + 1) (by omega) rfl (H (t n) hn.le (t1 n))
  have z' := abs_nonpos_iff.1 z
  have b := best_total h hu
  have e : total u R = u ^ 2 / 2 * area R 1 + value R := rfl
  rw [← b, e]
  have : u ^ 2 / R 1 = u ^ 2 * 1 * (1 / R 1) := by ring
  rw [this]; linarith

/-- The gap of the limit law, half width. -/
theorem final_width (h : Best u R) (hu : 0 < u) : R 1 = u ^ 2 / best u := by
  have := best_last h hu
  rw [final_price h hu]; field_simp

end GaussianRounds

#print axioms GaussianRounds.final_width
