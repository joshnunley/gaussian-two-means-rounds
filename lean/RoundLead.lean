import RoundCellsLow

/-! The limit of the lower bound. Sums of the square root of the density of the reciprocal price, weighted
by the price at the start of each cell, approach an integral as the cells shrink. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal Topology

noncomputable section

namespace GaussianRounds

variable {R γ f : ℝ → ℝ} {u : ℝ}

lemma Wedge.sqrt (h : Wedge γ) : Wedge fun t => √(γ t) where
  mono _ hs _ ht hst := Real.sqrt_le_sqrt (h.mono hs ht hst)
  nonneg _ _ := Real.sqrt_nonneg _
  int := by
    refine ((intervalIntegrable_const (c := (1 : ℝ))).add h.int).mono_fun
      (Real.continuous_sqrt.comp_aestronglyMeasurable (intervalIntegrable_iff.1 h.int).aestronglyMeasurable) ?_
    rw [EventuallyLE, ae_restrict_iff' measurableSet_uIoc]
    filter_upwards [ioo_ae] with t ht ht'
    have p := h.nonneg t (ht ht')
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
      abs_of_nonneg (by linarith)]
    nlinarith [Real.sq_sqrt p, sq_nonneg (√(γ t) - 1)]

/-- The price times a density. -/
lemma Wedge.price (hf : Wedge f) (h : Rate R) (h1 : 0 < R 1) : Wedge fun t => 1 / R t * f t where
  mono s hs t ht hst := by
    have a := low_price h h1 (Ioo_subset_Icc_self hs)
    have b := low_price h h1 (Ioo_subset_Icc_self ht)
    exact mul_le_mul (one_div_le_one_div_of_le b.2 (h.toCone.anti (Ioo_subset_Icc_self hs)
      (Ioo_subset_Icc_self ht) hst)) (hf.mono hs ht hst) (hf.nonneg s hs) (one_div_pos.2 b.2).le
  nonneg t ht := mul_nonneg (one_div_pos.2 (low_price h h1 (Ioo_subset_Icc_self ht)).2).le
    (hf.nonneg t ht)
  int := by
    refine hf.int.continuousOn_mul ?_
    rw [uIcc_of_le zero_le_one]
    exact continuousOn_const.div h.toCone.cont fun t ht => (low_price h h1 ht).2.ne'

/-- Integral over consecutive grid intervals. -/
lemma grid_int (hf : Wedge f) {n m : ℕ} (hn : 0 < n) (hm : m ≤ n) :
    ∑ k ∈ Finset.range m, ∫ t in (k / n : ℝ)..((k + 1 : ℕ) / n : ℝ), f t =
      ∫ t in (0 : ℝ)..(m / n : ℝ), f t := by
  have n0 : (0 : ℝ) < n := by exact_mod_cast hn
  have e := intervalIntegral.sum_integral_adjacent_intervals (f := f) (μ := volume) (n := m)
    (a := fun k : ℕ => (k / n : ℝ)) fun k hk => hf.int_sub
      ⟨by positivity, (div_le_one n0).2 (by exact_mod_cast hk.le.trans hm)⟩
      ⟨by positivity, (div_le_one n0).2 (by exact_mod_cast (Nat.succ_le_of_lt hk).trans hm)⟩
  rw [e]; simp

lemma cell_int (hf : Wedge f) {n k : ℕ} (hn : 0 < n) (hk : k + 1 ≤ n) :
    (0 < k → 1 / n * f (k / n) ≤ ∫ t in (k / n : ℝ)..((k + 1 : ℕ) / n : ℝ), f t) ∧
      (k + 1 < n → ∫ t in (k / n : ℝ)..((k + 1 : ℕ) / n : ℝ), f t ≤ 1 / n * f ((k + 1 : ℕ) / n)) := by
  have n0 : (0 : ℝ) < n := by exact_mod_cast hn
  have m1 : ((k + 1 : ℕ) / n : ℝ) ≤ 1 := (div_le_one n0).2 (by exact_mod_cast hk)
  have m0 : (0 : ℝ) ≤ (k / n : ℝ) := by positivity
  have mm : (k / n : ℝ) ≤ ((k + 1 : ℕ) / n : ℝ) := by gcongr; omega
  have len : ((k + 1 : ℕ) / n : ℝ) - k / n = 1 / n := by push_cast; ring
  have i := hf.int_sub ⟨m0, mm.trans m1⟩ ⟨m0.trans mm, m1⟩
  constructor
  · intro k0
    have p : (0 : ℝ) < (k / n : ℝ) := by positivity
    rw [← len, ← smul_eq_mul, ← intervalIntegral.integral_const]
    refine intervalIntegral.integral_mono_on_of_le_Ioo mm (by simp) i fun t ht => ?_
    exact hf.mono ⟨p, (ht.1.trans ht.2).trans_le m1⟩ ⟨p.trans ht.1, ht.2.trans_le m1⟩ ht.1.le
  · intro k1
    have p : ((k + 1 : ℕ) / n : ℝ) < 1 := (div_lt_one n0).2 (by exact_mod_cast k1)
    rw [← len, ← smul_eq_mul, ← intervalIntegral.integral_const]
    refine intervalIntegral.integral_mono_on_of_le_Ioo mm i (by simp) fun t ht => ?_
    exact hf.mono ⟨m0.trans_lt ht.1, ht.2.trans p⟩ ⟨m0.trans_lt (ht.1.trans ht.2), p⟩ ht.2.le

lemma lower_grid (hf : Wedge f) {n m : ℕ} (hn : 0 < n) (hm : m ≤ n) :
    ∑ i ∈ Finset.Ico 1 m, 1 / (n : ℝ) * f (i / n) ≤ ∫ t in (0 : ℝ)..1, f t := by
  have n0 : (0 : ℝ) < n := by exact_mod_cast hn
  have mem : (m / n : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨by positivity, (div_le_one n0).2 (by exact_mod_cast hm)⟩
  have a : ∑ i ∈ Finset.Ico 1 m, 1 / (n : ℝ) * f (i / n) ≤
      ∑ k ∈ Finset.Ico 1 m, ∫ t in (k / n : ℝ)..((k + 1 : ℕ) / n : ℝ), f t :=
    Finset.sum_le_sum fun k hk => by
      obtain ⟨k1, k2⟩ := Finset.mem_Ico.1 hk
      exact (cell_int hf hn (by omega)).1 k1
  have b : ∑ k ∈ Finset.Ico 1 m, ∫ t in (k / n : ℝ)..((k + 1 : ℕ) / n : ℝ), f t ≤
      ∑ k ∈ Finset.range m, ∫ t in (k / n : ℝ)..((k + 1 : ℕ) / n : ℝ), f t := by
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun k hk => Finset.mem_range.2
      (Finset.mem_Ico.1 hk).2) fun k hk _ => hf.int_nonneg (by positivity) (by gcongr; omega) ?_
    exact (div_le_one n0).2 (by exact_mod_cast (Finset.mem_range.1 hk).trans_le hm)
  have c := intervalIntegral.integral_add_adjacent_intervals
    (hf.int_sub (left_mem_Icc.2 zero_le_one) mem) (hf.int_sub mem (right_mem_Icc.2 zero_le_one))
  have d := hf.int_nonneg mem.1 mem.2 le_rfl
  rw [grid_int hf hn hm] at b
  linarith

lemma upper_grid (hf : Wedge f) {n m : ℕ} (hn : 0 < n) (hm : m + 1 ≤ n) {s : ℝ} (hs : 0 ≤ s)
    (hsm : s ≤ m / n) :
    ∫ t in (0 : ℝ)..s, f t ≤ ∑ i ∈ Finset.Ico 1 (m + 1), 1 / (n : ℝ) * f (i / n) := by
  have n0 : (0 : ℝ) < n := by exact_mod_cast hn
  have mem : (m / n : ℝ) ∈ Icc (0 : ℝ) 1 :=
    ⟨by positivity, (div_le_one n0).2 (by exact_mod_cast (by omega : m ≤ n))⟩
  have ms : s ∈ Icc (0 : ℝ) 1 := ⟨hs, hsm.trans mem.2⟩
  have c := intervalIntegral.integral_add_adjacent_intervals
    (hf.int_sub (left_mem_Icc.2 zero_le_one) ms) (hf.int_sub ms mem)
  have d := hf.int_nonneg hs hsm mem.2
  have a : ∑ k ∈ Finset.range m, ∫ t in (k / n : ℝ)..((k + 1 : ℕ) / n : ℝ), f t ≤
      ∑ k ∈ Finset.range m, 1 / (n : ℝ) * f ((k + 1 : ℕ) / n) := Finset.sum_le_sum fun k hk => by
    have := Finset.mem_range.1 hk
    exact (cell_int hf hn (by omega)).2 (by omega)
  rw [grid_int hf hn (by omega)] at a
  have e : ∑ i ∈ Finset.Ico 1 (m + 1), 1 / (n : ℝ) * f (i / n) =
      ∑ k ∈ Finset.range m, 1 / (n : ℝ) * f ((k + 1 : ℕ) / n) := by
    rw [Finset.sum_Ico_eq_sum_range]
    exact Finset.sum_congr rfl fun k _ => by rw [add_comm 1 k]
  rw [e]; linarith

/-- **Sums over fine cells approach the integral.** -/
theorem lead_sum (h : Rate R) (h1 : 0 < R 1) (hγ : Wedge γ)
    (e : ∀ t ∈ Icc (0 : ℝ) 1, R t = tail (R 1) γ t) {η : ℝ} (hη : 0 < η) :
    ∃ τ > 0, ∀ n : ℕ, 0 < n → ∀ m : ℕ, m + 1 ≤ n → ∀ s : ℝ, 0 ≤ s → s ≤ m / n → ∀ P : Finset ℕ,
      (∀ i ≤ m, ((i : ℝ) - bef P i) / n < τ) → (∫ t in (0 : ℝ)..s, 1 / R t * √(γ t)) - η ≤
        1 / √n * ∑ i ∈ Finset.range (m + 1), 1 / rat R n (bef P i) *
          √(rat R n i - rat R n (i + 1)) := by
  have hg := hγ.sqrt
  have hf := hg.price h h1
  set B := ∫ t in (0 : ℝ)..1, √(γ t)
  have B0 : 0 ≤ B := hg.int_nonneg le_rfl zero_le_one le_rfl
  have kc : ContinuousOn (fun t => 1 / R t) (Icc 0 1) :=
    continuousOn_const.div h.toCone.cont fun t ht => (low_price h h1 ht).2.ne'
  obtain ⟨τ, hτ, close⟩ := Metric.uniformContinuousOn_iff.1
    (isCompact_Icc.uniformContinuousOn_of_continuous kc) (η / (B + 1)) (by positivity)
  refine ⟨τ, hτ, fun n hn m hm s hs hsm P hP => ?_⟩
  have n0 : (0 : ℝ) < n := by exact_mod_cast hn
  have q0 : 0 < √(n : ℝ) := Real.sqrt_pos.2 n0
  have term : ∀ i ∈ Finset.Ico 1 (m + 1), 1 / (n : ℝ) * (1 / R (i / n) * √(γ (i / n))) -
      η / (B + 1) * (1 / (n : ℝ) * √(γ (i / n))) ≤
        1 / √n * (1 / rat R n (bef P i) * √(rat R n i - rat R n (i + 1))) := fun i hi => by
    obtain ⟨i1, i2⟩ := Finset.mem_Ico.1 hi
    have hb := bef_le P i
    have ni : node n i = i / n := node_of_le (by omega)
    have nb : node n (bef P i) = bef P i / n := node_of_le (by omega)
    have a := close (node n i) (node_mem n i) (node n (bef P i)) (node_mem n _) (by
      rw [ni, nb, Real.dist_eq, ← sub_div, abs_of_nonneg (div_nonneg (sub_nonneg.2 (by
        exact_mod_cast hb)) n0.le)]
      exact hP i (by omega))
    rw [Real.dist_eq] at a
    have a' := (abs_lt.1 a).2
    have d : 1 / n * γ (i / n) ≤ rat R n i - rat R n (i + 1) := by
      have t := tail_sub hγ (b := R 1) (node_mem n i) (node_mem n (i + 1))
      rw [← e _ (node_mem n i), ← e _ (node_mem n (i + 1))] at t
      have c := (cell_int hγ hn (by omega : i + 1 ≤ n)).1 i1
      rw [← ni, ← node_of_le (by omega : i + 1 ≤ n)] at c
      rw [← ni]; unfold rat; linarith
    have g0 : 0 ≤ γ (i / n) := hγ.nonneg _ ⟨by positivity, (div_lt_one n0).2 (by
      exact_mod_cast (by omega : i < n))⟩
    have sq : 1 / √n * √(γ (i / n)) ≤ √(rat R n i - rat R n (i + 1)) := by
      refine Real.le_sqrt_of_sq_le (le_trans (le_of_eq ?_) d)
      rw [mul_pow, Real.sq_sqrt g0, div_pow, Real.sq_sqrt n0.le, one_pow]
    have qq : 1 / √(n : ℝ) * (1 / √n) = 1 / n := by
      rw [div_mul_div_comm, one_mul, Real.mul_self_sqrt n0.le]
    have k0 : 0 < 1 / rat R n (bef P i) := one_div_pos.2 (rat_pos h h1 n _).2
    have b1 : 1 / R (i / n) - η / (B + 1) ≤ 1 / rat R n (bef P i) := by
      rw [← ni]; unfold rat; linarith
    calc _ = (1 / R (i / n) - η / (B + 1)) * (1 / (n : ℝ) * √(γ (i / n))) := by ring
      _ ≤ 1 / rat R n (bef P i) * (1 / (n : ℝ) * √(γ (i / n))) :=
          mul_le_mul_of_nonneg_right b1 (by positivity)
      _ = 1 / √n * (1 / rat R n (bef P i) * (1 / √n * √(γ (i / n)))) := by rw [← qq]; ring
      _ ≤ _ := by gcongr
  have s1 : ∑ i ∈ Finset.Ico 1 (m + 1), 1 / (n : ℝ) * (1 / R (i / n) * √(γ (i / n))) -
      η / (B + 1) * ∑ i ∈ Finset.Ico 1 (m + 1), 1 / (n : ℝ) * √(γ (i / n)) ≤
      1 / √n * ∑ i ∈ Finset.Ico 1 (m + 1), 1 / rat R n (bef P i) *
        √(rat R n i - rat R n (i + 1)) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_le_sum term
  have s2 := upper_grid hf hn hm hs hsm
  have s3 := lower_grid hg hn hm
  beta_reduce at s2 s3
  have s4 : ∑ i ∈ Finset.Ico 1 (m + 1), 1 / rat R n (bef P i) * √(rat R n i - rat R n (i + 1)) ≤
      ∑ i ∈ Finset.range (m + 1), 1 / rat R n (bef P i) * √(rat R n i - rat R n (i + 1)) :=
    Finset.sum_le_sum_of_subset_of_nonneg (fun k hk => Finset.mem_range.2 (Finset.mem_Ico.1 hk).2)
      fun k _ _ => mul_nonneg (one_div_pos.2 (rat_pos h h1 n _).2).le (Real.sqrt_nonneg _)
  have s5 := mul_le_mul_of_nonneg_left s4 (one_div_pos.2 q0).le
  have s6 : η / (B + 1) * ∑ i ∈ Finset.Ico 1 (m + 1), 1 / (n : ℝ) * √(γ (i / n)) ≤ η := by
    calc _ ≤ η / (B + 1) * B := mul_le_mul_of_nonneg_left s3 (by positivity)
      _ ≤ η / (B + 1) * (B + 1) := by gcongr; linarith
      _ = η := by field_simp
  exact sub_le_iff_le_add.2 ((s2.trans (sub_le_iff_le_add.1 s1)).trans (add_le_add s5 s6))

/-- The constant of the leading loss, through the density of the reciprocal price. -/
def leading (u : ℝ) (R : ℝ → ℝ) : ℝ := u ^ 2 / 2 * (∫ t in (0 : ℝ)..1, √(-deriv R t) / R t) ^ 2

end GaussianRounds
