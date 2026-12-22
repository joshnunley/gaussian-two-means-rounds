import RoundWalk

/-! Two good controls on the same noise stay close. The larger and the smaller of the two paths
are again controlled paths, and together they collect at least the same reward. -/

open MeasureTheory ProbabilityTheory Set
open scoped NNReal

noncomputable section

namespace GaussianRounds

/-- Positive part. -/
abbrev up (x : ℝ) : ℝ := max x 0

lemma up_step (x h : ℝ) : ∃ s, 0 ≤ s ∧ s ≤ 1 ∧ up (x + h) - up x = s * h := by
  rcases eq_or_ne h 0 with rfl | hh
  · exact ⟨0, le_rfl, by norm_num, by simp⟩
  refine ⟨(up (x + h) - up x) / h, ?_, ?_, by field_simp⟩
  · rcases lt_or_gt_of_ne hh with h1 | h1
    · exact div_nonneg_of_nonpos (sub_nonpos.2 (max_le_max (by linarith) le_rfl)) h1.le
    · exact div_nonneg (sub_nonneg.2 (max_le_max (by linarith) le_rfl)) h1.le
  · rcases lt_or_gt_of_ne hh with h1 | h1
    · rw [div_le_one_of_neg h1]
      unfold up
      rcases max_cases (x + h) 0 with ⟨a, _⟩ | ⟨a, _⟩ <;>
      rcases max_cases x 0 with ⟨b, _⟩ | ⟨b, _⟩ <;> rw [a, b] <;> linarith
    · rw [div_le_one h1]
      unfold up
      rcases max_cases (x + h) 0 with ⟨a, _⟩ | ⟨a, _⟩ <;>
      rcases max_cases x 0 with ⟨b, _⟩ | ⟨b, _⟩ <;> rw [a, b] <;> linarith

namespace Walk
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} {N : ℕ} {d : ℕ → ℝ≥0}
  {W : Walk μ N d} {l : ℕ → ℝ} {w w' : ℕ → Ω → ℝ}

/-- Difference of two paths, which is known one step ahead. -/
def gap (l : ℕ → ℝ) (d : ℕ → ℝ≥0) (w w' : ℕ → Ω → ℝ) (k : ℕ) (ω : Ω) : ℝ :=
  ∑ i ∈ Finset.range k, l i * d i * (w i ω - w' i ω)

/-- The share of the control moved from one path to the other. -/
def swap (l : ℕ → ℝ) (d : ℕ → ℝ≥0) (w w' : ℕ → Ω → ℝ) (k : ℕ) (ω : Ω) : ℝ :=
  (up (gap l d w w' (k + 1) ω) - up (gap l d w w' k ω)) / (l k * d k)

omit mΩ in
lemma gap_succ (k : ℕ) (ω : Ω) : gap l d w w' (k + 1) ω =
    gap l d w w' k ω + l k * d k * (w k ω - w' k ω) := Finset.sum_range_succ _ _

lemma path_gap (y : ℝ) (k : ℕ) (ω : Ω) :
    W.path l y w k ω - W.path l y w' k ω = gap l d w w' k ω := by
  induction k with
  | zero => simp [path, gap]
  | succ k ih => rw [path_succ, path_succ, gap_succ, ← ih]; ring

omit mΩ in
/-- The moved share is a fraction of the difference of the controls. -/
lemma swap_eq (k : ℕ) (ω : Ω) : ∃ s, 0 ≤ s ∧ s ≤ 1 ∧
    swap l d w w' k ω = s * (w k ω - w' k ω) ∧
    l k * d k * swap l d w w' k ω = up (gap l d w w' (k + 1) ω) - up (gap l d w w' k ω) := by
  rcases eq_or_ne (l k * d k) 0 with h | h
  · refine ⟨0, le_rfl, by norm_num, ?_, ?_⟩
    · simp [swap, h]
    · rw [gap_succ, h]; simp
  · obtain ⟨s, h0, h1, hs⟩ := up_step (gap l d w w' k ω) (l k * d k * (w k ω - w' k ω))
    refine ⟨s, h0, h1, ?_, ?_⟩
    · rw [swap, gap_succ, hs, div_eq_iff h]; ring
    · rw [swap, mul_div_cancel₀ _ h]

lemma gap_meas (hw : W.Control w) (hw' : W.Control w') {k j : ℕ} (hk : k ≤ N) (hj : k ≤ j + 1) :
    Measurable[W.G j] (gap l d w w' k) := by
  unfold gap
  refine Finset.measurable_fun_sum _ fun i hi => ?_
  have hi' := Finset.mem_range.1 hi
  exact (((hw.meas i (by omega)).mono (W.mono (by omega)) le_rfl).sub
    ((hw'.meas i (by omega)).mono (W.mono (by omega)) le_rfl)).const_mul _

lemma swap_control (hw : W.Control w) (hw' : W.Control w') :
    W.Control (swap l d w w') := by
  obtain ⟨C, hC⟩ := hw.bdd
  obtain ⟨C', hC'⟩ := hw'.bdd
  refine ⟨fun k hk => ?_, C + C', fun k hk ω => ?_⟩
  · have h1 := gap_meas (l := l) hw hw' (by omega : k + 1 ≤ N) (le_refl (k + 1))
    have h2 := gap_meas (l := l) hw hw' (by omega : k ≤ N) (by omega : k ≤ k + 1)
    exact ((h1.max measurable_const).sub (h2.max measurable_const)).div_const _
  · obtain ⟨s, h0, h1, hs, _⟩ := swap_eq (d := d) (l := l) (w := w) (w' := w') k ω
    rw [hs, abs_mul, abs_of_nonneg h0]
    calc s * |w k ω - w' k ω| ≤ 1 * |w k ω - w' k ω| :=
          mul_le_mul_of_nonneg_right h1 (abs_nonneg _)
      _ ≤ _ := by rw [one_mul]; exact (abs_sub _ _).trans (add_le_add (hC k hk ω) (hC' k hk ω))

/-- Control of the larger path. -/
def high (l : ℕ → ℝ) (d : ℕ → ℝ≥0) (w w' : ℕ → Ω → ℝ) (k : ℕ) (ω : Ω) : ℝ :=
  w' k ω + swap l d w w' k ω

/-- Control of the smaller path. -/
def low (l : ℕ → ℝ) (d : ℕ → ℝ≥0) (w w' : ℕ → Ω → ℝ) (k : ℕ) (ω : Ω) : ℝ :=
  w k ω - swap l d w w' k ω

lemma high_control (hw : W.Control w) (hw' : W.Control w') :
    W.Control (high l d w w') := by
  have hs := swap_control (d := d) (l := l) hw hw'
  obtain ⟨C, hC⟩ := hs.bdd
  obtain ⟨C', hC'⟩ := hw'.bdd
  exact ⟨fun k hk => (hw'.meas k hk).add (hs.meas k hk), C' + C, fun k hk ω =>
    (abs_add_le _ _).trans (add_le_add (hC' k hk ω) (hC k hk ω))⟩

lemma low_control (hw : W.Control w) (hw' : W.Control w') :
    W.Control (low l d w w') := by
  have hs := swap_control (d := d) (l := l) hw hw'
  obtain ⟨C, hC⟩ := hs.bdd
  obtain ⟨C', hC'⟩ := hw.bdd
  exact ⟨fun k hk => (hw.meas k hk).sub (hs.meas k hk), C' + C, fun k hk ω =>
    (abs_sub _ _).trans (add_le_add (hC' k hk ω) (hC k hk ω))⟩

lemma path_high (y : ℝ) (k : ℕ) (ω : Ω) :
    W.path l y (high l d w w') k ω = max (W.path l y w k ω) (W.path l y w' k ω) := by
  have h : W.path l y (high l d w w') k ω = W.path l y w' k ω + up (gap l d w w' k ω) := by
    induction k with
    | zero => simp [path, gap, up]
    | succ k ih =>
      obtain ⟨s, _, _, _, hs⟩ := swap_eq (d := d) (w := w) (w' := w') k ω
      rw [path_succ, path_succ, ih, high, mul_add, hs]; ring
  rw [h, ← path_gap (W := W) y, up]
  rcases max_cases (W.path l y w k ω - W.path l y w' k ω) 0 with ⟨a, ha⟩ | ⟨a, ha⟩ <;> rw [a]
  · rw [max_eq_left (by linarith)]; ring
  · rw [max_eq_right (by linarith)]; ring

lemma path_low (y : ℝ) (k : ℕ) (ω : Ω) :
    W.path l y (low l d w w') k ω = min (W.path l y w k ω) (W.path l y w' k ω) := by
  have h : W.path l y (low l d w w') k ω = W.path l y w k ω - up (gap l d w w' k ω) := by
    induction k with
    | zero => simp [path, gap, up]
    | succ k ih =>
      obtain ⟨s, _, _, _, hs⟩ := swap_eq (d := d) (w := w) (w' := w') k ω
      rw [path_succ, path_succ, ih, low, mul_sub, hs]; ring
  rw [h, ← path_gap (W := W) y, up]
  rcases max_cases (W.path l y w k ω - W.path l y w' k ω) 0 with ⟨a, ha⟩ | ⟨a, ha⟩ <;> rw [a]
  · rw [min_eq_right (by linarith)]; ring
  · rw [min_eq_left (by linarith)]; ring

variable [IsProbabilityMeasure μ]

/-- Exchanging the paths does not lower the total reward. -/
theorem reward_swap (hl : ∀ k, 0 ≤ l k) (hw : W.Control w) (hw' : W.Control w') {f : ℝ → ℝ}
    (hf : Short f) (y : ℝ) : W.reward l f y w + W.reward l f y w' ≤
      W.reward l f y (high l d w w') + W.reward l f y (low l d w w') := by
  have hh := high_control (d := d) (l := l) hw hw'
  have hh' := low_control (d := d) (l := l) hw hw'
  have e1 : ∫ ω, f (W.path l y (high l d w w') N ω) ∂μ + ∫ ω, f (W.path l y (low l d w w') N ω) ∂μ =
      ∫ ω, f (W.path l y w N ω) ∂μ + ∫ ω, f (W.path l y w' N ω) ∂μ := by
    rw [← integral_add (short_int hf (path_memLp hh le_rfl)) (short_int hf (path_memLp hh' le_rfl)),
      ← integral_add (short_int hf (path_memLp hw le_rfl)) (short_int hf (path_memLp hw' le_rfl))]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)
    simp only [path_high, path_low]
    rcases le_total (W.path l y w N ω) (W.path l y w' N ω) with h | h
    · rw [max_eq_right h, min_eq_left h, add_comm]
    · rw [max_eq_left h, min_eq_right h]
  have e2 : ∀ i ∈ Finset.range N, l i * d i / 2 * ∫ ω, high l d w w' i ω ^ 2 ∂μ +
      l i * d i / 2 * ∫ ω, low l d w w' i ω ^ 2 ∂μ ≤
      l i * d i / 2 * ∫ ω, w i ω ^ 2 ∂μ + l i * d i / 2 * ∫ ω, w' i ω ^ 2 ∂μ := by
    intro i hi
    have hi' := Finset.mem_range.1 hi
    rw [← mul_add, ← mul_add]
    refine mul_le_mul_of_nonneg_left ?_ (by have := hl i; positivity)
    rw [← integral_add (control_memLp hh hi').integrable_sq (control_memLp hh' hi').integrable_sq,
      ← integral_add (control_memLp hw hi').integrable_sq (control_memLp hw' hi').integrable_sq]
    refine integral_mono
      ((control_memLp hh hi').integrable_sq.add (control_memLp hh' hi').integrable_sq)
      ((control_memLp hw hi').integrable_sq.add (control_memLp hw' hi').integrable_sq) fun ω => ?_
    obtain ⟨s, h0, h1, hs, _⟩ := swap_eq (l := l) (d := d) (w := w) (w' := w') i ω
    simp only [high, low, hs]
    nlinarith [mul_nonneg (mul_nonneg h0 (sub_nonneg.2 h1)) (sq_nonneg (w i ω - w' i ω))]
  have e3 := Finset.sum_le_sum e2
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib] at e3
  unfold reward
  linarith

/-- **Two good controls on the same noise have close endpoints.** -/
theorem twin (hl : ∀ k, 0 ≤ l k) (hw : W.Control w) (hw' : W.Control w') {f : ℝ → ℝ}
    (hf : Short f) (he : ∀ x, f (-x) = f x) (t : ℝ) :
    t * ∫ ω, |W.path l 0 w N ω - W.path l 0 w' N ω| ∂μ ≤
      2 * run l d f 0 N (t * ∑ i ∈ Finset.range N, l i * d i) +
        t ^ 2 * ∑ i ∈ Finset.range N, l i * d i - (W.reward l f 0 w + W.reward l f 0 w') := by
  have hh := high_control (d := d) (l := l) hw hw'
  have hh' := low_control (d := d) (l := l) hw hw'
  have h1 := tilt_le hh hl hf t
  have h2 := tilt_le hh' hl hf (-t)
  have h3 := reward_swap hl hw hw' hf 0
  rw [neg_mul, neg_mul, run_even he, neg_sq] at h2
  have e : ∫ ω, |W.path l 0 w N ω - W.path l 0 w' N ω| ∂μ =
      ∫ ω, W.path l 0 (high l d w w') N ω ∂μ - ∫ ω, W.path l 0 (low l d w w') N ω ∂μ := by
    rw [← integral_sub ((path_memLp hh le_rfl).integrable (by norm_num))
      ((path_memLp hh' le_rfl).integrable (by norm_num))]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)
    simp only [path_high, path_low]
    exact (max_sub_min_eq_abs' _ _).symm
  rw [e]
  linarith

end Walk
end GaussianRounds

#print axioms GaussianRounds.Walk.twin
