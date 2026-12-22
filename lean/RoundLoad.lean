import RoundEscort

/-! The load of a nearly optimal sign at any continuous decreasing price converges to the integral of
that price against the rate of the constraint. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal Topology Interval ENNReal

set_option linter.unusedSectionVars false

noncomputable section

namespace GaussianRounds

variable {R F : ℝ → ℝ} {u : ℝ}

/-- Sums over blocks of a decreasing sequence against an increasing one. -/
lemma blocks {f G : ℕ → ℝ} {n : ℕ} (hf : ∀ j < n, f (j + 1) ≤ f j) (hG : Monotone G) (b : ℕ) :
    ∀ m, m * b ≤ n →
      ∑ a ∈ Finset.range m, (f (a * b) - f ((a + 1) * b)) * G (a * b) ≤
        ∑ j ∈ Finset.range (m * b), (f j - f (j + 1)) * G j ∧
      ∑ j ∈ Finset.range (m * b), (f j - f (j + 1)) * G j ≤
        ∑ a ∈ Finset.range m, (f (a * b) - f ((a + 1) * b)) * G ((a + 1) * b) := by
  intro m
  induction m with
  | zero => intro _; simp
  | succ m ih =>
    intro hm
    have h1 : m * b ≤ (m + 1) * b := Nat.mul_le_mul_right b m.le_succ
    obtain ⟨i1, i2⟩ := ih (h1.trans hm)
    have t := Finset.sum_Ico_sub f h1
    have t' : f (m * b) - f ((m + 1) * b) = ∑ i ∈ Finset.Ico (m * b) ((m + 1) * b), (f i - f (i + 1)) := by
      rw [← neg_inj, neg_sub, ← t, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [Finset.sum_range_succ, Finset.sum_range_succ, ← Finset.sum_range_add_sum_Ico _ h1, t',
      Finset.sum_mul, Finset.sum_mul]
    constructor
    · refine add_le_add i1 (Finset.sum_le_sum fun i hi => ?_)
      obtain ⟨j1, j2⟩ := Finset.mem_Ico.1 hi
      exact mul_le_mul_of_nonneg_left (hG j1) (sub_nonneg.2 (hf i (by omega)))
    · refine add_le_add i2 (Finset.sum_le_sum fun i hi => ?_)
      obtain ⟨j1, j2⟩ := Finset.mem_Ico.1 hi
      exact mul_le_mul_of_nonneg_left (hG j2.le) (sub_nonneg.2 (hf i (by omega)))

lemma abel_steps (f P : ℕ → ℝ) (m : ℕ) : ∑ a ∈ Finset.range m, (f a - f (a + 1)) * P (a + 1) + f m * P m =
    ∑ a ∈ Finset.range m, f a * (P (a + 1) - P a) + f 0 * P 0 := by
  induction m with
  | zero => simp
  | succ m ih => rw [Finset.sum_range_succ, Finset.sum_range_succ]; linarith

lemma abel_down (f P : ℕ → ℝ) (m : ℕ) : ∑ a ∈ Finset.range m, (f a - f (a + 1)) * P a + f m * P m =
    ∑ a ∈ Finset.range m, f (a + 1) * (P (a + 1) - P a) + f 0 * P 0 := by
  induction m with
  | zero => simp
  | succ m ih => rw [Finset.sum_range_succ, Finset.sum_range_succ]; linarith

/-- Rate of the constraint. -/
def pace (u : ℝ) (R : ℝ → ℝ) (s : ℝ) : ℝ := u ^ 2 / R s ^ 2

lemma best_low (h : Best u R) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) : R 1 ≤ R s :=
  h.1.toCone.anti hs (right_mem_Icc.2 zero_le_one) hs.2

lemma pace_cont (h : Best u R) (hu : 0 < u) : ContinuousOn (pace u R) (Icc 0 1) :=
  continuousOn_const.div (h.1.toCone.cont.pow 2) fun _ hs =>
    (pow_pos ((best_last h hu).trans_le (best_low h hs)) 2).ne'

lemma pace_le (h : Best u R) (hu : 0 < u) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    pace u R s ≤ u ^ 2 / R 1 ^ 2 := by
  have := best_last h hu
  have := best_low h hs
  unfold pace; gcongr

lemma pace_nonneg (s : ℝ) : 0 ≤ pace u R s := by unfold pace; positivity

/-- Predictions of a nearly optimal sign at all times of a dyadic grid. -/
lemma gam_all (h : Best u R) (hu : 0 < u) (p : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ e > 0, ∃ i₀ ≥ p, ∀ i ≥ i₀, ∃ M₀ : ℕ, ∀ M ≥ M₀, 0 < M →
      ∀ {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
        (W : Walk μ (2 ^ i * M) (mesh (2 ^ i * M))) (S : Ω → ℝ), W.Sign S →
        value R - W.score R S ≤ e → ∀ a ≤ 2 ^ p,
          |W.Gam S (a * (2 ^ (i - p) * M)) - pay u R ((a : ℝ) / 2 ^ p)| ≤ ε := by
  have P0 : (0 : ℝ) < 2 ^ p := by positivity
  have key : ∀ m ≤ 2 ^ p, ∃ e > 0, ∃ i₀ ≥ p, ∀ i ≥ i₀, ∃ M₀ : ℕ, ∀ M ≥ M₀, 0 < M →
      ∀ {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
        (W : Walk μ (2 ^ i * M) (mesh (2 ^ i * M))) (S : Ω → ℝ), W.Sign S →
        value R - W.score R S ≤ e → ∀ a < m,
          |W.Gam S (a * (2 ^ (i - p) * M)) - pay u R ((a : ℝ) / 2 ^ p)| ≤ ε := by
    intro m
    induction m with
    | zero => exact fun _ => ⟨1, one_pos, p, le_rfl, fun i _ => ⟨0, fun M _ _ {Ω} _ {μ} _ W S _ _ a ha =>
        absurd ha (Nat.not_lt_zero a)⟩⟩
    | succ m ih =>
      intro hm
      obtain ⟨e₁, he₁, i₁, hp, h₁⟩ := ih (by omega)
      have m1 : (m : ℝ) / 2 ^ p < 1 := by
        rw [div_lt_one P0]; exact_mod_cast (by omega : m < 2 ^ p)
      obtain ⟨e₂, he₂, i₂, h₂⟩ := gam_near h hu (t := (m : ℝ) / 2 ^ p) (by positivity) m1 hε
      refine ⟨min e₁ e₂, lt_min he₁ he₂, max i₁ i₂, hp.trans (le_max_left _ _), fun i hi => ?_⟩
      obtain ⟨M₁, k₁⟩ := h₁ i ((le_max_left _ _).trans hi)
      have pi : p ≤ i := hp.trans ((le_max_left _ _).trans hi)
      obtain ⟨M₂, k₂⟩ := h₂ i ((le_max_right _ _).trans hi) (m * 2 ^ (i - p)) (by
        have : (2 : ℝ) ^ i = 2 ^ p * 2 ^ (i - p) := by rw [← pow_add, Nat.add_sub_cancel' pi]
        push_cast; rw [this]; field_simp)
      refine ⟨max M₁ M₂, fun M hM hM0 {Ω} _ {μ} _ W S hS hv a ha => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 ha with q | q
      · exact k₁ M ((le_max_left _ _).trans hM) hM0 W S hS (hv.trans (min_le_left _ _)) a q
      · have := k₂ M ((le_max_right _ _).trans hM) hM0 W S hS (hv.trans (min_le_right _ _))
        rwa [q, ← mul_assoc]
  obtain ⟨e, he, i₀, hp, H⟩ := key (2 ^ p) le_rfl
  refine ⟨e, he, i₀, hp, fun i hi => ?_⟩
  obtain ⟨M₀, k⟩ := H i hi
  refine ⟨M₀, fun M hM hM0 {Ω} _ {μ} _ W S hS hv a ha => ?_⟩
  rcases ha.lt_or_eq with q | q
  · exact k M hM hM0 W S hS hv a q
  · have e1 : a * (2 ^ (i - p) * M) = 2 ^ i * M := by
      rw [q, ← mul_assoc, ← pow_add, Nat.add_sub_cancel' (hp.trans hi)]
    have e2 : (a : ℝ) / 2 ^ p = 1 := by rw [q]; push_cast; exact div_self P0.ne'
    rw [e1, e2, pay_full h hu, Walk.Gam_end hS hS.meas, sub_self, abs_zero]
    exact hε.le

/-- **Loads converge.** -/
theorem load_near (h : Best u R) (hu : 0 < u) (hF : AntitoneOn F (Icc 0 1))
    (cF : ContinuousOn F (Icc 0 1)) {η : ℝ} (hη : 0 < η) :
    ∃ e > 0, ∃ i₀ : ℕ, ∀ i ≥ i₀, ∃ M₀ : ℕ, ∀ M ≥ M₀, 0 < M →
      ∀ {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
        (W : Walk μ (2 ^ i * M) (mesh (2 ^ i * M))) (S : Ω → ℝ), W.Sign S →
        value R - W.score R S ≤ e →
          |W.load F S - ∫ s in (0 : ℝ)..1, F s * pace u R s| ≤ η := by
  have m0 := left_mem_Icc.2 (zero_le_one (α := ℝ))
  have m1 := right_mem_Icc.2 (zero_le_one (α := ℝ))
  set D := F 0 - F 1
  have D0 : 0 ≤ D := sub_nonneg.2 (hF m0 m1 zero_le_one)
  set B := u ^ 2 / R 1 ^ 2
  have B0 : 0 ≤ B := by positivity
  set ε := η / (2 * (D + 1)) with hε
  have ε0 : 0 < ε := by positivity
  obtain ⟨p, -, hp⟩ := near_one (show 0 < η / (2 * (D * B + 1)) by positivity)
  have hDε : D * ε ≤ η / 2 := by
    rw [hε, ← mul_div_assoc, div_le_div_iff₀ (by positivity) two_pos]; nlinarith
  have hDB : D * (B * (1 / 2 ^ p)) ≤ η / 2 := by
    have a := mul_le_mul_of_nonneg_left hp (mul_nonneg D0 B0)
    rw [← mul_assoc]
    refine a.trans ?_
    rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) two_pos]
    nlinarith [mul_nonneg D0 B0]
  obtain ⟨e, he, i₀, ip, H⟩ := gam_all h hu p ε0
  refine ⟨e, he, i₀, fun i hi => ?_⟩
  obtain ⟨M₀, k⟩ := H i hi
  refine ⟨M₀, fun M hM hM0 {Ω} _ {μ} _ W S hS hv => ?_⟩
  have G := k M hM hM0 W S hS hv
  have pi : p ≤ i := ip.trans hi
  have P0 : (0 : ℝ) < 2 ^ p := by positivity
  set b := 2 ^ (i - p) * M with hb
  have eN : 2 ^ p * b = 2 ^ i * M := by rw [hb, ← mul_assoc, ← pow_add, Nat.add_sub_cancel' pi]
  have b0 : 0 < b := Nat.mul_pos (by positivity) hM0
  have N0 : 0 < 2 ^ i * M := Nat.mul_pos (by positivity) hM0
  set τ : ℕ → ℝ := fun a => (a : ℝ) / 2 ^ p with hτ
  have τm : ∀ a ≤ 2 ^ p, τ a ∈ Icc (0 : ℝ) 1 := fun a ha =>
    ⟨by positivity, (div_le_one P0).2 (by exact_mod_cast ha)⟩
  have nd : ∀ a ≤ 2 ^ p, node (2 ^ i * M) (a * b) = τ a := fun a ha => by
    have b' : (b : ℝ) ≠ 0 := by exact_mod_cast b0.ne'
    rw [node_of_le (by rw [← eN]; exact Nat.mul_le_mul_right b ha), ← eN]
    push_cast; simp only [hτ]; field_simp
  -- the load between block sums
  have bl := blocks (f := fun j => F (node (2 ^ i * M) j)) (G := W.Gam S) (n := 2 ^ i * M)
    (fun j _ => hF (node_mem _ _) (node_mem _ _) (node_mono _ j.le_succ))
    (fun j k hjk => Walk.Gam_mono hS hjk) b (2 ^ p) eN.le
  rw [eN] at bl
  have eb : ∀ a ∈ Finset.range (2 ^ p), F (node (2 ^ i * M) (a * b)) = F (τ a) ∧
      F (node (2 ^ i * M) ((a + 1) * b)) = F (τ (a + 1)) := fun a ha => by
    have := Finset.mem_range.1 ha
    exact ⟨by rw [nd a (by omega)], by rw [nd (a + 1) (by omega)]⟩
  set P : ℕ → ℝ := fun a => pay u R (τ a) with hP
  set f : ℕ → ℝ := fun a => F (τ a) with hf
  have f_anti : ∀ a < 2 ^ p, f (a + 1) ≤ f a := fun a ha =>
    hF (τm a ha.le) (τm (a + 1) ha) (by simp only [hτ]; gcongr; omega)
  have tel : ∑ a ∈ Finset.range (2 ^ p), (f a - f (a + 1)) = D := by
    rw [Finset.sum_range_sub']
    have z0 : τ 0 = 0 := by simp [hτ]
    have z1 : τ (2 ^ p) = 1 := by simp only [hτ]; push_cast; exact div_self P0.ne'
    simp only [hf, z0, z1]; rfl
  have fe : f (2 ^ p) = F 1 := by
    simp only [hf, hτ]; push_cast; rw [div_self P0.ne']
  have P1 : P (2 ^ p) = 1 := by
    simp only [hP, hτ]; push_cast; rw [div_self P0.ne', pay_full h hu]
  have Pz : P 0 = 0 := by simp only [hP, hτ, Nat.cast_zero, zero_div]; exact pay_zero
  have up : W.load F S ≤ ∑ a ∈ Finset.range (2 ^ p), (f a - f (a + 1)) * P (a + 1) + F 1 + D * ε := by
    unfold Walk.load
    have a1 : ∑ a ∈ Finset.range (2 ^ p), (F (node (2 ^ i * M) (a * b)) -
        F (node (2 ^ i * M) ((a + 1) * b))) * W.Gam S ((a + 1) * b) ≤
        ∑ a ∈ Finset.range (2 ^ p), ((f a - f (a + 1)) * P (a + 1) + (f a - f (a + 1)) * ε) := by
      refine Finset.sum_le_sum fun a ha => ?_
      have ha' := Finset.mem_range.1 ha
      rw [(eb a ha).1, (eb a ha).2, ← mul_add]
      refine mul_le_mul_of_nonneg_left ?_ (sub_nonneg.2 (f_anti a ha'))
      have := (abs_le.1 (G (a + 1) ha')).2
      simp only [hP, hτ]; linarith
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, tel] at a1
    linarith [bl.2]
  have lo : ∑ a ∈ Finset.range (2 ^ p), (f a - f (a + 1)) * P a + F 1 - D * ε ≤ W.load F S := by
    unfold Walk.load
    have a1 : ∑ a ∈ Finset.range (2 ^ p), ((f a - f (a + 1)) * P a - (f a - f (a + 1)) * ε) ≤
        ∑ a ∈ Finset.range (2 ^ p), (F (node (2 ^ i * M) (a * b)) -
          F (node (2 ^ i * M) ((a + 1) * b))) * W.Gam S (a * b) := by
      refine Finset.sum_le_sum fun a ha => ?_
      have ha' := Finset.mem_range.1 ha
      rw [(eb a ha).1, (eb a ha).2, ← mul_sub]
      refine mul_le_mul_of_nonneg_left ?_ (sub_nonneg.2 (f_anti a ha'))
      have := (abs_le.1 (G a ha'.le)).1
      simp only [hP, hτ]; linarith
    rw [Finset.sum_sub_distrib, ← Finset.sum_mul, tel] at a1
    linarith [bl.1]
  have ab1 := abel_steps f P (2 ^ p)
  have ab2 := abel_down f P (2 ^ p)
  rw [fe, P1, Pz, mul_one, mul_zero, add_zero] at ab1 ab2
  rw [ab1] at up
  rw [ab2] at lo
  -- the integral between the same sums
  have cw := pace_cont h hu
  have int : ∀ {x y : ℝ}, x ∈ Icc (0 : ℝ) 1 → y ∈ Icc (0 : ℝ) 1 →
      IntervalIntegrable (fun s => F s * pace u R s) volume x y := fun hx hy =>
    ((cF.mul cw).mono (ordConnected_Icc.uIcc_subset hx hy)).intervalIntegrable
  have intw : ∀ {x y : ℝ}, x ∈ Icc (0 : ℝ) 1 → y ∈ Icc (0 : ℝ) 1 →
      IntervalIntegrable (pace u R) volume x y := fun hx hy =>
    (cw.mono (ordConnected_Icc.uIcc_subset hx hy)).intervalIntegrable
  have sum := intervalIntegral.sum_integral_adjacent_intervals (μ := volume) (a := τ) (n := 2 ^ p)
    (f := fun s => F s * pace u R s) fun a ha => int (τm a (le_of_lt ha)) (τm (a + 1) ha)
  have z0 : τ 0 = 0 := by simp [hτ]
  have z1 : τ (2 ^ p) = 1 := by simp only [hτ]; push_cast; exact div_self P0.ne'
  rw [z0, z1] at sum
  have each : ∀ a ∈ Finset.range (2 ^ p),
      f (a + 1) * (P (a + 1) - P a) ≤ ∫ s in τ a..τ (a + 1), F s * pace u R s ∧
      ∫ s in τ a..τ (a + 1), F s * pace u R s ≤ f a * (P (a + 1) - P a) ∧
      P (a + 1) - P a ≤ B * (1 / 2 ^ p) := fun a ha => by
    have ha' := Finset.mem_range.1 ha
    have t0 := τm a ha'.le
    have t1 := τm (a + 1) ha'
    have tt : τ a ≤ τ (a + 1) := by simp only [hτ]; gcongr; omega
    have ps : P (a + 1) - P a = ∫ s in τ a..τ (a + 1), pace u R s := (pay_sub h t0 t1).1
    rw [ps, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
    have inn : ∀ s ∈ Icc (τ a) (τ (a + 1)), s ∈ Icc (0 : ℝ) 1 := fun s hs =>
      ⟨t0.1.trans hs.1, hs.2.trans t1.2⟩
    refine ⟨intervalIntegral.integral_mono_on tt ((intw t0 t1).const_mul _) (int t0 t1) fun s hs => ?_,
      intervalIntegral.integral_mono_on tt (int t0 t1) ((intw t0 t1).const_mul _) fun s hs => ?_, ?_⟩
    · exact mul_le_mul_of_nonneg_right (hF (inn s hs) t1 hs.2) (pace_nonneg s)
    · exact mul_le_mul_of_nonneg_right (hF t0 (inn s hs) hs.1) (pace_nonneg s)
    · refine (intervalIntegral.integral_mono_on tt (intw t0 t1) (g := fun _ => B) (by simp)
        fun s hs => pace_le h hu (inn s hs)).trans (le_of_eq ?_)
      rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm]
      congr 1; simp only [hτ]; push_cast; ring
  have s1 := Finset.sum_le_sum fun a ha => (each a ha).1
  have s2 := Finset.sum_le_sum fun a ha => (each a ha).2.1
  rw [sum] at s1 s2
  have gap : ∑ a ∈ Finset.range (2 ^ p), f a * (P (a + 1) - P a) -
      ∑ a ∈ Finset.range (2 ^ p), f (a + 1) * (P (a + 1) - P a) ≤ D * (B * (1 / 2 ^ p)) := by
    rw [← Finset.sum_sub_distrib, ← tel, Finset.sum_mul]
    refine Finset.sum_le_sum fun a ha => ?_
    rw [← sub_mul]
    exact mul_le_mul_of_nonneg_left (each a ha).2.2 (sub_nonneg.2 (f_anti a (Finset.mem_range.1 ha)))
  rw [abs_le]
  constructor <;> linarith

end GaussianRounds

#print axioms GaussianRounds.load_near
