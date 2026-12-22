import RoundShape

/-! A delayed displacement that collects the optimal value. It follows the predictions of a nearly
optimal sign with the optimal reciprocal price as weight. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal Topology Interval ENNReal

set_option linter.unusedSectionVars false

noncomputable section

namespace GaussianRounds

variable {R : ℝ → ℝ} {u : ℝ}

namespace Walk
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} {N : ℕ} {d : ℕ → ℝ≥0}

/-- Weighted sum of the changes of the prediction of `S` over the first `n` steps. -/
def mix (W : Walk μ N d) (S : Ω → ℝ) (w : ℕ → ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  ∑ i ∈ Finset.range n, w i * (W.pred S (i + 1) ω - W.pred S i ω)

variable {W : Walk μ N d} {S : Ω → ℝ} {w : ℕ → ℝ}

lemma mix_meas (S : Ω → ℝ) (w : ℕ → ℝ) (n : ℕ) : Measurable[W.G n] (W.mix S w n) :=
  Finset.measurable_fun_sum _ fun i hi => by
    have hi' := Finset.mem_range.1 hi
    exact (((pred_meas S (i + 1)).mono (W.mono hi') le_rfl).sub
      ((pred_meas S i).mono (W.mono hi'.le) le_rfl)).const_mul _

lemma mix_bdd (S : Ω → ℝ) (w : ℕ → ℝ) (n : ℕ) (ω : Ω) :
    |W.mix S w n ω| ≤ ∑ i ∈ Finset.range n, |w i| * 2 := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [abs_mul]
  refine mul_le_mul_of_nonneg_left ((abs_sub _ _).trans ?_) (abs_nonneg _)
  linarith [pred_le (W := W) S (i + 1) ω, pred_le (W := W) S i ω]

lemma mix_succ (S : Ω → ℝ) (w : ℕ → ℝ) (n : ℕ) (ω : Ω) : W.mix S w (n + 1) ω =
    W.mix S w n ω + w n * (W.pred S (n + 1) ω - W.pred S n ω) := Finset.sum_range_succ _ _

lemma bdd_int {ζ F : Ω → ℝ} (hm : Measurable ζ) {C : ℝ} (hb : ∀ ω, |ζ ω| ≤ C)
    (hF : Integrable F μ) : Integrable (fun ω => ζ ω * F ω) μ :=
  hF.bdd_mul hm.aestronglyMeasurable (Eventually.of_forall hb)

variable [IsProbabilityMeasure μ]

/-- Changes of the prediction after step `n` do not correlate with earlier information. -/
lemma pred_orth (h : W.Sign S) {n : ℕ} {ζ : Ω → ℝ} (hm : Measurable[W.G n] ζ) {C : ℝ}
    (hb : ∀ ω, |ζ ω| ≤ C) : ∫ ω, ζ ω * (W.pred S (n + 1) ω - W.pred S n ω) ∂μ = 0 := by
  have a := pred_test h hm hb
  have b := pred_test h (hm.mono (W.mono n.le_succ) le_rfl) hb
  have m := hm.mono (W.le n) le_rfl
  simp only [mul_sub]
  rw [integral_sub (bdd_int m hb (pred_i S _)) (bdd_int m hb (pred_i S _)), ← a, ← b, sub_self]

lemma mix_sq (h : W.Sign S) (w : ℕ → ℝ) {j n : ℕ} (hjn : j ≤ n) :
    ∫ ω, (W.mix S w n ω - W.mix S w j ω) ^ 2 ∂μ =
      ∑ i ∈ Finset.Ico j n, w i ^ 2 * (W.Gam S (i + 1) - W.Gam S i) := by
  induction n, hjn using Nat.le_induction with
  | base => simp
  | succ n hjn ih =>
    set ζ : Ω → ℝ := fun ω => W.mix S w n ω - W.mix S w j ω
    set D : Ω → ℝ := fun ω => W.pred S (n + 1) ω - W.pred S n ω
    set C := ∑ i ∈ Finset.range n, |w i| * 2 + ∑ i ∈ Finset.range j, |w i| * 2
    have hm : Measurable[W.G n] ζ := (mix_meas S w n).sub ((mix_meas S w j).mono (W.mono hjn) le_rfl)
    have hb : ∀ ω, |ζ ω| ≤ C := fun ω => (abs_sub _ _).trans (add_le_add (mix_bdd S w n ω) (mix_bdd S w j ω))
    have m := hm.mono (W.le n) le_rfl
    have iD : Integrable D μ := (pred_i S _).sub (pred_i S _)
    have mD : Measurable D := ((pred_meas S (n + 1)).mono (W.le _) le_rfl).sub
      ((pred_meas S n).mono (W.le _) le_rfl)
    have bD : ∀ ω, |D ω| ≤ 2 := fun ω => (abs_sub _ _).trans (by
      linarith [pred_le (W := W) S (n + 1) ω, pred_le (W := W) S n ω])
    have i1 : Integrable (fun ω => ζ ω ^ 2) μ := by
      have := bdd_int (μ := μ) m hb (bdd_int m hb (integrable_const (1 : ℝ)))
      simpa [pow_two] using this
    have i2 : Integrable (fun ω => ζ ω * D ω) μ := bdd_int m hb iD
    have i3 : Integrable (fun ω => D ω ^ 2) μ := by
      have := bdd_int (μ := μ) mD bD iD
      simpa [pow_two] using this
    have e : ∀ ω, (W.mix S w (n + 1) ω - W.mix S w j ω) ^ 2 =
        ζ ω ^ 2 + 2 * w n * (ζ ω * D ω) + w n ^ 2 * D ω ^ 2 := fun ω => by
      rw [mix_succ]; simp only [ζ, D]; ring
    simp only [e]
    have i4 : Integrable (fun ω => ζ ω ^ 2 + 2 * w n * (ζ ω * D ω)) μ := i1.add (i2.const_mul _)
    rw [integral_add i4 (i3.const_mul _), integral_add i1 (i2.const_mul _), integral_const_mul,
      integral_const_mul, pred_orth h hm hb, ih, Finset.sum_Ico_succ_top hjn,
      pred_diff h n.le_succ]
    ring

lemma mix_mean (h : W.Sign S) (w : ℕ → ℝ) (n : ℕ) : ∫ ω, W.mix S w n ω ∂μ = 0 := by
  have m : ∀ k, ∫ ω, W.pred S k ω ∂μ = ∫ ω, S ω ∂μ := fun k => by
    rw [integral_congr_ae (pred_ae h k)]; exact integral_condExp (W.le k)
  unfold mix
  have i1 : ∀ i, Integrable (fun ω => w i * (W.pred S (i + 1) ω - W.pred S i ω)) μ := fun i =>
    ((pred_i S (i + 1)).sub (pred_i S i)).const_mul (w i)
  rw [integral_finsetSum _ fun i _ => i1 i]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [integral_const_mul, integral_sub (pred_i S (i + 1)) (pred_i S i), m, m, sub_self, mul_zero]

lemma mix_corr (h : W.Sign S) (w : ℕ → ℝ) (n : ℕ) : ∫ ω, S ω * W.mix S w n ω ∂μ =
    ∑ i ∈ Finset.range n, w i * (W.Gam S (i + 1) - W.Gam S i) := by
  have one : ∀ k, ∫ ω, S ω * W.pred S k ω ∂μ = W.Gam S k := fun k => by
    have := pred_test h (pred_meas (W := W) S k) (pred_le S k)
    simp only [mul_comm (S _), this, Gam, pow_two]
  have ii : ∀ k, Integrable (fun ω => S ω * W.pred S k ω) μ := fun k => sign_int h (pred_i S k)
  have e : ∀ ω, S ω * W.mix S w n ω =
      ∑ i ∈ Finset.range n, w i * (S ω * W.pred S (i + 1) ω - S ω * W.pred S i ω) := fun ω => by
    rw [mix, Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
  simp only [e]
  have ij : ∀ i, Integrable (fun ω => w i * (S ω * W.pred S (i + 1) ω - S ω * W.pred S i ω)) μ :=
    fun i => ((ii _).sub (ii _)).const_mul _
  rw [integral_finsetSum _ fun i _ => ij i]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_const_mul, integral_sub (ii _) (ii _), one, one]

end Walk

lemma block_sum (F c : ℕ → ℝ) (M : ℕ) {l L : ℕ} (hl : l ≤ L) :
    ∑ i ∈ Finset.Ico (l * M) (L * M), c (i / M) * (F (i + 1) - F i) =
      ∑ b ∈ Finset.Ico l L, c b * (F ((b + 1) * M) - F (b * M)) := by
  induction L, hl using Nat.le_induction with
  | base => simp
  | succ L hl ih =>
    rw [Finset.sum_Ico_succ_top hl, ← ih, ← Finset.sum_Ico_consecutive _
      (Nat.mul_le_mul_right M hl) (Nat.mul_le_mul_right M L.le_succ)]
    congr 1
    have : ∀ i ∈ Finset.Ico (L * M) ((L + 1) * M), c (i / M) * (F (i + 1) - F i) =
        c L * (F (i + 1) - F i) := fun i hi => by
      rw [Finset.mem_Ico] at hi
      rw [Nat.div_eq_of_lt_le hi.1 hi.2]
    rw [Finset.sum_congr rfl this, ← Finset.mul_sum, Finset.sum_Ico_sub F
      (Nat.mul_le_mul_right M L.le_succ)]

lemma pay_step (h : Best u R) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (ht : t < 1) :
    R t ^ 2 * (pay u R t - pay u R s) ≤ u ^ 2 * (t - s) := by
  have ms : s ∈ Icc (0 : ℝ) 1 := ⟨hs, by linarith⟩
  have mt : t ∈ Icc (0 : ℝ) 1 := ⟨by linarith, ht.le⟩
  obtain ⟨e, i⟩ := pay_sub h ms mt
  have := intervalIntegral.integral_mono_on_of_le_Ioo hst (g := fun _ => u ^ 2) (μ := volume)
    (i.const_mul (R t ^ 2)) (by simp) fun r hr => by
      have p := h.1.pos r ⟨hs.trans hr.1.le, hr.2.trans ht⟩
      have q := h.1.pos t ⟨by linarith, ht⟩
      have a := h.1.anti ⟨hs.trans hr.1.le, (hr.2.trans ht).le⟩ mt hr.2.le
      rw [mul_div_assoc', div_le_iff₀ (by positivity), mul_comm]
      gcongr
  rw [intervalIntegral.integral_const_mul, ← e, intervalIntegral.integral_const, smul_eq_mul] at this
  linarith

lemma pay_gain (h : Best u R) {s t δ : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ 1)
    (hδ : ∀ r ∈ Ioo s t, R r ≤ R t + δ) :
    u ^ 2 * ∫ r in s..t, 1 / R r ≤ (R t + δ) * (pay u R t - pay u R s) := by
  have ms : s ∈ Icc (0 : ℝ) 1 := ⟨hs, by linarith⟩
  have mt : t ∈ Icc (0 : ℝ) 1 := ⟨by linarith, ht⟩
  obtain ⟨e, i⟩ := pay_sub h ms mt
  have j : IntervalIntegrable (fun t => 1 / R t) volume s t := h.1.inv.mono_set
    (uIcc_subset_uIcc (by rwa [uIcc_of_le zero_le_one]) (by rwa [uIcc_of_le zero_le_one]))
  rw [e, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_mono_on_of_le_Ioo hst (j.const_mul _) (i.const_mul _) fun r hr => ?_
  have p := h.1.pos r ⟨hs.trans hr.1.le, hr.2.trans_le ht⟩
  have a := hδ r hr
  have : u ^ 2 * (1 / R r) = R r * (u ^ 2 / R r ^ 2) := by field_simp
  rw [this]
  exact mul_le_mul_of_nonneg_right a (by positivity)

/-- **Nearly optimal signs with their predictions at the times of a fixed grid.** -/
theorem track (h : Best u R) (hc : ∀ t, 0 ≤ t → t < 1 → Gamma R t = pay u R t) (i : ℕ) {ε : ℝ}
    (hε : 0 < ε) : ∃ M0 > 0, ∀ q > 0, ∀ n, n = 2 ^ i * (M0 * q) →
      ∀ {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
        (W : Walk μ n (mesh n)), ∃ S, W.Sign S ∧ value R - W.score R S ≤ ε ∧
          total u R - ε - u ^ 2 * ∫ t in (0 : ℝ)..1, 1 / R t ≤ ∫ ω, S ω * W.pos n ω ∂μ ∧
          ∀ b < 2 ^ i, |W.Gam S (b * (M0 * q)) - pay u R ((b : ℝ) / 2 ^ i)| ≤ ε := by
  have cone := h.1.toCone
  obtain ⟨γ, hγ, e⟩ := cone_tail cone
  obtain ⟨e1, he1, K0, hK0⟩ := follow cone (half_pos hε)
  obtain ⟨e2, he2, i0, hi0⟩ := load_lim cone hγ (R 1) (δ := ε) hε
  have ev : ∀ᶠ j in atTop, ∀ b ∈ Finset.range (2 ^ i),
      |flow R j ((b : ℝ) / 2 ^ i) - Gamma R ((b : ℝ) / 2 ^ i)| < ε / 2 := by
    rw [Filter.eventually_all_finset]
    intro b hb
    have hb' := Finset.mem_range.1 hb
    have hb1 : (b : ℝ) / 2 ^ i < 1 := by
      rw [div_lt_one (by positivity)]; exact_mod_cast hb'
    exact (Metric.tendsto_nhds.1 (flow_lim cone (by positivity) hb1)) _ (half_pos hε)
  obtain ⟨j, hj1, hj2, hj3, hj4⟩ := (ev.and ((eventually_ge_atTop i0).and
    ((eventually_ge_atTop K0).and (eventually_ge_atTop i)))).exists
  obtain ⟨m, rfl⟩ : ∃ m, j = i + m := ⟨j - i, by omega⟩
  obtain ⟨M1, hM1⟩ := hK0 (2 ^ (i + m)) (hj3.trans Nat.lt_two_pow_self.le)
  obtain ⟨M2, hM2⟩ := hi0 (i + m) hj2
  set e3 := min (min e1 e2) (ε / 2)
  have he3 : 0 < e3 := by positivity
  obtain ⟨N, hN, M3, hM3⟩ := near_value cone he3
  have pw : 2 ^ (i + m) = 2 ^ i * 2 ^ m := pow_add _ _ _
  refine ⟨2 ^ m * (N * (M1 + M2 + M3 + 1)), by positivity, fun q hq n hn Ω _ μ _ W => ?_⟩
  set A := M1 + M2 + M3 + 1
  have hA : A ≤ A * q := Nat.le_mul_of_pos_right _ hq
  have hNA : A * q ≤ N * (A * q) := Nat.le_mul_of_pos_left _ hN
  have n1 : n = 2 ^ (i + m) * (N * (A * q)) := by rw [hn, pw]; ring
  have n2 : n = N * (2 ^ (i + m) * (A * q)) := by rw [hn, pw]; ring
  have pq : 0 < N * (A * q) := by positivity
  have nv : ∀ n, n = N * (2 ^ (i + m) * (A * q)) → ∀ W : Walk μ n (mesh n),
      ∃ S, W.Sign S ∧ value R - e3 ≤ W.score R S := by
    rintro _ rfl W
    exact hM3 _ ((by omega : M3 ≤ A * q).trans (Nat.le_mul_of_pos_left _ (by positivity)))
      (by positivity) W
  obtain ⟨S, hS, hv⟩ := nv n n2 W
  have m1 : e3 ≤ e1 := (min_le_left _ _).trans (min_le_left _ _)
  have m2 : e3 ≤ e2 := (min_le_left _ _).trans (min_le_right _ _)
  have m3 : e3 ≤ ε / 2 := min_le_right _ _
  have a1 := hM1 (N * (A * q)) (by omega) pq n n1 W S hS (by linarith)
  have a2 := hM2 (N * (A * q)) (by omega) pq n n1 W S hS (by linarith)
  refine ⟨S, hS, by linarith, ?_, fun b hb => ?_⟩
  · have a3 := lower h hγ e
    have hn0 : 0 < n := by rw [n1]; positivity
    have a4 := Walk.load_le (W := W) (β := R) (β' := tail (R 1) γ) (δ := 0) hn0 hS fun k _ => by
      rw [e _ (node_mem _ _), add_zero]
    have a5 := (abs_le.1 a2).2
    unfold Walk.score at hv
    unfold total
    linarith
  · have b1 := a1 (b * 2 ^ m) (by rw [pw]; gcongr)
    have b2 := hj1 b (Finset.mem_range.2 hb)
    have hb1 : (b : ℝ) / 2 ^ i < 1 := by
      rw [div_lt_one (by positivity)]; exact_mod_cast hb
    have e1 : ⌊(b : ℝ) / 2 ^ i * 2 ^ (i + m)⌋₊ = b * 2 ^ m := by
      have : (b : ℝ) / 2 ^ i * 2 ^ (i + m) = ((b * 2 ^ m : ℕ) : ℝ) := by
        push_cast; rw [pow_add]; field_simp
      rw [this, Nat.floor_natCast]
    rw [flow, e1, hc _ (by positivity) hb1] at b2
    have e2 : b * 2 ^ m * (N * (A * q)) = b * (2 ^ m * (N * A) * q) := by ring
    rw [e2] at b1
    rw [abs_le] at b1 ⊢
    rw [abs_lt] at b2
    constructor <;> linarith [b1.1, b1.2, b2.1, b2.2]

/-- **The optimal value is collected by delayed displacements**, for any walk on a fine enough
grid. -/
theorem gain (h : Best u R) (hu : 0 < u) (hc : ∀ t, 0 ≤ t → t < 1 → Gamma R t = pay u R t) {ε : ℝ}
    (hε : 0 < ε) : ∃ n > 0, ∀ {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
      [IsProbabilityMeasure μ] (W : Walk μ n (mesh n)), ∃ (U : Ω → ℝ) (C : ℝ),
        Measurable[W.G n] U ∧ (∀ ω, |U ω| ≤ C) ∧
        (∀ j < n, ∃ p : Ω → ℝ, Measurable[W.G j] p ∧ (∀ ω, |p ω| ≤ C) ∧
          ∫ ω, (U ω - p ω) ^ 2 ∂μ ≤ u ^ 2 * (1 - ((j : ℝ) + 1) / n)) ∧
        ∫ ω, U ω ^ 2 ∂μ ≤ u ^ 2 * (1 - 1 / n) ∧ ∫ ω, U ω ∂μ = 0 ∧
        total u R - ε ≤ ∫ ω, |W.pos n ω + U ω| ∂μ := by
  have cone := h.1.toCone
  have m0 := left_mem_Icc.2 (zero_le_one (α := ℝ))
  have R0 : 0 < R 0 := h.1.pos 0 ⟨le_rfl, one_pos⟩
  -- the time grid
  have ucont := isCompact_Icc.uniformContinuousOn_of_continuous cone.cont
  rw [Metric.uniformContinuousOn_iff] at ucont
  obtain ⟨r, hr, hosc⟩ := ucont (ε / 8) (by positivity)
  have tailc := intervalIntegral.continuousOn_primitive_interval' h.1.inv
    (left_mem_uIcc : (0 : ℝ) ∈ [[(0 : ℝ), 1]])
  rw [uIcc_of_le zero_le_one] at tailc
  obtain ⟨r', hr', htail⟩ := Metric.continuousWithinAt_iff.1
    (tailc 1 (right_mem_Icc.2 zero_le_one)) (ε / (8 * u ^ 2)) (by positivity)
  obtain ⟨i, hi⟩ : ∃ i : ℕ, 1 / r + 2 / r' + 2 < 2 ^ i := by
    obtain ⟨i, hi⟩ := exists_nat_gt (1 / r + 2 / r' + 2)
    exact ⟨i, hi.trans (by exact_mod_cast Nat.lt_two_pow_self)⟩
  set J := 2 ^ i with hJ
  have cJ : ((J : ℕ) : ℝ) = 2 ^ i := by simp [hJ]
  have p1 : 0 < 1 / r := by positivity
  have p2 : 0 < 2 / r' := by positivity
  have J0 : (0 : ℝ) < J := by rw [cJ]; positivity
  have J2 : 2 < J := by have : (2 : ℝ) < J := by rw [cJ]; linarith
                        exact_mod_cast this
  have Jr : 1 / (J : ℝ) < r := by rw [div_lt_comm₀ J0 hr, cJ]; linarith
  have Jr' : 2 / (J : ℝ) < r' := by rw [div_lt_comm₀ J0 hr', cJ]; linarith
  set η := min (ε / 4) (min (u ^ 2 / (2 * J ^ 2 * R 0 ^ 2)) (ε / (16 * J * R 0)))
  have hη : 0 < η := by positivity
  have η1 : η ≤ ε / 4 := min_le_left _ _
  have η2 : 2 * J * R 0 ^ 2 * η ≤ u ^ 2 / J := by
    have : η ≤ u ^ 2 / (2 * J ^ 2 * R 0 ^ 2) := (min_le_right _ _).trans (min_le_left _ _)
    calc _ ≤ 2 * J * R 0 ^ 2 * (u ^ 2 / (2 * J ^ 2 * R 0 ^ 2)) := by gcongr
      _ = _ := by field_simp
  have η3 : 2 * J * R 0 * η ≤ ε / 8 := by
    have : η ≤ ε / (16 * J * R 0) := (min_le_right _ _).trans (min_le_right _ _)
    calc _ ≤ 2 * J * R 0 * (ε / (16 * J * R 0)) := by gcongr
      _ = _ := by field_simp; norm_num
  obtain ⟨M, hM, hT⟩ := track h hc i hη
  refine ⟨J * M, by positivity, fun {Ω} _ {μ} _ W => ?_⟩
  obtain ⟨S, hS, -, hs1, hs2⟩ := hT 1 one_pos (J * M) (by rw [mul_one]) W
  rw [mul_one] at hs2
  set L := J - 2
  have hL : (L : ℝ) = J - 2 := by simp only [L]; rw [Nat.cast_sub J2.le]; norm_num
  set c : ℕ → ℝ := fun b => R (((b + 1 : ℕ) : ℝ) / J)
  set w : ℕ → ℝ := fun i => c (i / M)
  set C := ∑ i ∈ Finset.range (L * M), |w i| * 2
  have C0 : 0 ≤ C := Finset.sum_nonneg fun i _ => by positivity
  have tm : ∀ b ≤ J, ((b : ℕ) : ℝ) / J ∈ Icc (0 : ℝ) 1 := fun b hb =>
    ⟨by positivity, (div_le_one J0).2 (by exact_mod_cast hb)⟩
  have tl : ∀ b < J, ((b : ℕ) : ℝ) / J < 1 := fun b hb => (div_lt_one J0).2 (by exact_mod_cast hb)
  have cm : ∀ b < L, 0 ≤ c b ∧ c b ≤ R 0 := fun b hb =>
    ⟨cone.nonneg (tm _ (by omega)), cone.le_zero (tm _ (by omega))⟩
  have G : ∀ b < J, |W.Gam S (b * M) - pay u R ((b : ℝ) / J)| ≤ η := fun b hb => by
    rw [cJ]; exact hs2 b hb
  have st : ∀ b : ℕ, (((b + 1 : ℕ) : ℝ)) / J - (b : ℝ) / J = 1 / J := fun b => by push_cast; ring
  -- squared norm left from the start of a block
  have left : ∀ l ≤ L, ∫ ω, (W.mix S w (L * M) ω - W.mix S w (l * M) ω) ^ 2 ∂μ ≤
      u ^ 2 * (1 - ((l : ℝ) + 1) / J) := fun l hl => by
    rw [Walk.mix_sq hS w (Nat.mul_le_mul_right M hl), block_sum (W.Gam S) (fun b => c b ^ 2) M hl]
    have each : ∀ b ∈ Finset.Ico l L, c b ^ 2 * (W.Gam S ((b + 1) * M) - W.Gam S (b * M)) ≤
        u ^ 2 / J + R 0 ^ 2 * (2 * η) := fun b hb => by
      have hb' := (Finset.mem_Ico.1 hb).2
      have a1 := pay_step h (s := (b : ℝ) / J) (t := ((b + 1 : ℕ) : ℝ) / J) (by positivity)
        (by gcongr; omega) (tl _ (by omega))
      rw [st, mul_one_div] at a1
      have a2 := (abs_le.1 (G b (by omega))).1
      have a3 := (abs_le.1 (G (b + 1) (by omega))).2
      obtain ⟨c0, c1⟩ := cm b hb'
      have a4 : c b ^ 2 * (2 * η) ≤ R 0 ^ 2 * (2 * η) := by gcongr
      have a5 : W.Gam S ((b + 1) * M) - W.Gam S (b * M) ≤
          pay u R (((b + 1 : ℕ) : ℝ) / J) - pay u R ((b : ℝ) / J) + 2 * η := by linarith
      have a6 := mul_le_mul_of_nonneg_left a5 (sq_nonneg (c b))
      rw [mul_add] at a6
      exact a6.trans (add_le_add a1 a4)
    refine (Finset.sum_le_sum each).trans ?_
    rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, Nat.cast_sub hl, hL]
    have l0 : (0 : ℝ) ≤ l := Nat.cast_nonneg l
    have q1 : ((J : ℝ) - 2 - l) * (R 0 ^ 2 * (2 * η)) ≤ u ^ 2 / J := by
      refine le_trans ?_ η2
      have : ((J : ℝ) - 2 - l) * (R 0 ^ 2 * (2 * η)) ≤ J * (R 0 ^ 2 * (2 * η)) := by
        gcongr; linarith
      linarith
    have q2 : u ^ 2 * (1 - ((l : ℝ) + 1) / J) =
        ((J : ℝ) - 2 - l) * (u ^ 2 / J) + u ^ 2 / J := by field_simp; ring
    rw [q2, mul_add]; linarith
  have nM : ((J * M : ℕ) : ℝ) = J * M := by push_cast; ring
  have M0 : (0 : ℝ) < M := by exact_mod_cast hM
  refine ⟨W.mix S w (L * M), C, (Walk.mix_meas S w _).mono (W.mono (Nat.mul_le_mul_right M (by omega)))
    le_rfl, Walk.mix_bdd S w _, fun j hj => ?_, ?_, Walk.mix_mean hS w _, ?_⟩
  · rcases le_or_gt (L * M) j with hc | hc
    · refine ⟨W.mix S w (L * M), (Walk.mix_meas S w _).mono (W.mono hc) le_rfl,
        Walk.mix_bdd S w _, ?_⟩
      simp only [sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, integral_zero]
      have : ((j : ℝ) + 1) / (J * M : ℕ) ≤ 1 := by
        rw [div_le_one (by positivity)]; exact_mod_cast hj
      exact mul_nonneg (sq_nonneg u) (by linarith)
    · set l := j / M
      have l1 : l * M ≤ j := Nat.div_mul_le_self j M
      have l2 : j + 1 ≤ (l + 1) * M := by
        have := Nat.lt_div_mul_add hM (a := j)
        rw [add_mul, one_mul]; exact this
      have l3 : l < L := by rw [Nat.div_lt_iff_lt_mul hM]; exact hc
      refine ⟨W.mix S w (l * M), (Walk.mix_meas S w _).mono (W.mono l1) le_rfl, fun ω => ?_,
        (left l l3.le).trans ?_⟩
      · refine (Walk.mix_bdd S w _ ω).trans (Finset.sum_le_sum_of_subset_of_nonneg ?_ fun i _ _ => by
          positivity)
        exact Finset.range_subset_range.2 (Nat.mul_le_mul_right M l3.le)
      · have : ((j : ℝ) + 1) / (J * M : ℕ) ≤ ((l : ℝ) + 1) / J := by
          rw [nM, div_le_div_iff₀ (by positivity) J0]
          have : (j : ℝ) + 1 ≤ ((l : ℝ) + 1) * M := by exact_mod_cast l2
          nlinarith
        gcongr
  · have a := left 0 (Nat.zero_le _)
    have e0 : ∀ ω, W.mix S w (0 * M) ω = 0 := fun ω => by simp [Walk.mix]
    simp only [e0, sub_zero] at a
    refine a.trans ?_
    have : (1 : ℝ) / (J * M : ℕ) ≤ (((0 : ℕ) : ℝ) + 1) / J := by
      rw [nM]; push_cast; rw [zero_add]
      refine one_div_le_one_div_of_le J0 ?_
      have : (1 : ℝ) ≤ M := by exact_mod_cast hM
      nlinarith
    gcongr
  · have iU : Integrable (W.mix S w (L * M)) μ := Integrable.of_bound
      ((Walk.mix_meas S w _).mono (W.le _) le_rfl).aestronglyMeasurable C
        (Eventually.of_forall (Walk.mix_bdd S w _))
    have iP : Integrable (W.pos (J * M)) μ := (Walk.pos_memLp le_rfl).integrable (by norm_num)
    have a1 : ∫ ω, S ω * W.pos (J * M) ω ∂μ + ∫ ω, S ω * W.mix S w (L * M) ω ∂μ ≤
        ∫ ω, |W.pos (J * M) ω + W.mix S w (L * M) ω| ∂μ := by
      rw [← integral_add (Walk.sign_int hS iP) (Walk.sign_int hS iU)]
      refine integral_mono ((Walk.sign_int hS iP).add (Walk.sign_int hS iU)) (iP.add iU).abs fun ω => ?_
      have := Walk.sign_loss hS (W.pos (J * M) ω + W.mix S w (L * M) ω) ω
      simp only; linarith
    rw [Walk.mix_corr hS] at a1
    have a2 : ∑ i ∈ Finset.range (L * M), w i * (W.Gam S (i + 1) - W.Gam S i) =
        ∑ b ∈ Finset.range L, c b * (W.Gam S ((b + 1) * M) - W.Gam S (b * M)) := by
      have := block_sum (W.Gam S) c M (Nat.zero_le L)
      rwa [zero_mul, ← Finset.range_eq_Ico, ← Finset.range_eq_Ico] at this
    have a3 : ∑ b ∈ Finset.range L, (u ^ 2 * (∫ r in (b : ℝ) / J..((b + 1 : ℕ) : ℝ) / J, 1 / R r) -
        ε / 8 * (pay u R (((b + 1 : ℕ) : ℝ) / J) - pay u R ((b : ℝ) / J)) - R 0 * (2 * η)) ≤
        ∑ b ∈ Finset.range L, c b * (W.Gam S ((b + 1) * M) - W.Gam S (b * M)) := by
      refine Finset.sum_le_sum fun b hb => ?_
      have hb' := Finset.mem_range.1 hb
      have b1 := pay_gain h (s := (b : ℝ) / J) (t := ((b + 1 : ℕ) : ℝ) / J) (δ := ε / 8)
        (by positivity) (by gcongr; omega) (tl _ (by omega)).le fun r hr => by
          have m1 := tm (b + 1) (by omega)
          have m2 : r ∈ Icc (0 : ℝ) 1 := ⟨le_trans (by positivity) hr.1.le, hr.2.le.trans m1.2⟩
          have := hosc r m2 _ m1 (by
            rw [Real.dist_eq, abs_sub_comm, abs_of_pos (by linarith [hr.2])]
            linarith [hr.1, st b])
          rw [Real.dist_eq] at this
          linarith [(abs_lt.1 this).2]
      have b2 := (abs_le.1 (G b (by omega))).2
      have b3 := (abs_le.1 (G (b + 1) (by omega))).1
      obtain ⟨c0, c1⟩ := cm b hb'
      have b4 : c b * (2 * η) ≤ R 0 * (2 * η) := by gcongr
      have b5 : pay u R (((b + 1 : ℕ) : ℝ) / J) - pay u R ((b : ℝ) / J) - 2 * η ≤
          W.Gam S ((b + 1) * M) - W.Gam S (b * M) := by linarith
      have b6 := mul_le_mul_of_nonneg_left b5 c0
      rw [mul_sub] at b6
      change _ ≤ (c b + ε / 8) * _ at b1
      linarith
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      Finset.sum_range_sub (fun b : ℕ => pay u R ((b : ℝ) / J)), Finset.sum_const, Finset.card_range,
      nsmul_eq_mul] at a3
    have ii : ∀ {x y : ℝ}, x ∈ Icc (0 : ℝ) 1 → y ∈ Icc (0 : ℝ) 1 →
        IntervalIntegrable (fun t => 1 / R t) volume x y := fun hx hy => h.1.inv.mono_set
      (uIcc_subset_uIcc (by rwa [uIcc_of_le zero_le_one]) (by rwa [uIcc_of_le zero_le_one]))
    have a4 := intervalIntegral.sum_integral_adjacent_intervals (μ := volume) (f := fun t => 1 / R t)
      (a := fun k : ℕ => (k : ℝ) / J) (n := L) fun k hk => ii (tm k (by omega)) (tm (k + 1) (by omega))
    rw [a4] at a3
    have mL := tm L (by omega)
    have a5 := intervalIntegral.integral_add_adjacent_intervals (ii m0 mL)
      (ii mL (right_mem_Icc.2 zero_le_one))
    have a6 := htail mL (by
      rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (by linarith [mL.2]), hL]
      have : 1 - ((J : ℝ) - 2) / J = 2 / J := by field_simp; ring
      rwa [this])
    rw [Real.dist_eq, ← a5, sub_add_cancel_left, abs_neg] at a6
    have a7 : u ^ 2 * ∫ t in (L : ℝ) / J..1, 1 / R t ≤ ε / 8 := by
      have := mul_le_mul_of_nonneg_left (le_abs_self (∫ t in (L : ℝ) / J..1, 1 / R t) |>.trans a6.le)
        (sq_nonneg u)
      refine this.trans (le_of_eq ?_)
      field_simp
    have a8 : pay u R ((L : ℝ) / J) - pay u R (((0 : ℕ) : ℝ) / J) ≤ 1 := by
      rw [Nat.cast_zero, zero_div, pay_zero, sub_zero]; exact (pay_mem h mL).2
    have a9 := mul_le_mul_of_nonneg_left a8 (by positivity : 0 ≤ ε / 8)
    have a10 : (L : ℝ) * (R 0 * (2 * η)) ≤ ε / 8 := by
      refine le_trans ?_ η3
      have : (L : ℝ) * (R 0 * (2 * η)) ≤ J * (R 0 * (2 * η)) :=
        mul_le_mul_of_nonneg_right (by rw [hL]; linarith) (by positivity)
      linarith
    have a11 : u ^ 2 * ∫ t in (0 : ℝ)..1, 1 / R t = u ^ 2 * (∫ t in (0 : ℝ)..(L : ℝ) / J, 1 / R t) +
        u ^ 2 * ∫ t in (L : ℝ) / J..1, 1 / R t := by rw [← a5, mul_add]
    simp only [Nat.cast_zero, zero_div] at a3 a9
    rw [a2] at a1
    linarith

end GaussianRounds

#print axioms GaussianRounds.track
#print axioms GaussianRounds.gain
