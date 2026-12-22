import RoundLate

/-! Limit statements for the last steps: the price constraint is spent in full, and the last part of
the score is of smaller order than the time that is left. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal Topology Interval ENNReal

set_option linter.unusedSectionVars false

noncomputable section

namespace GaussianRounds

variable {β R : ℝ → ℝ} {u : ℝ}

namespace Walk
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} {N : ℕ} {d : ℕ → ℝ≥0}
  {W : Walk μ N d} {l : ℕ → ℝ} {p : ℕ → ℝ → ℝ}

/-- A feedback path moves with the walk up to its drift. -/
lemma feed_drift (hl : ∀ k, 0 ≤ l k) (hb : ∀ k x, |p k x| ≤ 1) {J : ℕ} (hJ : J ≤ N) (ω : Ω) :
    |W.feed l p N ω - W.feed l p J ω - (W.pos N ω - W.pos J ω)| ≤
      ∑ i ∈ Finset.range (N - J), l (J + i) * d (J + i) := by
  have step : ∀ n, |W.feed l p (J + n) ω - W.feed l p J ω - (W.pos (J + n) ω - W.pos J ω)| ≤
      ∑ i ∈ Finset.range n, l (J + i) * d (J + i) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have e : W.feed l p (J + (n + 1)) ω - W.feed l p J ω - (W.pos (J + (n + 1)) ω - W.pos J ω) =
          (W.feed l p (J + n) ω - W.feed l p J ω - (W.pos (J + n) ω - W.pos J ω)) +
            l (J + n) * d (J + n) * p (J + n) (W.feed l p (J + n) ω) := by
        have e1 : W.feed l p (J + (n + 1)) ω = W.feed l p (J + n) ω +
          l (J + n) * d (J + n) * p (J + n) (W.feed l p (J + n) ω) + W.g (J + n) ω := rfl
        have e2 : W.pos (J + (n + 1)) ω = W.pos (J + n) ω + W.g (J + n) ω :=
          Finset.sum_range_succ _ _
        rw [e1, e2]; ring
      rw [e, Finset.sum_range_succ]
      refine (abs_add_le _ _).trans (add_le_add ih ?_)
      have q : 0 ≤ l (J + n) * (d (J + n) : ℝ) := mul_nonneg (hl _) (NNReal.coe_nonneg _)
      rw [abs_mul, abs_of_nonneg q]
      exact mul_le_of_le_one_right q (hb _ _)
  have := step (N - J)
  rwa [Nat.add_sub_cancel' hJ] at this

end Walk

lemma gau_width_late {s : ℝ≥0} (hs : 1 / 4 ≤ (s : ℝ)) {h : ℝ} (hh : 0 ≤ h) :
    (gau s).real {x | |x| ≤ h} ≤ 2 * h := by
  have s0 : (0 : ℝ) < s := by linarith
  have sne : s ≠ 0 := fun e => by rw [e] at s0; exact lt_irrefl _ s0
  have e : {x : ℝ | |x| ≤ h} = Icc (-h) h := by ext x; exact box_iff.symm
  rw [e, measureReal_def, gaussianReal_apply_eq_integral 0 sne,
    ENNReal.toReal_ofReal (integral_nonneg fun x => gaussianPDFReal_nonneg _ _ _)]
  have b : ∀ x, gaussianPDFReal 0 s x ≤ 1 := fun x => by
    rw [gaussianPDFReal]
    have h1 : Real.exp (-(x - 0) ^ 2 / (2 * s)) ≤ 1 := Real.exp_le_one_iff.2 (by
      rw [neg_div]; exact neg_nonpos.2 (by positivity))
    have h2 : (√(2 * Real.pi * s))⁻¹ ≤ 1 := by
      refine inv_le_one_of_one_le₀ (Real.le_sqrt_of_sq_le ?_)
      nlinarith [Real.two_le_pi]
    exact mul_le_one₀ h2 (Real.exp_pos _).le h1
  refine (setIntegral_mono_on (integrable_gaussianPDFReal 0 s).integrableOn
    (integrableOn_const (by simp)) measurableSet_Icc fun x _ => b x).trans ?_
  rw [setIntegral_const, smul_eq_mul, Real.volume_real_Icc_of_le (by linarith)]
  exact le_of_eq (by ring)

/-- **A path that decides nearly optimal signs.** -/
theorem escort (h : Cone β) {δ : ℝ} (hδ : 0 < δ) : ∃ e > 0, ∃ K₀ : ℕ, ∀ K ≥ K₀, ∃ M₀ : ℕ, ∀ M ≥ M₀,
    0 < M → ∀ {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
      (W : Walk μ (K * M) (mesh (K * M))), ∃ Y : ℕ → Ω → ℝ,
      (∀ j ≤ K * M, Measurable[W.G j] (Y j)) ∧
      (∀ j ≤ K * M, ∀ ω, |Y (K * M) ω - Y j ω - (W.pos (K * M) ω - W.pos j ω)| ≤
        β (node (K * M) j) - β 1) ∧
      (∀ j ≤ K * M, 1 / 4 ≤ node (K * M) j → ∀ r, 0 ≤ r → μ.real {ω | |Y j ω| ≤ r} ≤ 2 * r) ∧
      (W.Sign fun ω => sgn (Y (K * M) ω)) ∧
      ∀ S, W.Sign S → value β - W.score β S ≤ e → μ.real {ω | S ω ≠ sgn (Y (K * M) ω)} ≤ δ := by
  obtain ⟨e₁, he₁, hag⟩ := agree h hδ
  obtain ⟨K₁, hK₁⟩ := le_chord h he₁
  refine ⟨e₁ / 2, by positivity, max 2 K₁, fun K hK => ?_⟩
  have hK2 : 2 ≤ K := (le_max_left _ _).trans hK
  have hK0 : 0 < K := by omega
  obtain ⟨M₁, hM₁⟩ := hag K hK2
  obtain ⟨M₂, hM₂⟩ := reach hK0 (slope_nonneg h K) he₁
  refine ⟨max M₁ M₂, fun M hM hM0 {Ω} _ {μ} _ W => ?_⟩
  obtain ⟨p, hp, hb, hr⟩ := hM₂ M ((le_max_right _ _).trans hM) hM0
  have hN : 0 < K * M := Nat.mul_pos hK0 hM0
  set l : ℕ → ℝ := fun j => slope β K (j / M) with hl
  have hl0 : ∀ j, 0 ≤ l j := fun j => slope_nonneg h K _
  have mp : ∀ k, Measurable (p k) := fun k => (hp k).measurable
  have hw := Walk.feed_control (W := W) (l := l) mp hb
  have eY : ∀ ω, W.path l 0 (fun k ω => p k (W.feed l p k ω)) (K * M) ω = W.feed l p (K * M) ω :=
    fun ω => Walk.feed_path _ ω
  have hS' : W.Sign fun ω => sgn (W.feed l p (K * M) ω) := by
    have := Walk.sgn_sign (Walk.path_meas (l := l) (y := 0) hw le_rfl)
    simpa only [eY] using this
  refine ⟨W.feed l p, fun j hj => Walk.feed_meas mp hj, fun j hj ω => ?_, fun j hj ht r hr0 => ?_,
    hS', fun S hS hv => ?_⟩
  · exact (Walk.feed_drift hl0 hb hj ω).trans (late_drift h hK0 hM0 hj (node_mem _ _) le_rfl)
  · have a := Walk.feed_spread (W := W) (l := l) hl0 (mesh_ne hN) hp hj 0 r
    simp only [sub_zero] at a
    refine a.trans (gau_width_late ?_ hr0)
    rw [NNReal.coe_sum]
    simp only [mesh_coe, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    rw [node_of_le hj] at ht
    rw [mul_one_div]; exact ht
  · have r1 := hr W
    have r2 : W.reward l (fun x => |x|) 0 (fun k ω => p k (W.feed l p k ω)) ≤
        W.worth l fun ω => sgn (W.feed l p (K * M) ω) := by
      have := Walk.worth_sgn (W := W) hl0 hw
      simpa only [eY] using this
    have r3 : W.score (chord β K) (fun ω => sgn (W.feed l p (K * M) ω)) = _ := score_chord hK0 hM0 W
    have r5 : level β K = run (slope β K) (mesh K) (fun x => |x|) 0 K 0 + β 1 / 2 := rfl
    have g1 : level β K - W.score (chord β K) S ≤ e₁ := by
      have a1 := level_le_value h hK0
      have a2 := Walk.score_le_score (W := W) (β := β) (β' := chord β K) (δ := e₁) hN hS
        fun k _ => hK₁ K ((le_max_right _ _).trans hK) hK0 _ (node_mem _ _)
      linarith
    exact hM₁ M ((le_max_left _ _).trans hM) hM0 W S _ hS hS' g1 (by
      change _ ≤ _ at r1; linarith)

/-- Predictions of nearly optimal signs are the accumulated price constraint. -/
theorem gam_near (h : Best u R) (hu : 0 < u) {t : ℝ} (h0 : 0 ≤ t) (h1 : t < 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ e > 0, ∃ i₀ : ℕ, ∀ i ≥ i₀, ∀ k : ℕ, (k : ℝ) = t * 2 ^ i → ∃ M₀ : ℕ, ∀ M ≥ M₀, 0 < M →
      ∀ {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
        (W : Walk μ (2 ^ i * M) (mesh (2 ^ i * M))) (S : Ω → ℝ), W.Sign S →
        value R - W.score R S ≤ e → |W.Gam S (k * M) - pay u R t| ≤ ε := by
  have cone := h.1.toCone
  obtain ⟨e, he, K0, hK0⟩ := follow cone (half_pos hε)
  have lim := flow_lim cone h0 h1
  rw [contact_all h hu h0 h1] at lim
  obtain ⟨i1, hi1⟩ := Metric.tendsto_atTop.1 lim (ε / 2) (half_pos hε)
  refine ⟨e, he, max i1 K0, fun i hi k hk => ?_⟩
  have big : K0 ≤ 2 ^ i := ((le_max_right _ _).trans hi).trans (Nat.lt_two_pow_self).le
  obtain ⟨M0, hM0⟩ := hK0 (2 ^ i) big
  refine ⟨M0, fun M hM hM1 {Ω} _ {μ} _ W S hS hv => ?_⟩
  have kl : k < 2 ^ i := by
    have : (k : ℝ) < 2 ^ i := by
      rw [hk]; have : (0 : ℝ) < 2 ^ i := by positivity
      nlinarith
    exact_mod_cast this
  have a := hM0 M hM hM1 _ rfl W S hS hv k kl
  have b := hi1 i ((le_max_left _ _).trans hi)
  have e1 : flow R i t = chain (slope R (2 ^ i)) (2 ^ i) k := by
    rw [flow, ← hk, Nat.floor_natCast]
  rw [e1, Real.dist_eq] at b
  calc _ = |(W.Gam S (k * M) - chain (slope R (2 ^ i)) (2 ^ i) k) +
        (chain (slope R (2 ^ i)) (2 ^ i) k - pay u R t)| := by congr 1; ring
    _ ≤ ε / 2 + ε / 2 := (abs_add_le _ _).trans (add_le_add a b.le)
    _ = ε := add_halves ε

/-- Setting for the last steps: a path that decides nearly optimal signs, and the predictions of
these signs, on one walk. -/
lemma late_setting (h : Best u R) (hu : 0 < u) {t : ℝ} (h0 : 1 / 4 ≤ t) (h1 : t < 1) {ε δ : ℝ}
    (hε : 0 < ε) (hδ : 0 < δ) (hd : R t - R 1 ≤ ε / 2) :
    ∃ e > 0, ∃ i₀ : ℕ, ∀ i ≥ i₀, ∀ k : ℕ, (k : ℝ) = t * 2 ^ i → ∃ M₀ : ℕ, ∀ M ≥ M₀, 0 < M →
      ∀ {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
        (W : Walk μ (2 ^ i * M) (mesh (2 ^ i * M))), ∃ Y S' : Ω → ℝ, k * M ≤ 2 ^ i * M ∧
        Measurable[W.G (k * M)] Y ∧ W.Sign S' ∧
        (∀ ω, ε < |Y ω| → |W.pos (2 ^ i * M) ω - W.pos (k * M) ω| < ε / 2 → S' ω = sgn (Y ω)) ∧
        ∑ i_1 ∈ Finset.range (2 ^ i * M - k * M), ((mesh (2 ^ i * M) (k * M + i_1) : ℝ≥0) : ℝ) = 1 - t ∧
        μ.real {ω | |Y ω| ≤ ε} ≤ 2 * ε ∧
        ∀ S, W.Sign S → value R - W.score R S ≤ e →
          μ.real {ω | S ω ≠ S' ω} ≤ δ ∧ |W.Gam S (k * M) - pay u R t| ≤ δ := by
  obtain ⟨e₁, he₁, K₀, hK₀⟩ := escort h.1.toCone hδ
  obtain ⟨e₂, he₂, i₂, hi₂⟩ := gam_near h hu (by linarith : 0 ≤ t) h1 hδ
  refine ⟨min e₁ e₂, lt_min he₁ he₂, max K₀ i₂, fun i hi k hk => ?_⟩
  obtain ⟨M₁, hM₁⟩ := hK₀ (2 ^ i) (((le_max_left _ _).trans hi).trans Nat.lt_two_pow_self.le)
  obtain ⟨M₂, hM₂⟩ := hi₂ i ((le_max_right _ _).trans hi) k hk
  refine ⟨max M₁ M₂, fun M hM hM0 {Ω} _ {μ} _ W => ?_⟩
  obtain ⟨Y, y1, y2, y3, y4, y5⟩ := hM₁ M ((le_max_left _ _).trans hM) hM0 W
  have P0 : (0 : ℝ) < 2 ^ i := by positivity
  have M' : (0 : ℝ) < M := by exact_mod_cast hM0
  have kl : k ≤ 2 ^ i := by
    have : (k : ℝ) ≤ 2 ^ i := by rw [hk]; nlinarith
    exact_mod_cast this
  have kM : k * M ≤ 2 ^ i * M := Nat.mul_le_mul_right M kl
  have nt : node (2 ^ i * M) (k * M) = t := by
    rw [node_of_le kM]; push_cast; rw [hk]; field
  refine ⟨Y (k * M), fun ω => sgn (Y (2 ^ i * M) ω), kM, y1 _ kM, y4, fun ω w1 w2 => ?_, ?_, ?_,
    fun S hS hv => ⟨y5 S hS (hv.trans (min_le_left _ _)),
      hM₂ M ((le_max_right _ _).trans hM) hM0 W S hS (hv.trans (min_le_right _ _))⟩⟩
  · have a0 := y2 (k * M) kM ω
    rw [nt] at a0
    have a := abs_le.1 (a0.trans hd)
    have b := abs_lt.1 w2
    change (if 0 ≤ Y (2 ^ i * M) ω then (1 : ℝ) else -1) = if 0 ≤ Y (k * M) ω then 1 else -1
    have a1 := a.1
    have a2 := a.2
    have b1 := b.1
    have b2 := b.2
    rcases lt_abs.1 w1 with c | c
    · rw [if_pos (by linarith), if_pos (by linarith)]
    · rw [if_neg (by linarith), if_neg (by linarith)]
  · simp only [mesh_coe, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    rw [Nat.cast_sub kM]; push_cast; rw [hk]; field_simp
  · exact y3 _ kM (by rw [nt]; exact h0) ε hε.le

/-- Dyadic times close to one. -/
lemma near_one {ε : ℝ} (hε : 0 < ε) : ∃ q : ℕ, 1 ≤ q ∧ 1 / (2 : ℝ) ^ q ≤ ε := by
  obtain ⟨q, hq⟩ := exists_nat_gt (1 / ε)
  refine ⟨q + 1, by omega, ?_⟩
  have : (q : ℝ) < 2 ^ (q + 1) := by
    have : q < 2 ^ (q + 1) := (Nat.lt_two_pow_self).trans (Nat.pow_lt_pow_right (by norm_num) (by omega))
    exact_mod_cast this
  rw [one_div_le (by positivity) hε]
  linarith

lemma dyadic_node {q i : ℕ} (hi : q ≤ i) :
    ((2 ^ i - 2 ^ (i - q) : ℕ) : ℝ) = (1 - 1 / 2 ^ q) * 2 ^ i := by
  rw [Nat.cast_sub (Nat.pow_le_pow_right (by norm_num) (Nat.sub_le _ _))]
  push_cast
  have : (2 : ℝ) ^ i = 2 ^ q * 2 ^ (i - q) := by rw [← pow_add, Nat.add_sub_cancel' hi]
  rw [this]; field_simp

lemma late_price (h : Cone R) {ε : ℝ} (hε : 0 < ε) : ∃ τ₀ > 0, τ₀ ≤ 1 / 2 ∧ ∀ t, 1 - τ₀ ≤ t → t ≤ 1 →
    R t - R 1 ≤ ε := by
  obtain ⟨δ, δ0, hδ⟩ := Metric.continuousWithinAt_iff.1 (h.cont 1 (right_mem_Icc.2 zero_le_one)) ε hε
  refine ⟨min (δ / 2) (1 / 2), by positivity, min_le_right _ _, fun t ht ht1 => ?_⟩
  have a1 : min (δ / 2) (1 / 2) ≤ δ / 2 := min_le_left _ _
  have a2 : min (δ / 2) (1 / 2) ≤ (1 / 2 : ℝ) := min_le_right _ _
  have q := hδ (x := t) ⟨by linarith, ht1⟩ (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith)
  rw [Real.dist_eq] at q
  linarith [(abs_lt.1 q).2]

/-- **The price constraint is spent in full.** -/
theorem pay_full (h : Best u R) (hu : 0 < u) : pay u R 1 = 1 := by
  refine le_antisymm (pay_int h).2 (le_of_forall_pos_le_add fun η hη => ?_)
  set ε := min 1 (η / 40) with hε
  have ε0 : 0 < ε := by positivity
  have ε1 : ε ≤ 1 := min_le_left _ _
  have ε2 : ε ≤ η / 40 := min_le_right _ _
  obtain ⟨τ₀, τ0, τ1, hτ⟩ := late_price h.1.toCone (half_pos ε0)
  obtain ⟨q, q1, hq⟩ := near_one (show 0 < min τ₀ (ε ^ 3) by positivity)
  set t : ℝ := 1 - 1 / 2 ^ q
  have p0 : (0 : ℝ) < 1 / 2 ^ q := by positivity
  have pa : 1 / (2 : ℝ) ^ q ≤ τ₀ := hq.trans (min_le_left _ _)
  have pb : 1 / (2 : ℝ) ^ q ≤ ε ^ 3 := hq.trans (min_le_right _ _)
  obtain ⟨e, he, i₀, hi₀⟩ := late_setting h hu (t := t) (by linarith) (by linarith) ε0 ε0
    (hτ t (by linarith) (by linarith))
  obtain ⟨M₀, hM₀⟩ := hi₀ (max i₀ q) (le_max_left _ _) _ (dyadic_node (le_max_right i₀ q))
  obtain ⟨M, hM, hM1, rd⟩ := ready h.1.toCone he (K := 2 ^ max i₀ q) (by positivity) M₀
  set W := canon (2 ^ max i₀ q * M) (mesh (2 ^ max i₀ q * M))
  obtain ⟨S, hS, hv⟩ := rd W
  obtain ⟨Y, S', kM, hY, -, hsg, hs, hw, hall⟩ := hM₀ M hM hM1 W
  obtain ⟨b1, b2⟩ := hall S hS hv
  have a := Walk.early_Gam kM hS hY ε0 hsg hs
  have b3 : 4 * (1 - t) / ε ^ 2 ≤ 4 * ε := by
    rw [div_le_iff₀ (by positivity)]
    have : 1 - t = 1 / 2 ^ q := by simp only [t]; ring
    rw [this]; nlinarith
  have b4 := (abs_le.1 b2).2
  have b5 := pay_mono h (show t ∈ Icc (0 : ℝ) 1 from ⟨by linarith, by linarith⟩)
    (right_mem_Icc.2 zero_le_one) (by linarith)
  linarith

/-- Constraint left after time `t`. -/
lemma pay_rest (h : Best u R) (hu : 0 < u) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    1 - pay u R t ≤ u ^ 2 / R 1 ^ 2 * (1 - t) := by
  have c0 := best_last h hu
  obtain ⟨a, i⟩ := pay_sub h ht (right_mem_Icc.2 zero_le_one)
  rw [pay_full h hu] at a
  rw [a]
  refine (intervalIntegral.integral_mono_on ht.2 i (by simp) (g := fun _ => u ^ 2 / R 1 ^ 2)
    fun r hr => ?_).trans (le_of_eq ?_)
  · have := h.1.toCone.anti ⟨ht.1.trans hr.1, hr.2⟩ (right_mem_Icc.2 zero_le_one) hr.2
    gcongr
  · rw [intervalIntegral.integral_const, smul_eq_mul]; ring

/-- **The last part of the score is of smaller order than the time left.** -/
theorem last_small (h : Best u R) (hu : 0 < u) {δ : ℝ} (hδ : 0 < δ) : ∃ τ₀ > 0, τ₀ ≤ 1 / 2 ∧
    ∀ t, 1 - τ₀ ≤ t → t < 1 → ∃ e > 0, ∃ i₀ : ℕ, ∀ i ≥ i₀, ∀ k : ℕ, (k : ℝ) = t * 2 ^ i →
      ∃ M₀ : ℕ, ∀ M ≥ M₀, 0 < M → ∀ {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
        [IsProbabilityMeasure μ] (W : Walk μ (2 ^ i * M) (mesh (2 ^ i * M))) (S : Ω → ℝ), W.Sign S →
        value R - W.score R S ≤ e →
          |∫ ω, S ω * (W.pos (2 ^ i * M) ω - W.pos (k * M) ω) ∂μ| ≤ δ * (1 - t) := by
  have c0 := best_last h hu
  set B := u ^ 2 / R 1 ^ 2 + 1
  have B0 : 0 < B := by positivity
  set a := δ / (B + 6) with ha
  have a0 : 0 < a := by positivity
  have aδ : a * (B + 6) = δ := by rw [ha]; field_simp
  set ε := a ^ 2 with hε
  have ε0 : 0 < ε := by positivity
  obtain ⟨τ₁, τ10, τ11, hτ⟩ := late_price h.1.toCone (half_pos ε0)
  have k0 := kurt_nonneg
  refine ⟨min τ₁ (a * ε ^ 3 / (16 * (kurt + 1))), by positivity, (min_le_left _ _).trans τ11,
    fun t ht ht1 => ?_⟩
  have m1 := min_le_left τ₁ (a * ε ^ 3 / (16 * (kurt + 1)))
  have m2 := min_le_right τ₁ (a * ε ^ 3 / (16 * (kurt + 1)))
  set τ := 1 - t with hτ'
  have τ0 : 0 < τ := by linarith
  have τ1 : τ ≤ a * ε ^ 3 / (16 * (kurt + 1)) := by linarith
  obtain ⟨e, he, i₀, hi₀⟩ := late_setting h hu (t := t) (by linarith) ht1 ε0
    (show 0 < min τ (a ^ 2 * τ) by positivity) (hτ t (by linarith) ht1.le)
  refine ⟨e, he, i₀, fun i hi k hk => ?_⟩
  obtain ⟨M₀, hM₀⟩ := hi₀ i hi k hk
  refine ⟨M₀, fun M hM hM1 {Ω} _ {μ} _ W S hS hv => ?_⟩
  obtain ⟨Y, S', kM, hY, hS', hsg, hs, hw, hall⟩ := hM₀ M hM hM1 W
  obtain ⟨b1, b2⟩ := hall S hS hv
  refine (Walk.last_part kM hS hS' hY ε0 hsg hs a0).trans ?_
  have g1 : 1 - W.Gam S (k * M) ≤ B * τ := by
    have q1 := pay_rest h hu (t := t) ⟨by linarith, ht1.le⟩
    have q2 := (abs_le.1 (b2.trans (min_le_left _ _))).1
    have : B * τ = u ^ 2 / R 1 ^ 2 * (1 - t) + τ := by simp only [B]; rw [hτ']; ring
    linarith
  have t1 : a / 2 * (1 - W.Gam S (k * M)) ≤ a / 2 * (B * τ) := by gcongr
  have t2 : 1 / (2 * a) * (τ * μ.real {ω | |Y ω| ≤ ε}) ≤ a * τ := by
    calc _ ≤ 1 / (2 * a) * (τ * (2 * ε)) := by gcongr
      _ = a * τ := by rw [hε]; field_simp
  have t3 : 1 / (2 * a) * (4 * μ.real {ω | S ω ≠ S' ω}) ≤ 2 * a * τ := by
    calc _ ≤ 1 / (2 * a) * (4 * (a ^ 2 * τ)) := by gcongr; exact b1.trans (min_le_right _ _)
      _ = 2 * a * τ := by field_simp; norm_num
  have t4 : 16 / ε ^ 3 * (τ ^ 2 * kurt) ≤ a * τ := by
    rw [le_div_iff₀ (by positivity)] at τ1
    have : 16 / ε ^ 3 * (τ ^ 2 * kurt) = τ * (τ * (16 * kurt)) / ε ^ 3 := by field_simp
    rw [this, div_le_iff₀ (by positivity)]
    nlinarith
  have fin : δ * τ = a * B * τ + 6 * a * τ := by rw [← aδ]; ring
  have : 0 ≤ a * B * τ := by positivity
  have : 0 ≤ a * τ := by positivity
  rw [fin]
  linarith

end GaussianRounds

#print axioms GaussianRounds.pay_full
#print axioms GaussianRounds.last_small
