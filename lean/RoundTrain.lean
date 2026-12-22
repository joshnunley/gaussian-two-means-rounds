import RoundSkewCost
import RoundMain

/-! **Theorem 3 for the training gain of actual procedures.** The value `gainBest u m` is the limit of
the best training gain of two centers whose difference has the direction returned by `m` rounds. -/

open MeasureTheory ProbabilityTheory Set Filter Matrix
open scoped NNReal Topology ENNReal

noncomputable section

namespace GaussianRounds

open Access.Exposure

variable {R : ℝ → ℝ} {u : ℝ} {m : ℕ} {n d : ℕ → ℕ}

lemma covar_flip {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (S Y : Ω → ℝ) :
    covar μ (fun ω => -S ω) Y = -covar μ S Y := by
  unfold covar
  simp only [neg_mul, integral_neg, neg_sq]
  ring

/-- The contrast of a group is the score of its split. -/
lemma contrast_covar {n d : ℕ} (hn : 0 < n) (X : Matrix (Fin n) (Fin d) ℝ) (Q : Matrix (Fin d) (Fin 1) ℝ)
    {S : Finset (Fin n)} (hS : S.Nonempty) (hc : S.card ≤ Sᶜ.card) : ∃ s : Fin n → ℝ,
      Rule (Access.unif n) s ∧ contrast (rows X) S (column Q) =
        covar (Access.unif n) s fun i => (X * Q) i 0 := by
  classical
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have sum := share_add hn S
  have w0 : 0 < share S := share_pos hn hS
  have wp : share S ≤ share Sᶜ := by
    simp only [share]
    gcongr
  set w := share S with hw
  have mean : ∫ i, (if i ∈ S then (-1 : ℝ) else 1) ∂(Access.unif n) = 1 - 2 * w := by
    have e : ∀ i : Fin n, (if i ∈ S then (-1 : ℝ) else 1) = 1 - 2 * if i ∈ S then 1 else 0 := fun i => by
      split_ifs <;> norm_num
    rw [Access.integral_unif]
    simp only [e]
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_ite_mem, Finset.univ_inter,
      Finset.sum_const, Finset.sum_const, Finset.card_univ, Fintype.card_fin, hw, share]
    simp only [nsmul_eq_mul, mul_one]
    field_simp
  refine ⟨fun i => if i ∈ S then -1 else 1, ⟨measurable_of_countable _, fun i => ?_, ?_⟩, ?_⟩
  · split_ifs <;> simp
  · rw [mean, abs_lt]; constructor <;> linarith
  · have e1 : ∫ i, (if i ∈ S then (-1 : ℝ) else 1) * (X * Q) i 0 ∂(Access.unif n) =
        Inner.inner ℝ (column Q) (middle (rows X)) - 2 * Inner.inner ℝ (column Q) (part (rows X) S) := by
      have e : ∀ i : Fin n, (if i ∈ S then (-1 : ℝ) else 1) * (X * Q) i 0 =
          (X * Q) i 0 - 2 * if i ∈ S then (X * Q) i 0 else 0 := fun i => by split_ifs <;> ring
      rw [Access.integral_unif, middle, part, real_inner_smul_right, real_inner_smul_right, inner_sum,
        inner_sum]
      simp only [e, column_inner]
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_ite_mem, Finset.univ_inter]
      ring
    have e2 : ∫ i, (X * Q) i 0 ∂(Access.unif n) = Inner.inner ℝ (column Q) (middle (rows X)) := by
      rw [Access.integral_unif, middle, real_inner_smul_right, inner_sum]
      simp only [column_inner]
    have pe : share Sᶜ = 1 - w := by linarith
    have e3 : √(1 - (1 - 2 * w) ^ 2) = 2 * √((1 - w) * w) := by
      rw [show 1 - (1 - 2 * w) ^ 2 = 2 ^ 2 * ((1 - w) * w) by ring, Real.sqrt_mul (by norm_num),
        Real.sqrt_sq (by norm_num)]
    have s0 : 0 < √((1 - w) * w) := Real.sqrt_pos.2 (mul_pos (by linarith) w0)
    unfold covar
    rw [mean, e1, e2, e3, contrast, pe, ← hw]
    field_simp
    ring

/-- **No two centers on the line of a direction returned by `m` rounds beat `gainBest u m`**, whatever
the processing, as long as the requests have width `o(d)`. -/
theorem gain_upper (hu : 0 < u) (hg : Access.Growing n d u) (hm : 1 ≤ m) {w : ℕ → ℕ}
    (hw : Tendsto (fun k => (w k : ℝ) / d k) atTop (𝓝 0)) {Ω : ℕ → Type*}
    [∀ k, MeasurableSpace (Ω k)] (μ : ∀ k, Measure (Ω k)) [∀ k, IsProbabilityMeasure (μ k)]
    (P : ∀ k, Access.Procedure (Ω k) (n k) (d k) (w k) 1) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun k => ((μ k).prod (gmat (Fin (n k)) (Fin (d k))))
      {x | ∃ (cp cm : EuclideanSpace ℝ (Fin (d k))) (r : ℝ),
        cp - cm = r • column ((P k).output m x.1 x.2) ∧
          gainBest u m + ε ≤ trained (rows x.2) cp cm}) atTop (𝓝 0) := by
  set H := splitBest u m with hH
  obtain ⟨η, η0, hη⟩ : ∃ η > 0, η + (|H| + η) ^ 2 < H ^ 2 + ε := by
    have c : Continuous fun η : ℝ => η + (|H| + η) ^ 2 := by fun_prop
    have v : (fun η : ℝ => η + (|H| + η) ^ 2) 0 < H ^ 2 + ε := by simp [hε]
    obtain ⟨ρ, r0, hρ⟩ := Metric.eventually_nhds_iff.1 ((c.tendsto 0).eventually (gt_mem_nhds v))
    exact ⟨ρ / 2, half_pos r0, hρ (by rw [Real.dist_eq, sub_zero, abs_of_pos (half_pos r0)]; linarith)⟩
  have mid := middle_limit hu hg η0
  have snd : ∀ k, ((μ k).prod (gmat (Fin (n k)) (Fin (d k))))
      (Prod.snd ⁻¹' {X | η ≤ |‖middle (rows X)‖ ^ 2 - u ^ 2|}) ≤
        gmat (Fin (n k)) (Fin (d k)) {X | η ≤ |‖middle (rows X)‖ ^ 2 - u ^ 2|} := fun k => by
    rw [← univ_prod, Measure.prod_prod, measure_univ, one_mul]
  have lim := (Access.rounds_confined hg hm hw μ P η0).add mid
  rw [add_zero] at lim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds lim (fun _ => bot_le) fun k =>
    (measure_mono (t := {x | ENNReal.ofReal η ≤ Access.distW2 ((P k).fitted m x)
      (Access.roundRegion 1 m u)} ∪ Prod.snd ⁻¹' {X | η ≤ |‖middle (rows X)‖ ^ 2 - u ^ 2|})
      fun x hx => ?_).trans ((measure_union_le _ _).trans (add_le_add le_rfl (snd k)))
  obtain ⟨cp, cm, r, hd, hx⟩ := hx
  by_contra hc
  rw [mem_union, not_or, mem_ofPred_eq, mem_preimage, mem_ofPred_eq, not_le, not_le,
    Access.roundRegion, Access.distW2_closure _ _ Access.roundOutputs_prob, Access.distW2] at hc
  obtain ⟨h, c2⟩ := hc
  obtain ⟨ν, h⟩ := iInf_lt_iff.1 h
  obtain ⟨hν, h⟩ := iInf_lt_iff.1 h
  obtain ⟨l, p⟩ := output_memLp hν
  have hn := hg.pos k
  have := Access.unif_prob hn
  set Q := (P k).output m x.1 x.2
  have oQ : Qᵀ * Q = 1 := (P k).orth _
  have reg := Access.subset_closureW2 Access.roundOutputs_prob hν
  have up : ∀ s, Rule (Access.unif (n k)) s →
      covar (Access.unif (n k)) s (fun i => (x.2 * Q) i 0) ≤ H + η := fun s hs => by
    obtain ⟨s', ms, rs, le⟩ := covar_near (Y := fun i => (x.2 * Q) i) hs (measurable_of_countable _) l η0 h
    exact le.trans (add_le_add (le_splitBest reg ms rs) le_rfl)
  have a := trained_line (x := rows x.2) hn (B := |H| + η) (column_norm oQ) hd fun S hS hc => by
    obtain ⟨s, hs, e⟩ := contrast_covar hn x.2 Q hS hc
    have b1 := up s hs
    have b2 := up (fun i => -s i) ⟨hs.meas.neg, fun i => by rw [abs_neg]; exact hs.le i, by
      rw [integral_neg, abs_neg]; exact hs.mean⟩
    rw [covar_flip] at b2
    rw [e, abs_le]
    constructor <;> linarith [le_abs_self H]
  unfold gainBest at hx
  linarith [(abs_lt.1 c2).2]

/-- Nearly optimal splits of outputs. -/
lemma split_near (u : ℝ) (m : ℕ) {ε : ℝ} (hε : 0 < ε) : ∃ ν ∈ Access.roundOutputs 1 m u, ∃ s : ℝ → ℝ,
    Measurable s ∧ Rule ν (fun x => s (x 0)) ∧
      splitBest u m - ε < covar ν (fun x => s (x 0)) fun x => x 0 := by
  by_contra h
  push Not at h
  obtain ⟨κ, hκ⟩ := output_exists u m
  have pκ := Access.roundOutputs_prob κ hκ
  have : splitBest u m ≤ splitBest u m - ε := by
    refine csSup_le ⟨_, κ, Access.subset_closureW2 Access.roundOutputs_prob hκ, fun _ => 0,
      measurable_const, ⟨measurable_const, fun _ => by simp, by simp⟩, rfl⟩ ?_
    rintro v ⟨ν, hν, s, ms, rs, rfl⟩
    have := hν.1
    exact split_region h hν rs measurable_id Measure.map_id
  linarith

lemma splitBest_nonneg (u : ℝ) (m : ℕ) : 0 ≤ splitBest u m := by
  obtain ⟨κ, hκ⟩ := output_exists u m
  have a := le_splitBest (s := fun _ => 0) (Access.subset_closureW2 Access.roundOutputs_prob hκ)
    measurable_const ⟨measurable_const, fun _ => by simp, by simp⟩
  simpa [covar] using a

/-- **Some deterministic procedures with `m` rounds and one column per request reach `gainBest u m`**
to every fixed accuracy, with probability tending to one. The two centers lie on the line through the
mean with the returned direction, at two fixed distances from the mean. -/
theorem gain_attained (hu : 0 < u) (hg : Access.Growing n d u) (hd : ∀ k, 1 ≤ d k) (m : ℕ) {ε : ℝ}
    (hε : 0 < ε) : ∃ (a b : ℝ) (P : ∀ k, Access.Procedure Unit (n k) (d k) 1 1),
      Tendsto (fun k => gmat (Fin (n k)) (Fin (d k))
        {X | trained (rows X) (middle (rows X) + a • column ((P k).output m () X))
          (middle (rows X) - b • column ((P k).output m () X)) < gainBest u m - ε}) atTop (𝓝 0) := by
  set H := splitBest u m with hH
  have H0 : 0 ≤ H := splitBest_nonneg u m
  set η := ε / (1 + 4 * H)
  have η0 : 0 < η := by positivity
  have ηe : η * (1 + 4 * H) = ε := by simp only [η]; field_simp
  obtain ⟨ν, hν, s, ms, rs, near⟩ := split_near u m η0
  obtain ⟨l, p⟩ := output_memLp hν
  obtain ⟨θ, hθ⟩ := covar_skew rs
  have E0 := Real.exp_pos |θ|
  have δ0 : 0 < η / Real.exp |θ| := by positivity
  obtain ⟨P, hP⟩ := Access.rounds_attained hg hd (Access.subset_closureW2 Access.roundOutputs_prob hν) δ0
  refine ⟨H * Real.exp (-θ), H * Real.exp θ, P, ?_⟩
  have lim := hP.add (middle_limit hu hg η0)
  rw [add_zero] at lim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds lim (fun _ => bot_le) fun k =>
    (measure_mono fun X hX => ?_).trans (measure_union_le _ _)
  by_contra hc
  rw [mem_union, mem_ofPred_eq, mem_ofPred_eq, not_or, not_le, not_le] at hc
  obtain ⟨c1, c2⟩ := hc
  rw [mem_ofPred_eq] at hX
  set Q := (P k).output m () X
  have oQ : Qᵀ * Q = 1 := (P k).orth _
  have hn := hg.pos k
  obtain ⟨ξ, a⟩ := trained_skew (x := rows X) hn (column_norm oQ) H θ
  have lp : Lip 1 fun y => (Real.exp |θ|)⁻¹ * skew θ (y + ξ) := fun x y => by
    have b := skew_lip θ (x + ξ) (y + ξ)
    rw [add_sub_add_right_eq_sub] at b
    rw [← mul_sub, abs_mul, abs_of_pos (inv_pos.2 E0), one_mul, inv_mul_le_iff₀ E0]
    exact b
  have b := lip_near lp l δ0 c1
  rw [integral_const_mul, integral_const_mul, Access.Procedure.fitted, Access.rowLaw] at b
  have ms' : AEStronglyMeasurable (fun x : Fin 1 → ℝ => skew θ (x 0 + ξ))
      ((Access.unif (n k)).map fun i => (X * Q) i) := by
    have : Continuous (skew θ) := (skew_lip θ).short.cont
    exact (this.comp ((continuous_apply 0).add continuous_const)).aestronglyMeasurable
  rw [integral_map (measurable_of_countable _).aemeasurable ms', Access.integral_unif] at b
  simp only [column_inner] at a
  have b' := mul_le_mul_of_nonneg_left b E0.le
  rw [mul_sub, mul_inv_cancel_left₀ E0.ne', mul_inv_cancel_left₀ E0.ne', mul_div_cancel₀ _ E0.ne'] at b'
  have c := hθ (fun x => x 0) (l.integrable (by norm_num)) ξ
  have e := mul_le_mul_of_nonneg_left (show H - 2 * η ≤ _ by linarith : H - 2 * η ≤
    (n k : ℝ)⁻¹ * ∑ i, skew θ ((X * Q) i 0 + ξ)) (by positivity : 0 ≤ 2 * H)
  unfold gainBest at hX
  have := (abs_lt.1 c2).1
  linarith

/-- **Theorem 3 for the training gain**, from the curvature inequality. -/
theorem gain_loss (C : Curvature) (hu : 0 < u) : ∃ R, Best u R ∧
    (∀ R', Best u R' → ∀ t ∈ Icc (0 : ℝ) 1, R' t = R t) ∧ 0 < leading u R ∧
      Tendsto (fun m : ℕ => (m : ℝ) * (u ^ 2 + best u ^ 2 - gainBest u m)) atTop
        (𝓝 (2 * best u * leading u R)) := by
  obtain ⟨R, h, e⟩ := exists_best hu
  have hc := fun t h0 h1 => contact_all C h hu (t := t) h0 h1
  have b := gain_limit h hu hc
  rw [e] at b
  exact ⟨R, h, fun R' h' => best_unique hu h' h, (cost_limit h hu hc).1, b⟩

end GaussianRounds

#print axioms GaussianRounds.gain_upper
#print axioms GaussianRounds.gain_attained
#print axioms GaussianRounds.gain_loss
