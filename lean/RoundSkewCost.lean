import RoundRule
import RoundSkewRate
import RoundLimits
import RoundValue

/-! **Theorem 3 for the training gain.** The best score of a split after `m` rounds has the same leading
loss as the best absolute score, and the best training gain follows. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal Topology

noncomputable section

namespace GaussianRounds

variable {R γ : ℝ → ℝ} {u : ℝ} {m : ℕ}

/-- **Every split of a schedule with `m` rounds loses at least the leading constant over `m`.** -/
theorem split_loss (h : Best u R) (h1 : 0 < R 1) (hγ : Wedge γ)
    (e : ∀ t ∈ Icc (0 : ℝ) 1, R t = tail (R 1) γ t)
    (hc : ∀ t, 0 ≤ t → t < 1 → Gamma R t = pay u R t) {X : ℝ}
    (hX : X < u ^ 2 / 2 * (∫ t in (0 : ℝ)..1, 1 / R t * √(γ t)) ^ 2) :
    ∃ m₀ : ℕ, 0 < m₀ ∧ ∀ m ≥ m₀, ∀ ν ∈ Access.roundOutputs 1 m u, ∀ s : ℝ → ℝ, Measurable s →
      Rule ν (fun x => s (x 0)) → covar ν (fun x => s (x 0)) (fun x => x 0) ≤ total u R - X / m := by
  obtain ⟨m₀, m0, key⟩ := skew_rate h h1 hγ e hc hX
  refine ⟨m₀, m0, fun m hm ν hν s ms rs => ?_⟩
  obtain ⟨N₀, hN₀, p₀, hp₀⟩ := key m hm
  obtain ⟨l, pν⟩ := output_memLp hν
  obtain ⟨θ, hθ⟩ := covar_skew rs
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have E0 := Real.exp_pos |θ|
  obtain ⟨p, hp, p0, P, D, hD, card, near⟩ :=
    ((eventually_ge_atTop p₀).and (schedule_near hN₀ hν (div_pos hε E0))).exists
  obtain ⟨ξ, hξ⟩ := hp₀ p hp p0 _ rfl θ
  have a := near (Real.exp |θ|) (fun x => skew θ (x + ξ)) fun x y => by
    have := skew_lip θ (x + ξ) (y + ξ)
    rwa [add_sub_add_right_eq_sub] at this
  rw [mul_div_cancel₀ _ E0.ne'] at a
  linarith [hξ (seeded _) P D hD card, hθ (fun x => x 0) (l.integrable (by norm_num)) ξ]

/-- For laws with mean zero the best split does at least as well as the absolute score. -/
lemma mean_le_split {ν : Measure (Fin 1 → ℝ)} (h : ν ∈ Access.roundOutputs 1 m u)
    (h0 : ∫ x, x 0 ∂ν = 0) : ∫ x, |x 0| ∂ν ≤ splitBest u m := by
  obtain ⟨l, pν⟩ := output_memLp h
  have ms : Measurable sgn := Measurable.ite measurableSet_Ici measurable_const measurable_const
  have ab : ∀ y, |sgn y| ≤ 1 := fun y => by unfold sgn; split_ifs <;> simp
  have I0 : 0 ≤ ∫ x, |x 0| ∂ν := integral_nonneg fun _ => abs_nonneg _
  have key : ∀ c ∈ Ioo (0 : ℝ) 1, c * ∫ x, |x 0| ∂ν ≤ splitBest u m := fun c hc => by
    have iS : ∫ x, c * sgn (x 0) ∂ν = c * ∫ x, sgn (x 0) ∂ν := integral_const_mul _ _
    have b1 : |∫ x, sgn (x 0) ∂ν| ≤ 1 := by
      have := norm_integral_le_of_norm_le_const (μ := ν) (f := fun x => sgn (x 0)) (C := 1)
        (Eventually.of_forall fun x => ab (x 0))
      simpa using this
    have rs : Rule ν (fun x => c * sgn (x 0)) := by
      refine ⟨by fun_prop, fun x => ?_, ?_⟩
      · rw [abs_mul, abs_of_pos hc.1]
        nlinarith [ab (x 0), hc.1, hc.2]
      · rw [iS, abs_mul, abs_of_pos hc.1]
        nlinarith [hc.1, hc.2, abs_nonneg (∫ x, sgn (x 0) ∂ν)]
    have a := le_splitBest (Access.subset_closureW2 Access.roundOutputs_prob h) (s := fun y => c * sgn y)
      (by fun_prop) rs
    refine le_trans ?_ a
    have g := rs.gap
    have e : ∀ x : Fin 1 → ℝ, c * sgn (x 0) * x 0 = c * |x 0| := fun x => by
      rw [mul_assoc, Walk.sgn_mul]
    unfold covar
    simp only [e] at g ⊢
    rw [h0, mul_zero, sub_zero, integral_const_mul]
    refine le_div_self (mul_nonneg hc.1.le I0) (Real.sqrt_pos.2 g) (Real.sqrt_le_one.2 ?_)
    linarith [sq_nonneg (∫ x, c * sgn (x 0) ∂ν)]
  have lim : Tendsto (fun c : ℝ => c * ∫ x, |x 0| ∂ν) (𝓝[<] 1) (𝓝 (1 * ∫ x, |x 0| ∂ν)) :=
    ((continuous_id.mul continuous_const).tendsto 1).mono_left nhdsWithin_le_nhds
  rw [one_mul] at lim
  refine le_of_tendsto lim ?_
  filter_upwards [Ioo_mem_nhdsLT (zero_lt_one' ℝ)] with c hc
  exact key c hc

/-- **The leading loss for splits**, along an optimal price that satisfies the contact identity. -/
theorem split_limit (h : Best u R) (hu : 0 < u)
    (hc : ∀ t, 0 ≤ t → t < 1 → Gamma R t = pay u R t) :
    Tendsto (fun m : ℕ => (m : ℝ) * (total u R - splitBest u m)) atTop (𝓝 (leading u R)) := by
  have h1 := final_pos h hu hc
  obtain ⟨γ, hγ, e⟩ := cone_tail h.1.toCone
  have I0 := lead_pos h hu h1 hγ e
  rw [lead_eq hγ e]
  set I := ∫ t in (0 : ℝ)..1, 1 / R t * √(γ t)
  have T0 : 0 < total u R := by
    have a := best_gt hu
    obtain ⟨R', h', e'⟩ := exists_best hu
    linarith [h'.2 R h.1]
  refine tendsto_order.2 ⟨fun X hX => ?_, fun X hX => ?_⟩
  · obtain ⟨Y, y1, y2⟩ := exists_between hX
    obtain ⟨m₀, m0, key⟩ := split_loss h h1 hγ e hc y2
    obtain ⟨m₁, hm₁⟩ := exists_nat_gt (Y / total u R)
    filter_upwards [eventually_ge_atTop (max m₀ m₁)] with m hm
    have mp : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
    have m2 : (m₁ : ℝ) ≤ m := by exact_mod_cast (le_max_right _ _).trans hm
    have up : splitBest u m ≤ total u R - Y / m := by
      refine splitBest_le ?_ (key m ((le_max_left _ _).trans hm))
      rw [div_lt_iff₀ T0] at hm₁
      rw [sub_nonneg, div_le_iff₀ mp]
      nlinarith
    refine y1.trans_le ?_
    have := mul_le_mul_of_nonneg_left (by linarith : Y / m ≤ total u R - splitBest u m) mp.le
    rwa [mul_div_cancel₀ _ mp.ne'] at this
  · obtain ⟨Y, y1, y2⟩ := exists_between hX
    obtain ⟨m₁, m1, low⟩ := schedule_gain h hu h1 hγ e hc y1
    filter_upwards [eventually_ge_atTop m₁] with m hm
    have mp : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
    have ge : total u R - Y / m ≤ splitBest u m := by
      obtain ⟨ν, hν, val, mean⟩ := low m hm
      exact val.trans (mean_le_split hν mean)
    refine lt_of_le_of_lt ?_ y2
    have := mul_le_mul_of_nonneg_left (by linarith : total u R - splitBest u m ≤ Y / m) mp.le
    rwa [mul_div_cancel₀ _ mp.ne'] at this

/-- The best training gain with the direction returned by `m` rounds. -/
def gainBest (u : ℝ) (m : ℕ) : ℝ := u ^ 2 + splitBest u m ^ 2

/-- **The leading loss of the training gain.** -/
theorem gain_limit (h : Best u R) (hu : 0 < u)
    (hc : ∀ t, 0 ≤ t → t < 1 → Gamma R t = pay u R t) :
    Tendsto (fun m : ℕ => (m : ℝ) * (u ^ 2 + total u R ^ 2 - gainBest u m)) atTop
      (𝓝 (2 * total u R * leading u R)) := by
  have a := split_limit h hu hc
  refine gainLimit ?_ a
  have b := a.mul tendsto_one_div_atTop_nhds_zero_nat
  rw [mul_zero] at b
  have c := (tendsto_const_nhds (x := total u R)).sub b
  rw [sub_zero] at c
  refine c.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with m hm
  have : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  field_simp
  ring

end GaussianRounds
