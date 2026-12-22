import RoundTrain

/-! **Theorem 3 for procedures that return the two centers.** Every such procedure with `m` rounds is
bounded by `gainBest u m`, and one more round than for the direction suffices to return the centers. -/

open MeasureTheory ProbabilityTheory Set Filter Matrix
open scoped NNReal Topology ENNReal

noncomputable section

namespace GaussianRounds

open Access.Exposure

/-- A procedure that returns two centers, as arbitrary measurable functions of its seed and of the
replies to all its requests. -/
structure Fitter (Ω : Type*) [MeasurableSpace Ω] (n d w : ℕ) where
  run : Access.Procedure Ω n d w 0
  plus : Ω × Access.Reply n d w → EuclideanSpace ℝ (Fin d)
  minus : Ω × Access.Reply n d w → EuclideanSpace ℝ (Fin d)
  plus_meas : Measurable plus
  minus_meas : Measurable minus

/-- Training gain of the centers returned after `m` rounds. -/
def Fitter.gain {Ω : Type*} [MeasurableSpace Ω] {n d w : ℕ} (F : Fitter Ω n d w) (m : ℕ) (ω : Ω)
    (X : Matrix (Fin n) (Fin d) ℝ) : ℝ :=
  trained (rows X) (F.plus (ω, F.run.replies ω X m)) (F.minus (ω, F.run.replies ω X m))

section aim
variable {d : ℕ}

/-- Unit vector in the direction of `v`. -/
def aim (hd : 1 ≤ d) (v : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  if v = 0 then EuclideanSpace.single ⟨0, hd⟩ 1 else ‖v‖⁻¹ • v

lemma aim_norm (hd : 1 ≤ d) (v : EuclideanSpace ℝ (Fin d)) : ‖aim hd v‖ = 1 := by
  unfold aim
  split_ifs with h
  · simp
  · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 h)]

lemma aim_smul (hd : 1 ≤ d) (v : EuclideanSpace ℝ (Fin d)) : v = ‖v‖ • aim hd v := by
  unfold aim
  split_ifs with h
  · rw [h, norm_zero, zero_smul]
  · rw [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.2 h), one_smul]

lemma aim_meas (hd : 1 ≤ d) : Measurable (aim hd) :=
  Measurable.ite (measurableSet_singleton 0) measurable_const (measurable_norm.inv.smul measurable_id)

lemma column_single (q : EuclideanSpace ℝ (Fin d)) : column (single q) = q := rfl

lemma single_meas : Measurable (single : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin 1) ℝ) :=
  measurable_pi_iff.2 fun j => measurable_pi_iff.2 fun _ => by unfold single; fun_prop

lemma column_meas : Measurable (column : Matrix (Fin d) (Fin 1) ℝ → EuclideanSpace ℝ (Fin d)) := by
  refine (WithLp.measurable_toLp 2 _).comp (measurable_pi_iff.2 fun j => ?_)
  exact measurable_entry measurable_id j 0

end aim

section model
variable {Ω : Type*} [MeasurableSpace Ω] {n d w r r' : ℕ}

/-- Procedures with the same requests get the same replies. -/
lemma replies_same (P : Access.Procedure Ω n d w r) (P' : Access.Procedure Ω n d w r') {m : ℕ}
    (h1 : ∀ j < m, P.forward j = P'.forward j) (h2 : ∀ j < m, P.backward j = P'.backward j) (ω : Ω)
    (X : Matrix (Fin n) (Fin d) ℝ) : ∀ j ≤ m, P.replies ω X j = P'.replies ω X j := by
  intro j
  induction j with
  | zero => exact fun _ => rfl
  | succ j ih =>
    intro hj
    simp only [Access.Procedure.replies, Access.Procedure.ahead, Access.Procedure.behind]
    rw [ih (by omega), h1 j hj, h2 j hj]

/-- Nothing is recorded for later rounds. -/
lemma replies_later (P : Access.Procedure Ω n d w r) (ω : Ω) (X : Matrix (Fin n) (Fin d) ℝ) (j : ℕ) :
    ∀ i, j ≤ i → (P.replies ω X j).1 i = 0 ∧ (P.replies ω X j).2 i = 0 := by
  induction j with
  | zero => exact fun _ _ => ⟨rfl, rfl⟩
  | succ j ih =>
    intro i hi
    obtain ⟨a, b⟩ := ih i (by omega)
    have : i ≠ j := by omega
    simp only [Access.Procedure.replies, Access.Procedure.ahead, Access.Procedure.behind,
      Function.update_of_ne this]
    exact ⟨a, b⟩

/-- The direction of the difference of the returned centers. -/
def Fitter.direction (hd : 1 ≤ d) (F : Fitter Ω n d w) : Access.Procedure Ω n d w 1 where
  forward := F.run.forward
  backward := F.run.backward
  frame h := single (aim hd (F.plus h - F.minus h))
  forward_meas := F.run.forward_meas
  backward_meas := F.run.backward_meas
  frame_meas := single_meas.comp ((aim_meas hd).comp (F.plus_meas.sub F.minus_meas))
  orth _ := single_orth (aim_norm hd _)

/-- Return the centers at two distances from the mean, on the line through the mean in the direction
found by `m` rounds. The mean is one product, computed in round `m + 1`. -/
def withMean (P : Access.Procedure Ω n d 1 1) (m : ℕ) (a b : ℝ) : Fitter Ω n d 1 where
  run :=
    { forward := P.forward
      backward := fun j => if j = m then fun _ => Matrix.of fun _ _ => (n : ℝ)⁻¹ else P.backward j
      frame := fun _ => 0
      forward_meas := P.forward_meas
      backward_meas := fun j => by split_ifs; exacts [measurable_const, P.backward_meas j]
      frame_meas := measurable_const
      orth := fun _ => Subsingleton.elim _ _ }
  plus h := column (h.2.2 m) + a • column (P.frame (h.1, Function.update h.2.1 m 0, Function.update h.2.2 m 0))
  minus h := column (h.2.2 m) - b • column (P.frame (h.1, Function.update h.2.1 m 0, Function.update h.2.2 m 0))
  plus_meas := by
    have e : Measurable fun h : Ω × Access.Reply n d 1 =>
        (h.1, Function.update h.2.1 m 0, Function.update h.2.2 m 0) :=
      measurable_fst.prodMk ((Access.Procedure.measurable_update (measurable_fst.comp measurable_snd)
        measurable_const m).prodMk (Access.Procedure.measurable_update
          (measurable_snd.comp measurable_snd) measurable_const m))
    exact (column_meas.comp ((measurable_pi_apply m).comp (measurable_snd.comp measurable_snd))).add
      ((column_meas.comp (P.frame_meas.comp e)).const_smul a)
  minus_meas := by
    have e : Measurable fun h : Ω × Access.Reply n d 1 =>
        (h.1, Function.update h.2.1 m 0, Function.update h.2.2 m 0) :=
      measurable_fst.prodMk ((Access.Procedure.measurable_update (measurable_fst.comp measurable_snd)
        measurable_const m).prodMk (Access.Procedure.measurable_update
          (measurable_snd.comp measurable_snd) measurable_const m))
    exact (column_meas.comp ((measurable_pi_apply m).comp (measurable_snd.comp measurable_snd))).sub
      ((column_meas.comp (P.frame_meas.comp e)).const_smul b)

lemma withMean_gain (P : Access.Procedure Ω n d 1 1) (m : ℕ) (a b : ℝ) (ω : Ω)
    (X : Matrix (Fin n) (Fin d) ℝ) : (withMean P m a b).gain (m + 1) ω X =
      trained (rows X) (middle (rows X) + a • column (P.output m ω X))
        (middle (rows X) - b • column (P.output m ω X)) := by
  set F := withMean P m a b
  have e1 : F.run.replies ω X m = P.replies ω X m := replies_same F.run P (m := m) (fun _ _ => rfl)
    (fun j hj => if_neg hj.ne) ω X m le_rfl
  obtain ⟨z1, z2⟩ := replies_later P ω X m m le_rfl
  have e2 : (F.run.replies ω X (m + 1)).2 m = Xᵀ * Matrix.of fun _ _ => (n : ℝ)⁻¹ := by
    simp only [Access.Procedure.replies, Access.Procedure.ahead, Access.Procedure.behind,
      Function.update_self]
    congr 1
    exact congrFun (if_pos rfl) _
  have e3 : (Function.update (F.run.replies ω X (m + 1)).1 m 0,
      Function.update (F.run.replies ω X (m + 1)).2 m 0) = P.replies ω X m := by
    simp only [Access.Procedure.replies, Access.Procedure.ahead, Access.Procedure.behind,
      Function.update_idem]
    rw [e1]
    refine Prod.ext ?_ ?_
    · rw [← z1]; exact Function.update_eq_self _ _
    · rw [← z2]; exact Function.update_eq_self _ _
  have e4 : column (Xᵀ * Matrix.of fun (_ : Fin n) (_ : Fin 1) => (n : ℝ)⁻¹) = middle (rows X) := by
    ext j
    simp only [column, middle, rows, mul_apply, transpose_apply, of_apply, PiLp.smul_apply,
      WithLp.ofLp_sum, smul_eq_mul]
    rw [← Finset.sum_mul, mul_comm]
    exact congrArg _ (Finset.sum_apply j _ _).symm
  have c1 : F.plus (ω, F.run.replies ω X (m + 1)) = middle (rows X) + a • column (P.output m ω X) := by
    change column ((F.run.replies ω X (m + 1)).2 m) + a • column (P.frame (ω, _)) = _
    rw [e3, e2]; exact congrArg₂ (· + ·) e4 rfl
  have c2 : F.minus (ω, F.run.replies ω X (m + 1)) = middle (rows X) - b • column (P.output m ω X) := by
    change column ((F.run.replies ω X (m + 1)).2 m) - b • column (P.frame (ω, _)) = _
    rw [e3, e2]; exact congrArg₂ (· - ·) e4 rfl
  rw [Fitter.gain, c1, c2]

end model

variable {R : ℝ → ℝ} {u : ℝ} {m : ℕ} {n d : ℕ → ℕ}

/-- **No procedure that returns two centers after `m` rounds beats `gainBest u m`.** -/
theorem centers_upper (hu : 0 < u) (hg : Access.Growing n d u) (hd : ∀ k, 1 ≤ d k) (hm : 1 ≤ m)
    {w : ℕ → ℕ} (hw : Tendsto (fun k => (w k : ℝ) / d k) atTop (𝓝 0)) {Ω : ℕ → Type*}
    [∀ k, MeasurableSpace (Ω k)] (μ : ∀ k, Measure (Ω k)) [∀ k, IsProbabilityMeasure (μ k)]
    (F : ∀ k, Fitter (Ω k) (n k) (d k) (w k)) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun k => ((μ k).prod (gmat (Fin (n k)) (Fin (d k))))
      {x | gainBest u m + ε ≤ (F k).gain m x.1 x.2}) atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (gain_upper hu hg hm hw μ (fun k => (F k).direction (hd k)) hε) (fun _ => bot_le) fun k =>
      measure_mono fun x hx => ?_
  set h := (x.1, (F k).run.replies x.1 x.2 m)
  refine ⟨(F k).plus h, (F k).minus h, ‖(F k).plus h - (F k).minus h‖, ?_, hx⟩
  have e := replies_same ((F k).direction (hd k)) (F k).run (m := m) (fun _ _ => rfl) (fun _ _ => rfl)
    x.1 x.2 m le_rfl
  rw [Access.Procedure.output, e]
  exact aim_smul (hd k) _

/-- **Some deterministic procedures return centers with gain `gainBest u m` after `m + 1` rounds**, to
every fixed accuracy, with one column per request. -/
theorem centers_attained (hu : 0 < u) (hg : Access.Growing n d u) (hd : ∀ k, 1 ≤ d k) (m : ℕ) {ε : ℝ}
    (hε : 0 < ε) : ∃ F : ∀ k, Fitter Unit (n k) (d k) 1,
      Tendsto (fun k => gmat (Fin (n k)) (Fin (d k))
        {X | (F k).gain (m + 1) () X < gainBest u m - ε}) atTop (𝓝 0) := by
  obtain ⟨a, b, P, hP⟩ := gain_attained hu hg hd m hε
  refine ⟨fun k => withMean (P k) m a b, ?_⟩
  simp only [withMean_gain]
  exact hP

/-- **Theorem 3**, from the curvature inequality alone. The reciprocal price `R` of least total cost
exists and is unique, and `leading u R` is positive. The best absolute score of `m` rounds falls short
of `best u` by `leading u R / m` to first order, and the best training gain falls short of
`u ^ 2 + best u ^ 2` by `2 * best u * leading u R / m`. The loss of the training gain has the same first
order when the centers are returned within the budget. By `round_upper`, `round_attained`, `gain_upper`,
`gain_attained`, `centers_upper` and `centers_attained`, the values `roundBest u m` and `gainBest u m`
are the limits for actual procedures. -/
theorem product_rounds (C : Curvature) (hu : 0 < u) : ∃ R, Best u R ∧
    (∀ R', Best u R' → ∀ t ∈ Icc (0 : ℝ) 1, R' t = R t) ∧ 0 < leading u R ∧
      Tendsto (fun m : ℕ => (m : ℝ) * (best u - roundBest u m)) atTop (𝓝 (leading u R)) ∧
      Tendsto (fun m : ℕ => (m : ℝ) * (u ^ 2 + best u ^ 2 - gainBest u m)) atTop
        (𝓝 (2 * best u * leading u R)) ∧
      ∀ Q : ℕ → ℝ, (∀ m, gainBest u m ≤ Q (m + 1)) → (∀ m, Q (m + 1) ≤ gainBest u (m + 1)) →
        Tendsto (fun m : ℕ => ((m : ℝ) + 1) * (u ^ 2 + best u ^ 2 - Q (m + 1))) atTop
          (𝓝 (2 * best u * leading u R)) := by
  obtain ⟨R, h, uniq, L0, lim⟩ := gain_loss C hu
  obtain ⟨R', h', -, -, lim'⟩ := round_loss C hu
  have e : leading u R' = leading u R := by
    obtain ⟨_, g⟩ := cost_limit h hu fun t h0 h1 => contact_all C h hu h0 h1
    obtain ⟨R₀, h₀, e₀⟩ := exists_best hu
    have t : total u R = best u := le_antisymm (e₀ ▸ h.2 R₀ h₀.1) (e₀ ▸ h₀.2 R h.1)
    rw [t] at g
    exact tendsto_nhds_unique lim' g
  rw [e] at lim'
  refine ⟨R, h, uniq, L0, lim', lim, fun Q q1 q2 => explicitCenters lim ?_ q1 q2⟩
  have b := lim.mul tendsto_one_div_atTop_nhds_zero_nat
  rw [mul_zero] at b
  have c := (tendsto_const_nhds (x := u ^ 2 + best u ^ 2)).sub b
  rw [sub_zero] at c
  refine c.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with m hm
  have : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  field_simp
  ring

end GaussianRounds

#print axioms GaussianRounds.centers_upper
#print axioms GaussianRounds.centers_attained
#print axioms GaussianRounds.product_rounds
