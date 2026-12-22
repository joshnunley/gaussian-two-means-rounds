import RoundCost
import RoundFree

/-! **Theorem 3 for the absolute score**, from the curvature inequality alone. The value `roundBest u m`
is the limit of the best score that `m` rounds of matrix products of sublinear width can reach. It is
below `best u` by an explicit positive constant over `m`. -/

open MeasureTheory ProbabilityTheory Set Filter Matrix
open scoped NNReal Topology ENNReal

noncomputable section

namespace GaussianRounds

open Access.Exposure

variable {R : ℝ → ℝ} {u : ℝ} {m : ℕ} {n d : ℕ → ℕ}

/-- A crude bound for the scores of `m` rounds. -/
lemma output_le {ν : Measure (Fin 1 → ℝ)} (h : ν ∈ Access.roundOutputs 1 m u) :
    ∫ x, |x 0| ∂ν ≤ (m + 2) + |u| * 2 := by
  obtain ⟨S, D, hS, hD, rfl⟩ := h
  have mo : Measurable fun x : Access.Input 1 (m + 1) => ∑ j, x.2 j + u • D x := by
    have := hD.meas; fun_prop
  have key : ∀ j : Fin (m + 1), Integrable (fun x : Access.Input 1 (m + 1) => |x.2 j 0|)
      (Access.inputs (m + 1) S) ∧ ∫ x, |x.2 j 0| ∂(Access.inputs (m + 1) S) ≤
        1 + ((S (j + 1) 0 0) - (S j 0 0)) := by
    intro j
    have mp : MeasurePreserving (fun x : Access.Input 1 (m + 1) => x.2 j)
        (Access.inputs (m + 1) S) (Access.gauss (S (j + 1) - S j)) :=
      (measurePreserving_eval (fun j : Fin (m + 1) => Access.gauss (S (j + 1) - S j)) j).comp
        measurePreserving_snd
    have g := gauss_lift (hS.mono j j.2)
    have c0 : 0 ≤ (S (j + 1) - S j) 0 0 := (hS.mono j j.2).diag_nonneg
    have ma : AEStronglyMeasurable (fun x : Fin 1 → ℝ => |x 0|) (Access.gauss (S (j + 1) - S j)) :=
      (measurable_pi_apply 0).abs.aestronglyMeasurable
    set c := ((S (j + 1) - S j) 0 0).toNNReal with hc
    have l : MemLp (fun x : ℝ => x) 2 (gau c) := memLp_id_gaussianReal 2
    have i1 : Integrable (fun x : ℝ => |x|) (gau c) := (l.integrable (by norm_num)).abs
    have i2 : Integrable (fun x : Fin 1 → ℝ => |x 0|) (Access.gauss (S (j + 1) - S j)) := by
      rw [← g.map_eq, integrable_map_measure (by rw [g.map_eq]; exact ma) g.measurable.aemeasurable]
      exact i1
    have v1 : ∫ x, |x 0| ∂(Access.gauss (S (j + 1) - S j)) = ∫ x, |x| ∂(gau c) := by
      rw [← g.map_eq, integral_map g.measurable.aemeasurable (by rw [g.map_eq]; exact ma)]
    have v3 : ∫ x, x ^ 2 ∂(gau c) = (S (j + 1) - S j) 0 0 := by
      have a := variance_fun_id_gaussianReal (μ := 0) (v := c)
      rw [variance_eq_integral measurable_id'.aemeasurable, integral_id_gaussianReal] at a
      simp only [sub_zero] at a
      rw [hc, Real.coe_toNNReal _ c0] at a
      exact a
    have b1 : ∫ x, |x| ∂(gau c) ≤ 1 + (S (j + 1) - S j) 0 0 := by
      have b : ∫ x, |x| ∂(gau c) ≤ ∫ x, (1 + x ^ 2) ∂(gau c) :=
        integral_mono i1 ((integrable_const _).add l.integrable_sq) fun x => by
          simp only; nlinarith [sq_abs x, sq_nonneg (|x| - 1)]
      rw [integral_add (integrable_const _) l.integrable_sq, v3] at b
      simpa using b
    refine ⟨mp.integrable_comp_of_integrable i2, ?_⟩
    have v2 : ∫ x, |x.2 j 0| ∂(Access.inputs (m + 1) S) =
        ∫ x, |x 0| ∂(Access.gauss (S (j + 1) - S j)) := by
      rw [← mp.map_eq, integral_map mp.measurable.aemeasurable (by rw [mp.map_eq]; exact ma)]
    rw [v2, v1]
    simpa only [Matrix.sub_apply] using b1
  have l2 : MemLp (fun x => D x 0) 2 (Access.inputs (m + 1) S) := (memLp_pi_iff.1 hD.sq) 0
  have iD : Integrable (fun x => |D x 0|) (Access.inputs (m + 1) S) := (l2.integrable (by norm_num)).abs
  have bD : ∫ x, |D x 0| ∂(Access.inputs (m + 1) S) ≤ 2 := by
    have a := hD.total fun _ => 1
    have s1 : 0 ≤ S 1 0 0 := by
      have := (hS.mono 0 m.succ_pos).diag_nonneg (i := 0)
      rwa [zero_add, hS.zero, sub_zero] at this
    simp only [dotProduct, mulVec, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
      one_mul, mul_one, Matrix.sub_apply, one_apply_eq] at a
    have b : ∫ x, |D x 0| ∂(Access.inputs (m + 1) S) ≤
        ∫ x, (1 + D x 0 ^ 2) ∂(Access.inputs (m + 1) S) :=
      integral_mono iD ((integrable_const _).add l2.integrable_sq) fun x => by
        simp only; nlinarith [sq_abs (D x 0), sq_nonneg (|D x 0| - 1)]
    rw [integral_add (integrable_const _) l2.integrable_sq] at b
    simp only [integral_const, probReal_univ, smul_eq_mul, mul_one] at b
    linarith
  unfold Access.outputLaw
  rw [integral_map mo.aemeasurable (measurable_pi_apply 0).abs.aestronglyMeasurable]
  have is : Integrable (fun x : Access.Input 1 (m + 1) => ∑ j, |x.2 j 0|) (Access.inputs (m + 1) S) :=
    integrable_finsetSum _ fun j _ => (key j).1
  have io : Integrable (fun x : Access.Input 1 (m + 1) => |u| * |D x 0|) (Access.inputs (m + 1) S) :=
    iD.const_mul _
  refine (integral_mono_of_nonneg (Eventually.of_forall fun x => abs_nonneg _) (is.add io)
    (Eventually.of_forall fun x => ?_)).trans ?_
  · simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul]
    linarith [Finset.abs_sum_le_sum_abs (fun j : Fin (m + 1) => x.2 j 0) Finset.univ]
  · rw [integral_add' is io, integral_finsetSum _ fun j _ => (key j).1, integral_const_mul]
    have a := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => (key j).2
    have t : ∑ j : Fin (m + 1), (1 + ((S (j + 1) 0 0) - (S j 0 0))) = m + 2 := by
      rw [Finset.sum_add_distrib, Fin.sum_univ_eq_sum_range (fun j => S (j + 1) 0 0 - S j 0 0),
        Finset.sum_range_sub (fun j => S j 0 0), hS.one, hS.zero]
      simp; ring
    rw [t] at a
    have := mul_le_mul_of_nonneg_left bD (abs_nonneg u)
    linarith

/-- Every law of the region for `m` rounds has score at most `roundBest u m`. -/
lemma le_roundBest {ν : Measure (Fin 1 → ℝ)} (h : ν ∈ Access.roundRegion 1 m u) :
    ∫ x, |x 0| ∂ν ≤ roundBest u m := by
  refine le_csSup ⟨(m + 2) + |u| * 2, ?_⟩ ⟨ν, h, rfl⟩
  rintro v ⟨κ, hκ, rfl⟩
  exact region_le (fun _ h => output_le h) hκ

/-- The region for `m` rounds is not empty. -/
lemma output_exists (u : ℝ) (m : ℕ) : ∃ ν, ν ∈ Access.roundOutputs 1 m u := by
  have hS := even_schedule m.succ_pos
  have pos : ∀ (j : ℕ) (a : Fin 1 → ℝ), j ≤ m + 1 → 0 ≤ a ⬝ᵥ (1 - even (m + 1) j) *ᵥ a := by
    intro j a hj
    have e : (1 : Matrix (Fin 1) (Fin 1) ℝ) - even (m + 1) j =
        (1 - (j : ℝ) / (m + 1 : ℕ)) • 1 := by
      unfold even; rw [sub_smul, one_smul]
    have c : (j : ℝ) / (m + 1 : ℕ) ≤ 1 := (div_le_one (by positivity)).2 (by exact_mod_cast hj)
    rw [e]
    simp only [dotProduct, mulVec, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
      Matrix.smul_apply, one_apply_eq, smul_eq_mul, mul_one]
    nlinarith [mul_nonneg (sub_nonneg.2 c) (sq_nonneg (a 0))]
  have z : ∀ a : Fin 1 → ℝ, a ⬝ᵥ (0 : Fin 1 → ℝ) = 0 := fun a => dotProduct_zero a
  refine ⟨_, even (m + 1), fun _ => 0, hS, ⟨measurable_const, MemLp.zero, fun a => ?_,
    fun j hj a => ?_⟩, rfl⟩
  · simp only [z]
    simpa using pos 1 a (by omega)
  · have e : ((Access.inputs (m + 1) (even (m + 1)))[fun _ => (0 : Fin 1 → ℝ) |
        Access.before 1 (m + 1) j]) = 0 := condExp_zero
    rw [e]
    simpa using pos (j + 1) a hj

/-- **No procedure with `m` rounds beats `roundBest u m`**, whatever its processing, as long as its
requests have width `o(d)`. -/
theorem round_upper (hg : Access.Growing n d u) (hm : 1 ≤ m) {w : ℕ → ℕ}
    (hw : Tendsto (fun k => (w k : ℝ) / d k) atTop (𝓝 0)) {Ω : ℕ → Type*}
    [∀ k, MeasurableSpace (Ω k)] (μ : ∀ k, Measure (Ω k)) [∀ k, IsProbabilityMeasure (μ k)]
    (P : ∀ k, Access.Procedure (Ω k) (n k) (d k) (w k) 1) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun k => ((μ k).prod (gmat (Fin (n k)) (Fin (d k))))
      {x | roundBest u m + ε ≤ absScore (x.2 * (P k).output m x.1 x.2)}) atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (Access.rounds_confined hg hm hw μ P (half_pos hε)) (fun _ => bot_le) fun k =>
      measure_mono fun x hx => ?_
  rw [mem_ofPred_eq] at hx ⊢
  by_contra h
  rw [not_le, Access.roundRegion, Access.distW2_closure _ _ Access.roundOutputs_prob,
    Access.distW2] at h
  obtain ⟨ν, h⟩ := iInf_lt_iff.1 h
  obtain ⟨hν, h⟩ := iInf_lt_iff.1 h
  obtain ⟨l, p⟩ := output_memLp hν
  have lp : Lip 1 fun x : ℝ => -|x| := fun x y => by
    rw [show -|x| - -|y| = -(|x| - |y|) by ring, abs_neg]; exact lip_abs x y
  have a := lip_near lp l (half_pos hε) h
  simp only [integral_neg] at a
  rw [Access.Procedure.fitted, ← absScore_eq] at a
  linarith [le_roundBest (Access.subset_closureW2 Access.roundOutputs_prob hν)]

/-- **Some deterministic procedures with `m` rounds and one column per request reach `roundBest u m`**
to every fixed accuracy, with probability tending to one. -/
theorem round_attained (hg : Access.Growing n d u) (hd : ∀ k, 1 ≤ d k) (m : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ P : ∀ k, Access.Procedure Unit (n k) (d k) 1 1,
      Tendsto (fun k => gmat (Fin (n k)) (Fin (d k))
        {X | absScore (X * (P k).output m () X) < roundBest u m - ε}) atTop (𝓝 0) := by
  obtain ⟨ν, hν, v⟩ : ∃ ν ∈ Access.roundOutputs 1 m u, roundBest u m - ε / 2 < ∫ x, |x 0| ∂ν := by
    by_contra h
    push Not at h
    obtain ⟨κ, hκ⟩ := output_exists u m
    have : roundBest u m ≤ roundBest u m - ε / 2 := by
      refine csSup_le ⟨_, κ, Access.subset_closureW2 Access.roundOutputs_prob hκ, rfl⟩ ?_
      rintro v ⟨ν, hν, rfl⟩
      exact region_le h hν
    linarith
  obtain ⟨l, p⟩ := output_memLp hν
  obtain ⟨P, hP⟩ := Access.rounds_attained hg hd (Access.subset_closureW2 Access.roundOutputs_prob hν)
    (half_pos hε)
  refine ⟨P, tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hP
    (fun _ => bot_le) fun k => measure_mono fun X hX => ?_⟩
  rw [mem_ofPred_eq] at hX ⊢
  by_contra hw
  have a := moment_near l (half_pos hε) (not_le.1 hw)
  rw [Access.Procedure.fitted, ← absScore_eq] at a
  linarith

/-- **Theorem 3 for the absolute score.** The reciprocal price `R` of least total cost exists and is
unique, the constant `leading u R` is positive, and the best score of `m` rounds falls short of the
unrestricted optimum `best u` by this constant over `m`, to first order. -/
theorem round_loss (H : Curvature) (hu : 0 < u) :
    ∃ R, Best u R ∧ (∀ R', Best u R' → ∀ t ∈ Icc (0 : ℝ) 1, R' t = R t) ∧ 0 < leading u R ∧
      Tendsto (fun m : ℕ => (m : ℝ) * (best u - roundBest u m)) atTop (𝓝 (leading u R)) := by
  obtain ⟨R, h, e⟩ := exists_best hu
  obtain ⟨a, b⟩ := cost_limit h hu fun t h0 h1 => contact_all H h hu h0 h1
  rw [e] at b
  exact ⟨R, h, fun R' h' => best_unique hu h' h, a, b⟩

end GaussianRounds

#print axioms GaussianRounds.optimization
#print axioms GaussianRounds.round_upper
#print axioms GaussianRounds.round_attained
#print axioms GaussianRounds.round_loss
