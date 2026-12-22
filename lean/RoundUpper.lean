import RoundGain

/-! Weak duality. A displacement that meets the cost bound at every price collects at most the
optimal value. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal Topology Interval ENNReal

set_option linter.unusedSectionVars false

noncomputable section

namespace GaussianRounds

variable {R : ℝ → ℝ} {u : ℝ}

namespace Walk
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} {N : ℕ} {d : ℕ → ℝ≥0}

/-- Cost of a displacement at increasing prices `k`. The first price is paid for the second moment.
Each increase of the price is paid for the mean square error of the prediction one step later. -/
def cost (W : Walk μ N d) (k : ℕ → ℝ) (D : Ω → ℝ) : ℝ :=
  k 0 * ∫ ω, D ω ^ 2 ∂μ +
    ∑ j ∈ Finset.range N, (k (j + 1) - k j) * ∫ ω, (D ω - (μ[D|W.G (j + 1)]) ω) ^ 2 ∂μ

variable {W : Walk μ N d} {S D : Ω → ℝ} [IsProbabilityMeasure μ]

/-- Prediction preserves products with known square integrable variables. -/
lemma cond_mul {m : MeasurableSpace Ω} (hm : m ≤ mΩ) {f g : Ω → ℝ} (hf : MemLp f 2 μ)
    (hg : MemLp g 2 μ) (hgm : StronglyMeasurable[m] g) :
    ∫ ω, g ω * f ω ∂μ = ∫ ω, g ω * (μ[f|m]) ω ∂μ := by
  have h1 : Integrable (g * f) μ := hg.integrable_mul hf
  have h2 := condExp_mul_of_stronglyMeasurable_left hgm h1 (hf.integrable (by norm_num))
  have h3 := integral_condExp (μ := μ) hm (f := g * f)
  rw [integral_congr_ae h2] at h3
  exact h3.symm

/-- Mean square prediction of a square integrable variable. -/
def power (W : Walk μ N d) (T : Ω → ℝ) (j : ℕ) : ℝ := ∫ ω, (μ[T|W.G j]) ω ^ 2 ∂μ

/-- **Quadratic duality** along the walk, with a price `a` of its own for the initial prediction. -/
theorem dual_start {T : Ω → ℝ} (mS : MemLp T 2 μ) (hD : MemLp D 2 μ) (hm : Measurable[W.G N] D)
    {k : ℕ → ℝ} (hk : ∀ j, 0 < k j) {a : ℝ} (ha : 0 < a) :
    2 * ∫ ω, T ω * D ω ∂μ ≤ a * ∫ ω, D ω ^ 2 ∂μ +
      (k 0 - a) * ∫ ω, (D ω - (μ[D|W.G 0]) ω) ^ 2 ∂μ +
      ∑ j ∈ Finset.range N, (k (j + 1) - k j) * ∫ ω, (D ω - (μ[D|W.G (j + 1)]) ω) ^ 2 ∂μ +
      (1 / a * W.power T 0 + ∑ i ∈ Finset.range N, 1 / k i * (W.power T (i + 1) - W.power T i)) := by
  set E : ℕ → Ω → ℝ := fun j => μ[D|W.G j]
  set P : ℕ → Ω → ℝ := fun j => μ[T|W.G j]
  have mE : ∀ j, MemLp (E j) 2 μ := fun j => hD.condExp (by norm_num)
  have sE : ∀ j, StronglyMeasurable[W.G j] (E j) := fun j => stronglyMeasurable_condExp
  have mP : ∀ j, MemLp (P j) 2 μ := fun j => mS.condExp (by norm_num)
  have sP : ∀ j, StronglyMeasurable[W.G j] (P j) := fun j => stronglyMeasurable_condExp
  -- all pairings with predictions
  have dE : ∀ (g : Ω → ℝ) j, MemLp g 2 μ → StronglyMeasurable[W.G j] g →
      ∫ ω, g ω * D ω ∂μ = ∫ ω, g ω * E j ω ∂μ := fun g j h1 h2 => cond_mul (W.le j) hD h1 h2
  have dP : ∀ (g : Ω → ℝ) j, MemLp g 2 μ → StronglyMeasurable[W.G j] g →
      ∫ ω, g ω * T ω ∂μ = ∫ ω, g ω * P j ω ∂μ := fun g j h1 h2 => cond_mul (W.le j) mS h1 h2
  have ip : ∀ {f g : Ω → ℝ}, MemLp f 2 μ → MemLp g 2 μ → Integrable (fun ω => f ω * g ω) μ :=
    fun hf hg => hf.integrable_mul hg
  have cm : ∀ f g : Ω → ℝ, ∫ ω, f ω * g ω ∂μ = ∫ ω, g ω * f ω ∂μ := fun f g => by
    simp only [mul_comm]
  set x : ℕ → ℝ := fun j => ∫ ω, P j ω * E j ω ∂μ
  set e : ℕ → ℝ := fun j => ∫ ω, E j ω * E j ω ∂μ
  set v := ∫ ω, D ω ^ 2 ∂μ
  have cross : ∀ j, ∫ ω, P (j + 1) ω * E j ω ∂μ = x j := fun j => by
    rw [cm, ← dP _ (j + 1) (mE j) ((sE j).mono (W.mono j.le_succ)), dP _ j (mE j) (sE j), cm]
  have cross' : ∀ j, ∫ ω, P j ω * E (j + 1) ω ∂μ = x j := fun j => by
    rw [← dE _ (j + 1) (mP j) ((sP j).mono (W.mono j.le_succ)), dE _ j (mP j) (sP j)]
  have crossE : ∀ j, ∫ ω, E j ω * E (j + 1) ω ∂μ = e j := fun j => by
    rw [← dE _ (j + 1) (mE j) ((sE j).mono (W.mono j.le_succ)), dE _ j (mE j) (sE j)]
  -- mean square errors of the predictions
  have res : ∀ j, ∫ ω, (D ω - E j ω) ^ 2 ∂μ = v - e j := fun j => by
    have q : ∀ ω, (D ω - E j ω) ^ 2 = D ω ^ 2 - 2 * (E j ω * D ω) + E j ω * E j ω := fun ω => by ring
    simp only [q]
    have i1 : Integrable (fun ω => D ω ^ 2 - 2 * (E j ω * D ω)) μ :=
      hD.integrable_sq.sub ((ip (mE j) hD).const_mul 2)
    rw [integral_add i1 (ip (mE j) (mE j)), integral_sub hD.integrable_sq
      ((ip (mE j) hD).const_mul 2), integral_const_mul, dE _ j (mE j) (sE j)]
    ring
  -- one step
  have young : ∀ (a b : Ω → ℝ) (c : ℝ), 0 < c → MemLp a 2 μ → MemLp b 2 μ →
      2 * ∫ ω, a ω * b ω ∂μ ≤ c * ∫ ω, b ω * b ω ∂μ + 1 / c * ∫ ω, a ω * a ω ∂μ := by
    intro a b c hc ha hb
    rw [← integral_const_mul, ← integral_const_mul, ← integral_const_mul,
      ← integral_add ((ip hb hb).const_mul _) ((ip ha ha).const_mul _)]
    refine integral_mono ((ip ha hb).const_mul _)
      (((ip hb hb).const_mul _).add ((ip ha ha).const_mul _)) fun ω => ?_
    have : 0 ≤ c * (b ω - 1 / c * a ω) ^ 2 := by positivity
    have q : c * (b ω - 1 / c * a ω) ^ 2 =
        c * (b ω * b ω) + 1 / c * (a ω * a ω) - 2 * (a ω * b ω) := by field_simp; ring
    simp only; linarith
  have crossP : ∀ j, ∫ ω, P j ω * P (j + 1) ω ∂μ = W.power T j := fun j => by
    rw [← dP _ (j + 1) (mP j) ((sP j).mono (W.mono j.le_succ)), dP _ j (mP j) (sP j)]
    simp only [power, P, pow_two]
  have g2 : ∀ j, ∫ ω, P j ω * P j ω ∂μ = W.power T j := fun j => by
    simp only [power, P, pow_two]
  have step : ∀ j, 2 * (x (j + 1) - x j) ≤ k j * (e (j + 1) - e j) +
      1 / k j * (W.power T (j + 1) - W.power T j) := fun j => by
    have a := young (fun ω => P (j + 1) ω - P j ω) (fun ω => E (j + 1) ω - E j ω) (k j) (hk j)
      ((mP _).sub (mP _)) ((mE _).sub (mE _))
    have q1 : ∫ ω, (P (j + 1) ω - P j ω) * (E (j + 1) ω - E j ω) ∂μ = x (j + 1) - x j := by
      have q : ∀ ω, (P (j + 1) ω - P j ω) * (E (j + 1) ω - E j ω) = P (j + 1) ω * E (j + 1) ω -
          P (j + 1) ω * E j ω - (P j ω * E (j + 1) ω - P j ω * E j ω) := fun ω => by ring
      simp only [q]
      have i1 : Integrable (fun ω => P (j + 1) ω * E (j + 1) ω - P (j + 1) ω * E j ω) μ :=
        (ip (mP _) (mE _)).sub (ip (mP _) (mE _))
      have i2 : Integrable (fun ω => P j ω * E (j + 1) ω - P j ω * E j ω) μ :=
        (ip (mP _) (mE _)).sub (ip (mP _) (mE _))
      rw [integral_sub i1 i2, integral_sub (ip (mP _) (mE _)) (ip (mP _) (mE _)),
        integral_sub (ip (mP _) (mE _)) (ip (mP _) (mE _)), cross, cross']
      ring
    have q2 : ∫ ω, (E (j + 1) ω - E j ω) * (E (j + 1) ω - E j ω) ∂μ = e (j + 1) - e j := by
      have q : ∀ ω, (E (j + 1) ω - E j ω) * (E (j + 1) ω - E j ω) = E (j + 1) ω * E (j + 1) ω -
          2 * (E j ω * E (j + 1) ω) + E j ω * E j ω := fun ω => by ring
      simp only [q]
      have i1 : Integrable (fun ω => E (j + 1) ω * E (j + 1) ω - 2 * (E j ω * E (j + 1) ω)) μ :=
        (ip (mE _) (mE _)).sub ((ip (mE _) (mE _)).const_mul 2)
      rw [integral_add i1 (ip (mE _) (mE _)), integral_sub (ip (mE _) (mE _))
        ((ip (mE _) (mE _)).const_mul 2), integral_const_mul, crossE]
      ring
    have q3 : ∫ ω, (P (j + 1) ω - P j ω) * (P (j + 1) ω - P j ω) ∂μ =
        W.power T (j + 1) - W.power T j := by
      have q : ∀ ω, (P (j + 1) ω - P j ω) * (P (j + 1) ω - P j ω) = P (j + 1) ω * P (j + 1) ω -
          2 * (P j ω * P (j + 1) ω) + P j ω * P j ω := fun ω => by ring
      simp only [q]
      have i1 : Integrable (fun ω => P (j + 1) ω * P (j + 1) ω - 2 * (P j ω * P (j + 1) ω)) μ :=
        (ip (mP _) (mP _)).sub ((ip (mP _) (mP _)).const_mul 2)
      rw [integral_add i1 (ip (mP _) (mP _)), integral_sub (ip (mP _) (mP _))
        ((ip (mP _) (mP _)).const_mul 2), integral_const_mul, crossP, g2, g2]
      ring
    rw [q1, q2, q3] at a
    exact a
  have first : 2 * x 0 ≤ a * e 0 + 1 / a * W.power T 0 := by
    have b := young (P 0) (E 0) a ha (mP 0) (mE 0)
    rwa [g2] at b
  have eN : e N = v := by
    have : E N = D := condExp_of_stronglyMeasurable (W.le N) hm.stronglyMeasurable
      (hD.integrable (by norm_num))
    simp only [e, v, this, pow_two]
  have xN : ∫ ω, T ω * D ω ∂μ = x N := by
    have : E N = D := condExp_of_stronglyMeasurable (W.le N) hm.stronglyMeasurable
      (hD.integrable (by norm_num))
    rw [cm, dP _ N hD hm.stronglyMeasurable, cm]
    simp only [x, this]
  have sum : ∀ n, 2 * x n ≤ a * e 0 + ∑ j ∈ Finset.range n, k j * (e (j + 1) - e j) +
      (1 / a * W.power T 0 +
        ∑ j ∈ Finset.range n, 1 / k j * (W.power T (j + 1) - W.power T j)) := by
    intro n
    induction n with
    | zero => simpa using first
    | succ n ih => rw [Finset.sum_range_succ, Finset.sum_range_succ]; linarith [step n]
  have ab : ∀ n, a * e 0 + ∑ j ∈ Finset.range n, k j * (e (j + 1) - e j) + k n * (v - e n) =
      a * v + (k 0 - a) * (v - e 0) +
        ∑ j ∈ Finset.range n, (k (j + 1) - k j) * (v - e (j + 1)) := by
    intro n
    induction n with
    | zero => simp; ring
    | succ n ih => rw [Finset.sum_range_succ, Finset.sum_range_succ]; linarith
  have c1 := ab N
  rw [eN, sub_self, mul_zero, add_zero] at c1
  have res' : ∀ j, ∫ ω, (D ω - (μ[D|W.G j]) ω) ^ 2 ∂μ = v - e j := res
  simp only [res']
  rw [xN, ← c1]
  exact sum N

/-- Quadratic duality at one sequence of prices. -/
theorem dual_two {T : Ω → ℝ} (mS : MemLp T 2 μ) (hD : MemLp D 2 μ) (hm : Measurable[W.G N] D)
    {k : ℕ → ℝ} (hk : ∀ j, 0 < k j) : 2 * ∫ ω, T ω * D ω ∂μ ≤ W.cost k D +
      (1 / k 0 * W.power T 0 + ∑ i ∈ Finset.range N, 1 / k i * (W.power T (i + 1) - W.power T i)) := by
  have a := dual_start mS hD hm hk (hk 0)
  rw [sub_self, zero_mul, add_zero] at a
  exact a

lemma power_sign (h : W.Sign S) (j : ℕ) : W.power S j = W.Gam S j := by
  refine integral_congr_ae ?_
  filter_upwards [pred_ae h j] with ω hω
  rw [hω]

/-- Duality for signs. -/
theorem dual (h : W.Sign S) (hD : MemLp D 2 μ) (hm : Measurable[W.G N] D) {k : ℕ → ℝ}
    (hk : ∀ j, 0 < k j) : 2 * ∫ ω, S ω * D ω ∂μ ≤ W.cost k D +
      (1 / k 0 * W.Gam S 0 + ∑ i ∈ Finset.range N, 1 / k i * (W.Gam S (i + 1) - W.Gam S i)) := by
  have a := dual_two (MemLp.of_bound h.meas'.aestronglyMeasurable 1 (Eventually.of_forall h.le))
    hD hm hk
  simpa only [power_sign h] using a

/-- The absolute score of a displacement against the score of its sign. -/
theorem abs_le_score {β : ℝ → ℝ} (hN : 0 < N) (hD : MemLp D 2 μ) (hm : Measurable[W.G N] D)
    (hβ : ∀ j, 0 < β (node N j)) {δ : ℝ} (d0 : 0 ≤ δ)
    (hδ : ∀ j < N, β (node N j) ≤ β (node N (j + 1)) + δ) : ∃ S, W.Sign S ∧
      ∫ ω, |W.pos N ω + D ω| ∂μ ≤ W.score β S + W.cost (fun j => 1 / β (node N j)) D / 2 + δ / 2 := by
  set S : Ω → ℝ := fun ω => sgn (W.pos N ω + D ω)
  have hS : W.Sign S := sgn_sign ((pos_meas le_rfl).add hm)
  refine ⟨S, hS, ?_⟩
  have iP : Integrable (W.pos N) μ := (pos_memLp le_rfl).integrable (by norm_num)
  have iD : Integrable D μ := hD.integrable (by norm_num)
  have a1 : ∫ ω, |W.pos N ω + D ω| ∂μ = ∫ ω, S ω * W.pos N ω ∂μ + ∫ ω, S ω * D ω ∂μ := by
    rw [← integral_add (sign_int hS iP) (sign_int hS iD)]
    refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
    simp only [S]
    rw [← mul_add, sgn_mul]
  have a2 := dual hS hD hm (k := fun j => 1 / β (node N j)) fun j => one_div_pos.2 (hβ j)
  simp only [one_div_one_div] at a2
  have a3 : ∑ i ∈ Finset.range N, β (node N i) * (W.Gam S (i + 1) - W.Gam S i) ≤
      ∑ i ∈ Finset.range N, (β (node N (i + 1)) + δ) * (W.Gam S (i + 1) - W.Gam S i) :=
    Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_right (hδ i (Finset.mem_range.1 hi))
      (sub_nonneg.2 (Gam_mono hS i.le_succ))
  have a4 : ∑ i ∈ Finset.range N, (β (node N (i + 1)) + δ) * (W.Gam S (i + 1) - W.Gam S i) =
      ∑ i ∈ Finset.range N, β (node N (i + 1)) * (W.Gam S (i + 1) - W.Gam S i) +
        δ * (W.Gam S N - W.Gam S 0) := by
    rw [← Finset.sum_range_sub (W.Gam S), Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  have a5 : ∀ n, β (node N 0) * W.Gam S 0 +
      ∑ i ∈ Finset.range n, β (node N (i + 1)) * (W.Gam S (i + 1) - W.Gam S i) =
      ∑ i ∈ Finset.range n, (β (node N i) - β (node N (i + 1))) * W.Gam S i +
        β (node N n) * W.Gam S n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih => rw [Finset.sum_range_succ, Finset.sum_range_succ]; linarith
  have gN := Gam_end hS hS.meas
  have a6 := a5 N
  rw [gN, node_end hN, mul_one] at a6
  have g0 := Gam_nonneg (W := W) S 0
  have a7 : δ * (W.Gam S N - W.Gam S 0) ≤ δ := by
    rw [gN]
    nlinarith
  rw [a1]
  unfold score load
  linarith

end Walk

/-- **A single price that nearly prices the absolute moment.** For an admissible `R` there is an
admissible price, linear between the times `j / K`, with at most the budget of `R`, for which every
displacement on some refinement of the grid gains at most half its cost over the value of `R`. -/
theorem price_test.{v} (hR : Rate R) {ε : ℝ} (hε : 0 < ε) : ∃ (β : ℝ → ℝ) (K : ℕ), Cone β ∧ 0 < β 1 ∧
    0 < K ∧ ∫ t in (0 : ℝ)..1, 1 / chord β K t ≤ ∫ t in (0 : ℝ)..1, 1 / R t ∧ ∃ M : ℕ, 0 < M ∧
      ∀ {Ω : Type v} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
        (W : Walk μ (K * M) (mesh (K * M))) (D : Ω → ℝ), Measurable[W.G (K * M)] D → MemLp D 2 μ →
          ∫ ω, |W.pos (K * M) ω + D ω| ∂μ ≤
            value R + W.cost (fun j => 1 / chord β K (node (K * M) j)) D / 2 + ε := by
  have cone := hR.toCone
  set β : ℝ → ℝ := fun t => R t + ε / 4
  have hβ : Cone β := by
    have c : Cone fun _ : ℝ => ε / 4 := ⟨concaveOn_const _ (convex_Icc 0 1), fun _ _ _ _ _ => le_rfl,
      continuousOn_const, by positivity⟩
    exact cone.add c
  have m1 := right_mem_Icc.2 (zero_le_one (α := ℝ))
  have β1 : 0 < β 1 := by have := cone.last; simp only [β]; linarith
  obtain ⟨K, hK⟩ := le_chord hβ (δ := ε / 4) (by positivity)
  set L := K + 1
  have hL : 0 < L := K.succ_pos
  have lo : ∀ t ∈ Icc (0 : ℝ) 1, R t ≤ chord β L t := fun t ht => by
    have := hK L (by omega) hL t ht
    simp only [β] at this ⊢; linarith
  have hi : ∀ t ∈ Icc (0 : ℝ) 1, chord β L t ≤ R t + ε / 4 := fun t ht => (chord_le hβ hL ht).1
  have ps : ∀ t ∈ Icc (0 : ℝ) 1, 0 < chord β L t := fun t ht =>
    (β1.trans_le (hβ.anti (node_mem _ _) m1 (node_mem _ _).2)).trans_le (chord_le hβ hL ht).2
  have a4 : ∫ t in (0 : ℝ)..1, 1 / chord β L t ≤ ∫ t in (0 : ℝ)..1, 1 / R t := by
    by_cases hc : IntervalIntegrable (fun t => 1 / chord β L t) volume 0 1
    · refine intervalIntegral.integral_mono_on_of_le_Ioo zero_le_one hc hR.inv fun t ht => ?_
      exact one_div_le_one_div_of_le (hR.pos t (Ioo_subset_Ico_self ht)) (lo t (Ioo_subset_Icc_self ht))
    · rw [intervalIntegral.integral_undef hc]
      have := inv_ge hR
      have p := hR.pos 0 ⟨le_rfl, one_pos⟩
      exact le_trans (by positivity) this
  -- a fine grid
  have b0 : 0 ≤ β 0 := hβ.nonneg (left_mem_Icc.2 zero_le_one)
  obtain ⟨M, hM⟩ := exists_nat_gt (4 * β 0 / ε)
  refine ⟨β, L, hβ, β1, hL, a4, M + 1, M.succ_pos, ?_⟩
  obtain ⟨N, hNe⟩ : ∃ N, N = L * (M + 1) := ⟨_, rfl⟩
  rw [← hNe]
  intro Ω _ μ _ W D hDm hD
  have hN : 0 < N := by rw [hNe]; positivity
  obtain ⟨S, hS, hs⟩ := Walk.abs_le_score (W := W) (β := chord β L) (δ := ε / 4) hN hD hDm
    (fun j => ps _ (node_mem _ _)) (by positivity) fun j hj => by
      have a := chord_step (β := β) hL M.succ_pos (hNe ▸ hj)
      rw [← hNe] at a
      have b : slope β L (j / (M + 1)) * (1 / (N : ℕ)) ≤ ε / 4 := by
        have hN' : (0 : ℝ) < N := by exact_mod_cast hN
        have b1 : slope β L (j / (M + 1)) ≤ L * β 0 := by
          unfold slope
          have q1 := hβ.le_zero (node_mem L (j / (M + 1)))
          have q2 := hβ.nonneg (node_mem L (j / (M + 1) + 1))
          gcongr; linarith
        rw [mul_one_div, div_le_iff₀ hN']
        refine b1.trans ?_
        have b2 : β 0 ≤ ε / 4 * ((M : ℝ) + 1) := by
          rw [div_lt_iff₀ hε] at hM; linarith
        have b3 : (N : ℝ) = L * ((M : ℝ) + 1) := by rw [hNe]; push_cast; ring
        rw [b3]
        have : (0 : ℝ) ≤ L := by positivity
        nlinarith
      linarith
  have a2 := Walk.score_le_score (W := W) (β := chord β L) (β' := R) hN hS fun k _ => hi _ (node_mem _ _)
  have a3 := score_le_value cone hN W hS
  linarith

/-- **Laws that pass every price test.** For every admissible reciprocal price that is linear between
the times `j / K` and positive at the end, and every refinement of that grid, the law is that of a
Gaussian walk plus a displacement whose cost is at most the budget up to `ε`. -/
def Priced (u : ℝ) (ν : Measure ℝ) : Prop := ∀ (β : ℝ → ℝ) (K : ℕ), Cone β → 0 < β 1 → 0 < K →
  ∀ ε > 0, ∀ M > 0, ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω)
    (_ : IsProbabilityMeasure μ) (W : Walk μ (K * M) (mesh (K * M))) (D : Ω → ℝ),
      Measurable[W.G (K * M)] D ∧ MemLp D 2 μ ∧ μ.map (fun ω => W.pos (K * M) ω + D ω) = ν ∧
        W.cost (fun j => 1 / chord β K (node (K * M) j)) D ≤
          u ^ 2 * (∫ t in (0 : ℝ)..1, 1 / chord β K t) + ε

/-- **Upper bound for the absolute moment** of a law that passes every price test. -/
theorem priced_le {ν : Measure ℝ} (h : Priced u ν) (hR : Rate R) : ∫ x, |x| ∂ν ≤ total u R := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨β, K, hβ, β1, hK, a4, M, hM, key⟩ := price_test.{0} hR (half_pos hε)
  obtain ⟨Ω, _, μ, _, W, D, hDm, hD, hν, hcost⟩ := h β K hβ β1 hK ε hε M hM
  have a1 : ∫ x, |x| ∂ν = ∫ ω, |W.pos (K * M) ω + D ω| ∂μ := by
    rw [← hν, integral_map]
    · exact ((Walk.pos_memLp (W := W) le_rfl).aestronglyMeasurable.add
        hD.aestronglyMeasurable).aemeasurable
    · fun_prop
  have a2 := key W D hDm hD
  have a5 := mul_le_mul_of_nonneg_left a4 (sq_nonneg u)
  rw [a1]
  unfold total
  linarith

end GaussianRounds

#print axioms GaussianRounds.priced_le
