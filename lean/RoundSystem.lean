import RoundUpper
import PursuitCostform

/-! From the cost of a law in the companion paper on projection pursuit to the price tests used
here. Rank one, with marks. -/

open MeasureTheory ProbabilityTheory Set Filter Matrix WithLp
open Projection.Law
open scoped NNReal Topology Interval ENNReal

set_option linter.unusedSectionVars false

noncomputable section

namespace GaussianRounds

variable {β : ℝ → ℝ} {u : ℝ} {K : ℕ}

/-- The schedule with `K` equal segments and the reciprocal price that interpolates `β`. -/
def plan (h : Cone β) (h1 : 0 < β 1) (hK : 0 < K) : Sched 1 where
  m := K
  a _ := (1 / K : ℝ) • 1
  lam j := slope β K (min j (K - 1))
  final := β 1 • 1
  psd _ := PosSemidef.one.smul (by positivity)
  sum := by
    have : (K : ℝ) ≠ 0 := by exact_mod_cast hK.ne'
    rw [Finset.sum_const, Finset.card_range, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul,
      mul_one_div_cancel this, one_smul]
  nonneg j := slope_nonneg h K _
  mono i j hij := slope_mono h (min_le_min_right _ hij) (by omega)
  pos := PosDef.one.smul h1

variable (h : Cone β) (h1 : 0 < β 1) (hK : 0 < K)

lemma part_zero {x : ℝ} (h : x ≤ 0) : part x = 0 := by
  unfold part; rw [max_eq_left]; exact (min_le_left _ _).trans h

lemma part_one {x : ℝ} (h : 1 ≤ x) : part x = 1 := by
  unfold part; rw [min_eq_right h, max_eq_right zero_le_one]

lemma part_mid {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) : part x = x := by
  unfold part; rw [min_eq_left h1, max_eq_right h0]

lemma plan_inv {j : ℕ} (hj : j < K) {t : ℝ} (ht : (j : ℝ) ≤ t) (ht' : t ≤ j + 1) :
    (plan h h1 hK).inv t =
      (β (node K j) - (t - j) * (β (node K j) - β (node K (j + 1)))) • 1 := by
  have hK' : (K : ℝ) ≠ 0 := by exact_mod_cast hK.ne'
  have e : ∀ i ∈ Finset.range K, ((plan h h1 hK).lam i * (1 - part (t - i))) • (plan h h1 hK).a i =
      ((β (node K i) - β (node K (i + 1))) * (1 - part (t - i))) • (1 : Matrix (Fin 1) (Fin 1) ℝ) :=
    fun i hi => by
      have hi' := Finset.mem_range.1 hi
      change (slope β K (min i (K - 1)) * _) • ((1 / K : ℝ) • _) = _
      rw [min_eq_left (by omega), smul_smul, slope]
      congr 1; field_simp
  change β 1 • 1 + ∑ i ∈ Finset.range K, _ = _
  rw [Finset.sum_congr rfl e, ← Finset.sum_smul, ← add_smul]
  congr 1
  rw [Finset.range_eq_Ico, ← Finset.sum_Ico_consecutive _ (Nat.zero_le j) hj.le,
    Finset.sum_eq_sum_Ico_succ_bot hj]
  have a1 : ∑ i ∈ Finset.Ico 0 j, (β (node K i) - β (node K (i + 1))) * (1 - part (t - i)) = 0 :=
    Finset.sum_eq_zero fun i hi => by
      have : ((i : ℕ) : ℝ) + 1 ≤ j := by exact_mod_cast (Finset.mem_Ico.1 hi).2
      rw [part_one (by linarith)]; ring
  have a2 : ∑ i ∈ Finset.Ico (j + 1) K, (β (node K i) - β (node K (i + 1))) * (1 - part (t - i)) =
      ∑ i ∈ Finset.Ico (j + 1) K, -(β (node K (i + 1)) - β (node K i)) :=
    Finset.sum_congr rfl fun i hi => by
      have : ((j : ℕ) : ℝ) + 1 ≤ i := by exact_mod_cast (Finset.mem_Ico.1 hi).1
      rw [part_zero (by linarith)]; ring
  rw [a1, a2, Finset.sum_neg_distrib, Finset.sum_Ico_sub (fun i => β (node K i)) hj, node_end hK,
    part_mid (by linarith) (by linarith)]
  ring

lemma plan_price {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ K) :
    (plan h h1 hK).price t = (1 / chord β K (t / K)) • 1 := by
  have hK' : (0 : ℝ) < K := by exact_mod_cast hK
  have key : (plan h h1 hK).inv t = chord β K (t / K) • 1 := by
    rcases ht'.eq_or_lt with e | e
    · obtain ⟨j, rfl⟩ : ∃ j, K = j + 1 := ⟨K - 1, by omega⟩
      rw [plan_inv h h1 hK (j := j) (by omega) (by rw [e]; push_cast; linarith)
        (by rw [e]; push_cast; linarith), e, div_self hK'.ne', chord, one_mul, Nat.floor_natCast,
        div_self hK'.ne']
      push_cast; congr 1; ring
    · have f1 := Nat.floor_le ht
      have f2 := Nat.lt_floor_add_one t
      have f3 : ⌊t⌋₊ < K := (Nat.floor_lt ht).2 e
      rw [plan_inv h h1 hK f3 f1 f2.le, chord, div_mul_cancel₀ _ hK'.ne', slope]
      congr 1; field_simp
  have pos : 0 < chord β K (t / K) := by
    have m : t / K ∈ Icc (0 : ℝ) 1 := ⟨by positivity, (div_le_one hK').2 ht'⟩
    exact (h1.trans_le (h.anti (node_mem _ _) (right_mem_Icc.2 zero_le_one)
      (node_mem _ _).2)).trans_le (chord_le h hK m).2
  rw [Sched.price, key]
  refine Matrix.inv_eq_right_inv ?_
  rw [smul_mul_smul_comm, mul_one_div_cancel pos.ne', one_smul, one_mul]

lemma plan_budget : (plan h h1 hK).budget = ∫ t in (0 : ℝ)..1, 1 / chord β K t := by
  have hK' : (0 : ℝ) < K := by exact_mod_cast hK
  set S := plan h h1 hK
  have tr : ∀ t : ℝ, 0 ≤ t → t ≤ K → ∀ j, (S.price t * S.a j).trace = 1 / chord β K (t / K) / K :=
    fun t h0 h2 j => by
      rw [plan_price h h1 hK h0 h2]
      change ((1 / chord β K (t / K)) • 1 * ((1 / K : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ))).trace = _
      rw [smul_mul_smul_comm, one_mul, trace_smul, trace_one, Fintype.card_fin]
      simp [div_eq_mul_inv]
  have c : Continuous fun t => (S.price t * S.a 0).trace :=
    (S.price_continuous.matrix_mul continuous_const).matrix_trace
  have e : S.budget = ∑ j ∈ Finset.range K, ∫ t in ((j : ℕ) : ℝ)..((j + 1 : ℕ) : ℝ),
      (S.price t * S.a 0).trace := by
    unfold Sched.budget
    exact Finset.sum_congr rfl fun j _ => by push_cast; rfl
  rw [e, intervalIntegral.sum_integral_adjacent_intervals (a := fun j : ℕ => (j : ℝ))
    fun j _ => c.intervalIntegrable _ _, Nat.cast_zero]
  have e2 : ∫ t in (0 : ℝ)..K, (S.price t * S.a 0).trace =
      ∫ t in (0 : ℝ)..K, 1 / chord β K (t / K) / K := intervalIntegral.integral_congr fun t ht => by
    rw [uIcc_of_le hK'.le] at ht
    exact tr t ht.1 ht.2 0
  rw [e2, intervalIntegral.integral_div,
    intervalIntegral.integral_comp_div (fun t => 1 / chord β K t) hK'.ne', zero_div,
    div_self hK'.ne', smul_eq_mul, mul_div_cancel_left₀ _ hK'.ne']

lemma plan_cov {j : ℕ} (hj : j < K) {s t : ℝ} (hs : j ≤ s) (hst : s ≤ t) (ht : t ≤ j + 1) :
    (plan h h1 hK).cov t - (plan h h1 hK).cov s = ((t - s) / K) • 1 := by
  rw [(plan h h1 hK).cov_step hj hs (hst.trans ht) (hs.trans hst) ht]
  change (t - s) • ((1 / K : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)) = _
  rw [smul_smul, mul_one_div]

variable {Θ : Type*} [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ] [FiniteDimensional ℝ Θ]
  [MeasurableSpace Θ] [BorelSpace Θ] {ρ : Measure Θ} {Ω : Type*} [mΩ : MeasurableSpace Ω]
  {μ : Measure Ω}

/-- The increments of the process of the companion paper on a refined grid. -/
def sampled (Y : System (plan h h1 hK) ρ μ) {M : ℕ} (hM : 0 < M) :
    Walk μ (K * M) (mesh (K * M)) where
  G k := Y.F ((k : ℝ) / M)
  mono i j hij := Y.F.mono (by gcongr)
  le k := Y.F.le _
  g k ω := (Y.B (((k + 1 : ℕ) : ℝ) / M) ω - Y.B ((k : ℝ) / M) ω) 0
  gm k hk := by
    have hM' : (0 : ℝ) < M := by exact_mod_cast hM
    have a : ∀ j ≤ K * M, Measurable[Y.F ((j : ℝ) / M)] (Y.B ((j : ℝ) / M)) := fun j hj =>
      Y.adapted _ (by positivity) (by
        change _ ≤ (K : ℝ); rw [div_le_iff₀ hM']; exact_mod_cast hj)
    have b := (a k hk.le).mono (Y.F.mono (by gcongr; omega :
      (k : ℝ) / M ≤ ((k + 1 : ℕ) : ℝ) / M)) le_rfl
    exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).continuous.measurable.comp ((a (k + 1) hk).sub b)
  gl k hk := by
    have hM' : (0 : ℝ) < M := by exact_mod_cast hM
    have hK' : (0 : ℝ) < K := by exact_mod_cast hK
    have t1 : ((k + 1 : ℕ) : ℝ) / M ≤ K := by rw [div_le_iff₀ hM']; exact_mod_cast hk
    have t0 : (k : ℝ) / M ≤ ((k + 1 : ℕ) : ℝ) / M := by gcongr; omega
    have l := Y.law ((k : ℝ) / M) (((k + 1 : ℕ) : ℝ) / M) (by positivity) t0 t1
    have q1 : ((k / M : ℕ) : ℝ) ≤ k / M := Nat.cast_div_le
    have q2 : ((k + 1 : ℕ) : ℝ) / M ≤ ((k / M : ℕ) : ℝ) + 1 := by
      rw [div_le_iff₀ hM']
      have := Nat.lt_div_mul_add hM (a := k)
      have : k + 1 ≤ (k / M + 1) * M := by rw [add_mul, one_mul]; exact this
      exact_mod_cast this
    rw [plan_cov h h1 hK (Nat.div_lt_of_lt_mul (by rwa [mul_comm])) q1 t0 q2] at l
    have psd : (((((k + 1 : ℕ) : ℝ) / M - k / M) / K) • (1 : Matrix (Fin 1) (Fin 1) ℝ)).PosSemidef :=
      PosSemidef.one.smul (div_nonneg (sub_nonneg.2 t0) hK'.le)
    have mp := measurePreserving_eval_multivariateGaussian (μ := 0) psd (i := 0)
    change MeasurePreserving _ (Projection.Law.gau _) _ at mp
    rw [← l] at mp
    have hB : ∀ j ≤ K * M, Measurable (Y.B ((j : ℝ) / M)) := fun j hj =>
      (Y.adapted _ (by positivity) (by
        change _ ≤ (K : ℝ); rw [div_le_iff₀ hM']; exact_mod_cast hj)).mono (Y.F.le _) le_rfl
    have m := mp.map_eq
    rw [Measure.map_map mp.measurable ((hB _ hk).sub (hB _ hk.le))] at m
    refine Eq.trans ?_ (m.trans ?_)
    · rfl
    · unfold gau
      congr 1
      simp only [Matrix.smul_apply, one_apply_eq, smul_eq_mul, mul_one]
      rw [← NNReal.coe_inj, Real.coe_toNNReal _ (div_nonneg (sub_nonneg.2 t0) hK'.le), mesh_coe]
      push_cast; field_simp; ring
  gi k hk := by
    have hM' : (0 : ℝ) < M := by exact_mod_cast hM
    have t1 : ((k + 1 : ℕ) : ℝ) / M ≤ K := by rw [div_le_iff₀ hM']; exact_mod_cast hk
    have t0 : (k : ℝ) / M ≤ ((k + 1 : ℕ) : ℝ) / M := by gcongr; omega
    have l := Y.indep ((k : ℝ) / M) (((k + 1 : ℕ) : ℝ) / M) (by positivity) t0 t1
    refine indep_of_indep_of_le_left l ?_
    have : (fun ω => (Y.B (((k + 1 : ℕ) : ℝ) / M) ω - Y.B ((k : ℝ) / M) ω) 0) =
        (fun x : EuclideanSpace ℝ (Fin 1) => x 0) ∘ (Y.B (((k + 1 : ℕ) : ℝ) / M) - Y.B ((k : ℝ) / M)) :=
      rfl
    rw [this, ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).continuous.measurable.comap_le

variable [IsProbabilityMeasure μ] (Y : System (plan h h1 hK) ρ μ) {M : ℕ} (hM : 0 < M)

lemma sampled_pos {k : ℕ} : (sampled h h1 hK Y hM).pos k = fun ω => Y.B ((k : ℝ) / M) ω 0 := by
  funext ω
  change ∑ i ∈ Finset.range k, (Y.B (((i + 1 : ℕ) : ℝ) / M) ω - Y.B ((i : ℝ) / M) ω) 0 = _
  have := Finset.sum_range_sub (fun i : ℕ => Y.B ((i : ℝ) / M) ω 0) k
  simp only [PiLp.sub_apply]
  rw [this, Nat.cast_zero, zero_div, Y.start]
  simp

lemma trace_second (c : ℝ) (X : Ω → EuclideanSpace ℝ (Fin 1)) :
    ((c • (1 : Matrix (Fin 1) (Fin 1) ℝ)) * second μ X).trace = c * ∫ ω, X ω 0 ^ 2 ∂μ := by
  rw [smul_mul_assoc, one_mul, trace_smul, smul_eq_mul]
  simp [Matrix.trace, second, pow_two]

/-- The cost on the grid is at most the cost of the companion paper. -/
theorem sampled_cost {D : Ω → EuclideanSpace ℝ (Fin 1)} (hD : MemLp D 2 μ) :
    (sampled h h1 hK Y hM).cost (fun j => 1 / chord β K (node (K * M) j)) (fun ω => u * D ω 0) ≤
      u ^ 2 * Y.cost D := by
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  have hK' : (0 : ℝ) < K := by exact_mod_cast hK
  have pr : ∀ j ≤ K * M, (plan h h1 hK).price ((j : ℝ) / M) = (1 / chord β K (node (K * M) j)) • 1 := fun j hj => by
    rw [plan_price h h1 hK (by positivity) (by rw [div_le_iff₀ hM']; exact_mod_cast hj), node_of_le hj]
    push_cast; rw [div_div, mul_comm (M : ℝ)]
  have cd : ∀ t, (fun ω => (μ[D|Y.F t]) ω 0) =ᵐ[μ] μ[fun ω => D ω 0|Y.F t] := fun t =>
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).comp_condExp_comm (hD.integrable (by norm_num))
  have rs : ∀ t, ∫ ω, (u * D ω 0 - (μ[fun ω => u * D ω 0|Y.F t]) ω) ^ 2 ∂μ =
      u ^ 2 * ∫ ω, (D - μ[D|Y.F t]) ω 0 ^ 2 ∂μ := fun t => by
    rw [← integral_const_mul]
    refine integral_congr_ae ?_
    have a := condExp_smul u (fun ω => D ω 0) (Y.F t) (μ := μ)
    filter_upwards [cd t, a] with ω h2 h3
    have h4 : (μ[fun ω => u * D ω 0|Y.F t]) ω = u * (μ[fun ω => D ω 0|Y.F t]) ω := h3
    simp only [Pi.sub_apply, PiLp.sub_apply]
    rw [h4, h2]; ring
  have sp := Y.cost_split hD hM
  have each : ∀ j ∈ Finset.range K, ∀ i ∈ Finset.range M,
      (1 / chord β K (node (K * M) (j * M + i + 1)) - 1 / chord β K (node (K * M) (j * M + i))) *
        ∫ ω, (D - μ[D|Y.F (((j * M + i + 1 : ℕ) : ℝ) / M)]) ω 0 ^ 2 ∂μ ≤
      ∫ x in (((j * M + i : ℕ) : ℝ) / M)..(((j * M + i + 1 : ℕ) : ℝ) / M),
        (plan h h1 hK).lam j * ((plan h h1 hK).rate j x * Y.res D x).trace := fun j hj i hi => by
    obtain ⟨d1, d2, d3⟩ := grid_dates hM (j := j) (Finset.mem_range.1 hi)
    have b := (Y.rate_between hD (Finset.mem_range.1 hj) d1 d2 d3).1
    have hb : j * M + i + 1 ≤ K * M := by
      have := Finset.mem_range.1 hj; have := Finset.mem_range.1 hi
      calc j * M + i + 1 ≤ j * M + M := by omega
        _ = (j + 1) * M := by ring
        _ ≤ _ := Nat.mul_le_mul_right _ (by omega)
    rw [pr _ hb, pr _ (by omega), ← sub_smul] at b
    change ((_ • (1 : Matrix (Fin 1) (Fin 1) ℝ)) * second μ _).trace ≤ _ at b
    rwa [trace_second] at b
  have all := Finset.sum_le_sum fun j hj => Finset.sum_le_sum (each j hj)
  have r0 := pr 0 (Nat.zero_le _)
  rw [Nat.cast_zero, zero_div] at r0
  rw [r0, trace_second] at sp
  have e : (sampled h h1 hK Y hM).cost (fun j => 1 / chord β K (node (K * M) j))
      (fun ω => u * D ω 0) = u ^ 2 * (1 / chord β K (node (K * M) 0) * ∫ ω, D ω 0 ^ 2 ∂μ +
        ∑ j ∈ Finset.range K, ∑ i ∈ Finset.range M,
          (1 / chord β K (node (K * M) (j * M + i + 1)) - 1 / chord β K (node (K * M) (j * M + i))) *
            ∫ ω, (D - μ[D|Y.F (((j * M + i + 1 : ℕ) : ℝ) / M)]) ω 0 ^ 2 ∂μ) := by
    unfold Walk.cost
    rw [mul_add, sum_range_mul, Finset.mul_sum]
    congr 1
    · simp only [mul_pow]; rw [integral_const_mul]; ring
    · refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      change _ * ∫ ω, (u * D ω 0 - (μ[fun ω => u * D ω 0|Y.F (((j * M + i + 1 : ℕ) : ℝ) / M)]) ω) ^ 2 ∂μ = _
      rw [rs]; ring
  rw [e]
  refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg u)
  rw [sp]
  exact add_le_add le_rfl all

end GaussianRounds

#print axioms GaussianRounds.sampled_cost
