import RoundKeep
import RoundMinor
import RoundValue

/-! Near optimal directions have uniformly integrable squares: with probability tending to one, no
small group of rows carries a fixed part of the second moment. -/

open MeasureTheory ProbabilityTheory Set Filter Matrix WithLp
open Projection.Law
open scoped Topology ENNReal NNReal

noncomputable section

namespace GaussianRounds

open Access.Exposure

lemma best_mono {u' u : ℝ} (h0 : 0 < u') (h : u' ≤ u) : best u' ≤ best u := by
  obtain ⟨R, hR, e⟩ := exists_best (h0.trans_le h)
  rw [← e]
  refine (csInf_le (best_bdd u') ⟨R, hR.1, rfl⟩).trans ?_
  have a : 0 ≤ ∫ t in (0 : ℝ)..1, 1 / R t :=
    le_trans (one_div_pos.2 (hR.1.pos 0 ⟨le_rfl, one_pos⟩)).le (inv_ge hR.1)
  unfold total
  gcongr

variable {u : ℝ} {n d : ℕ → ℕ}

/-- Adding a fixed fraction of rows lowers the aspect ratio. -/
lemma more_rows (hg : Access.Growing n d u) (hu : 0 < u) {κ : ℝ} (hκ : 0 < κ) :
    Access.Growing (fun k => n k + ⌈κ * n k⌉₊) d (u / √(1 + κ)) where
  pos k := Nat.add_pos_left (hg.pos k) _
  large := hg.large
  ratio := by
    have a : Tendsto (fun k => (⌈κ * n k⌉₊ : ℝ) / n k) atTop (𝓝 κ) :=
      (tendsto_nat_ceil_mul_div_atTop hκ.le).comp (tendsto_natCast_atTop_atTop.comp (rows_large hg hu))
    have b := hg.ratio.div ((a.const_add 1).sqrt) (by positivity)
    refine b.congr fun k => ?_
    have hn : (0 : ℝ) < n k := by exact_mod_cast hg.pos k
    simp only [Pi.div_apply]
    rw [← Real.sqrt_div (by positivity)]
    congr 1
    push_cast
    field_simp

/-- The rows of a near optimal direction with a heavy small group reach the level that extra rows
exclude. -/
lemma heavy_reaches {n m d : ℕ} {X : Matrix (Fin n) (Fin d) ℝ} {q : Matrix (Fin d) (Fin 1) ℝ}
    (hq : qᵀ * q = 1) {A C ε ρ η κ s : ℝ} (hC : 0 ≤ C) (hA : 0 ≤ A) (hε : 0 ≤ ε) (hκ : 0 ≤ κ)
    (hn : 0 < n) (hX : Op C X) (S : Finset (Fin n))
    (hS : (Sᶜ.card : ℝ) ≤ ρ * n) (near : A - ε ≤ absScore (X * q))
    (heavy : η * n ≤ ∑ i ∈ Sᶜ, (X * q) i 0 ^ 2) (m1 : κ * n ≤ m) (m2 : (m : ℝ) ≤ 2 * κ * n)
    (seen : √(∑ i ∈ Sᶜ, (X * q) i 0 ^ 2) / 2 ≤ s)
    (room : (A + ε) * (1 + 2 * κ) ≤ A - ε - √ρ * C + √(κ * η) / 2) :
    (A + ε) * (n + m : ℕ) ≤ ∑ i ∈ S, |(X * q) i 0| + √m * s := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have sn := Real.sqrt_nonneg (n : ℝ)
  have sq := Real.mul_self_sqrt hn'.le
  have a1 : (A - ε) * n ≤ ∑ i ∈ S, |(X * q) i 0| + ∑ i ∈ Sᶜ, |(X * q) i 0| := by
    rw [Finset.sum_add_sum_compl]
    unfold absScore at near
    rwa [inv_mul_eq_div, le_div_iff₀ hn'] at near
  have a2 : ∑ i ∈ Sᶜ, |(X * q) i 0| ≤ √ρ * C * n := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq Sᶜ (fun _ => (1 : ℝ)) (fun i => |(X * q) i 0|)
    simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one, sq_abs] at h
    have e1 : ∑ i ∈ Sᶜ, (X * q) i 0 ^ 2 ≤ C ^ 2 * n :=
      (Finset.sum_le_univ_sum_of_nonneg fun i => sq_nonneg _).trans (energy_le_op X hq hX)
    have e2 : 0 ≤ ∑ i ∈ Sᶜ, (X * q) i 0 ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
    have r0 : 0 ≤ ρ := by
      by_contra hc
      have := mul_neg_of_neg_of_pos (not_le.1 hc) hn'
      linarith [(Nat.cast_nonneg (Sᶜ.card) : (0 : ℝ) ≤ _)]
    have h2 : (∑ i ∈ Sᶜ, |(X * q) i 0|) ^ 2 ≤ (√ρ * C * n) ^ 2 := by
      refine h.trans ((mul_le_mul hS e1 e2 (by positivity)).trans (le_of_eq ?_))
      rw [mul_pow, mul_pow, Real.sq_sqrt r0]; ring
    exact le_of_sq_le_sq h2 (by positivity)
  have a3 : √(κ * η) / 2 * n ≤ √m * s := by
    have b1 : √κ * √n ≤ √m := by rw [← Real.sqrt_mul hκ]; exact Real.sqrt_le_sqrt m1
    have b2 : √η * √n ≤ √(∑ i ∈ Sᶜ, (X * q) i 0 ^ 2) := by
      rw [← Real.sqrt_mul' _ hn'.le]; exact Real.sqrt_le_sqrt heavy
    calc √(κ * η) / 2 * n = √κ * √n * (√η * √n / 2) := by
          rw [Real.sqrt_mul hκ]; linear_combination (-(√κ * √η / 2)) * sq
      _ ≤ √m * s := mul_le_mul b1 (by linarith) (by positivity) (Real.sqrt_nonneg _)
  have a4 := mul_le_mul_of_nonneg_right room hn'.le
  have a5 : (A + ε) * m ≤ (A + ε) * (2 * κ * n) := mul_le_mul_of_nonneg_left m2 (by linarith)
  push_cast
  linarith

/-- **No loss of second moments.** For every `η` there are a tolerance and a fraction of rows such
that, with probability tending to one, no direction within the tolerance of the optimum has a second
moment of `η` on so few rows. -/
theorem no_escape (hP : PressureFormula) (hu : 0 < u) (hg : Access.Growing n d u)
    (hd : ∀ k, 1 ≤ d k) {η : ℝ} (hη : 0 < η) : ∃ ε : ℝ, 0 < ε ∧ ∃ ρ : ℝ, 0 < ρ ∧
      Tendsto (fun k => gmat (Fin (n k)) (Fin (d k))
        {X | ∃ q : Matrix (Fin (d k)) (Fin 1) ℝ, qᵀ * q = 1 ∧ best u - ε ≤ absScore (X * q) ∧
          ∃ T : Finset (Fin (n k)), (T.card : ℝ) ≤ ρ * n k ∧
            η * n k ≤ ∑ i ∈ T, (X * q) i 0 ^ 2}) atTop (𝓝 0) := by
  have A0 : 0 < best u := hu.trans (best_gt hu)
  set A := best u with hA
  set C := opConst (2 * u ^ 2)
  have C0 : 0 < C := by unfold C opConst; positivity
  set κ := η / (64 * A ^ 2) with hκ
  have κ0 : 0 < κ := by positivity
  set g := η / (32 * A) with hgd
  have g0 : 0 < g := by positivity
  set ε := g / (4 * (1 + κ)) with hεd
  have ε0 : 0 < ε := by positivity
  have hs : √(κ * η) = 4 * g := by
    have : κ * η = (4 * g) ^ 2 := by rw [hκ, hgd]; field_simp; ring
    rw [this, Real.sqrt_sq (by positivity)]
  have hκA : 2 * κ * A = g := by rw [hκ, hgd]; field_simp; ring
  have hε2 : ε * (2 + 2 * κ) = g / 2 := by rw [hεd]; field_simp; ring
  have hg' := more_rows hg hu κ0
  set N := fun k => n k + ⌈κ * n k⌉₊ with hN
  have u' : 0 < u / √(1 + κ) := by positivity
  have uu : u / √(1 + κ) ≤ u := div_le_self hu.le (Real.one_le_sqrt.2 (by linarith))
  obtain ⟨c, c0, hc⟩ := high_exp hP u' hg' hd ε0
  obtain ⟨ρ₀, r0, hρ₀⟩ := exists_rate (show 0 < c / 4 by positivity)
  set ρ := min ρ₀ (min (c / 8) ((g / (2 * C)) ^ 2)) with hρ
  have ρ0 : 0 < ρ := by positivity
  have ρ1 : ρ ≤ ρ₀ := min_le_left _ _
  have ρ2 : ρ ≤ c / 8 := (min_le_right _ _).trans (min_le_left _ _)
  have ρ3 : √ρ * C ≤ g / 2 := by
    have : √ρ ≤ g / (2 * C) := Real.sqrt_le_iff.2
      ⟨by positivity, (min_le_right _ _).trans (min_le_right _ _)⟩
    refine (mul_le_mul_of_nonneg_right this C0.le).trans (le_of_eq ?_)
    field_simp
  have room : (A + ε) * (1 + 2 * κ) ≤ A - ε - √ρ * C + √(κ * η) / 2 := by
    rw [hs]
    have : (A + ε) * (1 + 2 * κ) = A + 2 * κ * A + ε * (2 + 2 * κ) - ε := by ring
    linarith
  refine ⟨ε, ε0, ρ, ρ0, ?_⟩
  have nets : ∀ k (T : Finset (Fin (n k))), ∃ M : Finset (EuclideanSpace ℝ T),
      (∀ x ∈ M, x ∈ Metric.sphere (0 : EuclideanSpace ℝ T) 1) ∧
      (∀ x ∈ Metric.sphere (0 : EuclideanSpace ℝ T) 1, ∃ y ∈ M, dist x y ≤ 1 / 2) ∧
      (M.card : ℝ) ≤ Real.exp (2 * T.card) := fun k T => by
    obtain ⟨M, h1, h2, h3⟩ := exists_net (S := Metric.sphere (0 : EuclideanSpace ℝ T) 1) zero_le_one
      (show (0:ℝ) < 1 / 2 by norm_num) fun x hx => (mem_sphere_zero_iff_norm.mp hx).le
    refine ⟨M, h1, h2, h3.trans ?_⟩
    rw [finrank_euclideanSpace, Fintype.card_coe, mul_comm (2 : ℝ) (T.card : ℝ), Real.exp_nat_mul]
    refine pow_le_pow_left₀ (by norm_num) ?_ _
    have := Real.quadratic_le_exp_of_nonneg (show (0 : ℝ) ≤ 2 by norm_num)
    norm_num at this ⊢
    exact this
  choose M hM1 hM2 hM3 using nets
  have big := tendsto_natCast_atTop_atTop (R := ℝ).comp (rows_large hg hu)
  have dims : ∀ᶠ k in atTop, (d k : ℝ) ≤ 2 * u ^ 2 * n k := by
    filter_upwards [(ratio_sq hg).eventually (gt_mem_nhds (show u ^ 2 < 2 * u ^ 2 by nlinarith [sq_pos_of_pos hu]))]
      with k hk
    have hn : (0 : ℝ) < n k := by exact_mod_cast hg.pos k
    exact ((div_lt_iff₀ hn).1 hk).le
  have lim : Tendsto (fun k => ENNReal.ofReal (Real.exp (-(n k : ℝ))) +
      ENNReal.ofReal (Real.exp (-(c / 2 * n k)))) atTop (𝓝 0) := by
    have a := ENNReal.tendsto_ofReal (Real.tendsto_exp_neg_atTop_nhds_zero.comp big)
    have b := ENNReal.tendsto_ofReal (Real.tendsto_exp_neg_atTop_nhds_zero.comp
      (big.const_mul_atTop (show 0 < c / 2 by positivity)))
    have := a.add b
    rwa [ENNReal.ofReal_zero, add_zero] at this
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds lim
    (Eventually.of_forall fun _ => bot_le) ?_
  filter_upwards [hc, dims, big.eventually_ge_atTop (1 / κ)] with k h1 h2 h3
  have hn := hg.pos k
  have hn' : (0 : ℝ) < n k := by exact_mod_cast hn
  set m := ⌈κ * n k⌉₊
  have hm : 0 < m := Nat.ceil_pos.2 (by positivity)
  have m1 : κ * n k ≤ m := Nat.le_ceil _
  have m2 : (m : ℝ) ≤ 2 * κ * n k := by
    have a := (Nat.ceil_lt_add_one (show 0 ≤ κ * n k by positivity)).le
    have b : 1 ≤ κ * n k := by
      have := mul_le_mul_of_nonneg_left h3 κ0.le
      rwa [mul_one_div, div_self κ0.ne'] at this
    linarith
  let G (S : Finset (Fin (n k))) (v : EuclideanSpace ℝ (Sᶜ : Finset (Fin (n k)))) :
      Set (Matrix (Fin (n k)) (Fin (d k)) ℝ) :=
    {X | ∃ q : Matrix (Fin (d k)) (Fin 1) ℝ, qᵀ * q = 1 ∧ (A + ε) * (n k + m : ℕ) ≤
      ∑ i ∈ S, |(X * q) i 0| + √m * |∑ i, spread v i * (X * q) i 0|}
  have each : ∀ S : Finset (Fin (n k)), ∀ v ∈ M k Sᶜ, gmat (Fin (n k)) (Fin (d k)) (G S v) ≤
      ENNReal.ofReal (Real.exp (-(c * n k))) := fun S v hv => by
    refine (trade S (by rw [spread_sq, mem_sphere_zero_iff_norm.1 (hM1 k Sᶜ v hv), one_pow])
      (fun i hi => by simp [spread, hi]) hm (A + ε)).trans ?_
    refine le_trans (measure_mono ?_) (h1.trans (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)))
    · rintro Y ⟨q, hq, h⟩
      exact ⟨q, hq, le_trans (add_le_add_left (best_mono u' uu) ε) h⟩
    · simp only [hN]; push_cast
      have := mul_nonneg c0.le (Nat.cast_nonneg (α := ℝ) m)
      linarith
  have cover : {X : Matrix (Fin (n k)) (Fin (d k)) ℝ | ∃ q : Matrix (Fin (d k)) (Fin 1) ℝ,
      qᵀ * q = 1 ∧ A - ε ≤ absScore (X * q) ∧ ∃ T : Finset (Fin (n k)), (T.card : ℝ) ≤ ρ * n k ∧
        η * n k ≤ ∑ i ∈ T, (X * q) i 0 ^ 2} ⊆
      {X | ¬ Op C X} ∪ ⋃ S ∈ keeps (n k) ρ, ⋃ v ∈ M k Sᶜ, G S v := by
    rintro X ⟨q, hq, near, T, hT, heavy⟩
    by_cases hX : Op C X
    swap; · exact Or.inl hX
    right
    have hT' : ((Tᶜᶜ : Finset (Fin (n k))).card : ℝ) ≤ ρ * n k := by rwa [compl_compl]
    have heavy' : η * n k ≤ ∑ i ∈ Tᶜᶜ, (X * q) i 0 ^ 2 := by rwa [compl_compl]
    obtain ⟨v, hv, seen⟩ := net_sees (hM2 k Tᶜᶜ) (y := fun i => (X * q) i 0)
      (lt_of_lt_of_le (by positivity) heavy')
    refine mem_iUnion₂.2 ⟨Tᶜ, Finset.mem_filter.2 ⟨Finset.mem_univ _, hT'⟩, mem_iUnion₂.2 ⟨v, hv, q, hq, ?_⟩⟩
    exact heavy_reaches hq C0.le A0.le ε0.le κ0.le hn hX Tᶜ hT' near heavy' m1 m2 seen room
  refine (measure_mono cover).trans ((measure_union_le _ _).trans (add_le_add
    (op_measure (by positivity) h2) ?_))
  refine (measure_biUnion_finset_le _ _).trans ?_
  have inner : ∀ S ∈ keeps (n k) ρ, gmat (Fin (n k)) (Fin (d k)) (⋃ v ∈ M k Sᶜ, G S v) ≤
      ENNReal.ofReal (Real.exp (c / 4 * n k) * Real.exp (-(c * n k))) := fun S hS => by
    refine (measure_biUnion_finset_le _ _).trans ((Finset.sum_le_sum (each S)).trans ?_)
    rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right ((hM3 k Sᶜ).trans
      (Real.exp_le_exp.2 ?_)) (Real.exp_nonneg _))
    have a : (Sᶜ.card : ℝ) ≤ ρ * n k := (Finset.mem_filter.1 hS).2
    have b := mul_le_mul_of_nonneg_right ρ2 hn'.le
    linarith
  refine (Finset.sum_le_sum inner).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ((mul_le_mul_of_nonneg_right (hρ₀ ρ ρ1 (n k))
    (by positivity)).trans (le_of_eq ?_))
  rw [← Real.exp_add, ← Real.exp_add]
  congr 1; ring

end GaussianRounds

#print axioms GaussianRounds.no_escape
