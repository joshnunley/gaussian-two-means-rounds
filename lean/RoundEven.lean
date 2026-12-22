import RoundFree
import RoundSkewRate

/-! Groups of unequal size lose a fixed amount of contrast, with probability tending to one. -/

open MeasureTheory ProbabilityTheory Set Filter Matrix
open scoped Topology ENNReal

noncomputable section

namespace GaussianRounds

open Access.Exposure

variable {R : ℝ → ℝ} {u : ℝ} {n d : ℕ → ℕ}

/-- **Unequal groups lose a fixed amount at the optimal price.** -/
theorem lopsided_tested (hR : Rate R) (u : ℝ) {θ₁ : ℝ} (hθ₁ : 0 < θ₁) : ∃ η > 0, ∀ θ ≥ θ₁, ∀ ε > 0,
    ∃ ξ, Tested u (fun x => skew θ (x + ξ)) (total u R - η + ε) := by
  have R0 : 0 ≤ R 0 := hR.toCone.nonneg (left_mem_Icc.2 zero_le_one)
  obtain ⟨η, η0, H⟩ := skew_strict (L := 8 * R 0) (B := R 0) (by positivity) R0 hθ₁
  refine ⟨η, η0, fun θ hθ ε hε => skew_tested_at hR u (fun K₀ => ?_) hε⟩
  obtain ⟨y, hy⟩ := H (K₀ + 1) K₀.succ_pos _ (slow_rate hR K₀.succ_pos) θ hθ
  exact ⟨8 * (K₀ + 1), by omega, by omega, y, hy⟩

/-- Upper bound for the contrast of groups whose sizes differ at least as prescribed, from price tests
for the parameters of these groups. -/
theorem contrast_high (hP : PressureFormula) (hu : 0 < u) (hg : Access.Growing n d u) {θ₁ v : ℝ}
    (hv : u < v)
    (ht : ∀ θ ≥ θ₁, ∀ ε > 0, ∃ ξ, Tested u (fun x => skew θ (x + ξ)) (v + ε)) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun k => gmat (Fin (n k)) (Fin (d k)) {X | ∃ S : Finset (Fin (n k)), S.Nonempty ∧
      S.card ≤ Sᶜ.card ∧ Real.sinh θ₁ ≤ (share Sᶜ - share S) / (2 * √(share Sᶜ * share S)) ∧
        ∃ q, ‖q‖ = 1 ∧ v + ε ≤ contrast (rows X) S q}) atTop (𝓝 0) := by
  have v0 : 0 < v := hu.trans hv
  obtain ⟨R, hR, -⟩ := exists_best hu
  set A := total u R
  have A0 : 0 ≤ A := total_nonneg hR.1 u
  set τ := (u + v) / 2 with hτ
  have τu : u < τ := by linarith
  have τA : τ < v := by linarith
  have τ0 : 0 < τ := hu.trans τu
  obtain ⟨δ, δ0, δ1, hδ⟩ := share_room τA
  obtain ⟨ρ₀, r0, hρ⟩ := parts_small hu hg (s := τ / u) ((one_lt_div hu).2 τu)
  set ρ := min δ ρ₀
  have ρ0 : 0 < ρ := lt_min δ0 r0
  have uτ : u ^ 2 < τ ^ 2 := by gcongr
  set η := min (τ ^ 2 - u ^ 2) (ε / 4)
  have η0 : 0 < η := lt_min (by linarith) (by positivity)
  have η2 : η ≤ τ ^ 2 - u ^ 2 := min_le_left _ _
  have η3 : η ≤ ε / 4 := min_le_right _ _
  have ex : ∀ θ, ∃ ξ, θ₁ ≤ θ → Tested u (fun x => skew θ (x + ξ)) (v + η / 2) := fun θ => by
    by_cases hθ : θ₁ ≤ θ
    · obtain ⟨ξ, h⟩ := ht θ hθ (η / 2) (half_pos η0)
      exact ⟨ξ, fun _ => h⟩
    · exact ⟨0, fun h => (hθ h).elim⟩
  choose ξ hξ using ex
  -- a finite net of parameters at least `θ₁`
  obtain ⟨t, t0, hnet⟩ : ∃ t : Finset ℝ, (∀ θ ∈ t, θ₁ ≤ θ) ∧ ∀ θ, θ₁ ≤ θ → θ ≤ Real.arsinh (1 / ρ) →
      ∃ θ' ∈ t, ∀ y, skew θ (y + ξ θ') ≤ skew θ' (y + ξ θ') + η / (A + 2) * (|y| + 1) := by
    have e0 : 0 < η / (A + 2) := by positivity
    set f : ℝ → ℝ → ℝ := fun θ' θ => |Real.cosh θ - Real.cosh θ'| + |Real.sinh θ - Real.sinh θ'|
    have cf : ∀ θ', Continuous (f θ') := fun θ' =>
      ((Real.continuous_cosh.sub continuous_const).abs).add
        ((Real.continuous_sinh.sub continuous_const).abs)
    obtain ⟨t, ht, hc⟩ := (isCompact_Icc (a := θ₁) (b := Real.arsinh (1 / ρ))).elim_nhds_subcover
      (fun θ' => {θ | f θ' θ < η / (A + 2) / (1 + |ξ θ'|)}) fun θ' _ => by
        refine (isOpen_lt (cf θ') continuous_const).mem_nhds ?_
        simp only [f, mem_ofPred_eq, sub_self, abs_zero, add_zero]
        positivity
    refine ⟨t, fun θ h => (ht θ h).1, fun θ hθ hθ' => ?_⟩
    obtain ⟨θ', h1, h2⟩ := mem_iUnion₂.1 (hc ⟨hθ, hθ'⟩)
    refine ⟨θ', h1, fun y => ?_⟩
    set z := y + ξ θ'
    have a : skew θ z - skew θ' z = (Real.cosh θ - Real.cosh θ') * |z| -
        (Real.sinh θ - Real.sinh θ') * z := by unfold skew; ring
    have b1 := mul_le_mul_of_nonneg_right (le_abs_self (Real.cosh θ - Real.cosh θ')) (abs_nonneg z)
    have b2 := neg_abs_le ((Real.sinh θ - Real.sinh θ') * z)
    rw [abs_mul] at b2
    have b3 : f θ' θ * |z| ≤ η / (A + 2) / (1 + |ξ θ'|) * |z| :=
      mul_le_mul_of_nonneg_right (le_of_lt h2) (abs_nonneg z)
    have b4 : |z| ≤ (1 + |ξ θ'|) * (|y| + 1) := by
      have := abs_add_le y (ξ θ')
      nlinarith [abs_nonneg y, abs_nonneg (ξ θ')]
    have b5 : η / (A + 2) / (1 + |ξ θ'|) * |z| ≤ η / (A + 2) * (|y| + 1) := by
      refine (mul_le_mul_of_nonneg_left b4 (by positivity)).trans (le_of_eq ?_)
      field_simp
    simp only [f, add_mul] at b3
    linarith
  have E1 := middle_limit hu hg η0
  have E2 := hρ ρ (min_le_right _ _)
  have E3 := score_upper hP hR.1 hu hg one_pos
  have E4 : ∀ θ ∈ t, Tendsto (fun k => gmat (Fin (n k)) (Fin (d k))
      (high (fun x => skew θ (x + ξ θ)) (n k) (d k) (v + η / 2 + η / 2))) atTop (𝓝 0) := fun θ h =>
    test_upper hP (L := Real.exp |θ|) (fun x y => by
        have := skew_lip θ (x + ξ θ) (y + ξ θ)
        rwa [add_sub_add_right_eq_sub] at this)
      (fun x => le_trans (by positivity) (skew_ge θ (x + ξ θ))) (hξ θ (t0 θ h)) (by positivity) hu hg
      (half_pos η0)
  have E5 := tendsto_finsetSum t E4
  rw [Finset.sum_const_zero] at E5
  have lim := (E1.add E2).add (E3.add E5)
  simp only [add_zero] at lim
  have rt := (ratio_sq hg).eventually (gt_mem_nhds (show u ^ 2 < u * τ by nlinarith))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds lim
    (Eventually.of_forall fun _ => bot_le) ?_
  filter_upwards [rt] with k h1
  have hn := hg.pos k
  have hn' : (0 : ℝ) < n k := by exact_mod_cast hn
  refine le_trans (measure_mono fun X hX => ?_) ((measure_union_le _ _).trans (add_le_add
    (measure_union_le _ _) ((measure_union_le _ _).trans (add_le_add le_rfl
      (measure_biUnion_finset_le t _)))))
  by_contra hc
  simp only [mem_union, not_or, mem_iUnion, not_exists] at hc
  obtain ⟨⟨c1, c2⟩, c3, c4⟩ := hc
  obtain ⟨S, hS, hcard, uneven, q, hq, big⟩ := hX
  rw [mem_ofPred_eq, not_le] at c1
  have m1 := (abs_lt.1 c1).2
  have mτ : ‖middle (rows X)‖ ≤ τ := le_of_sq_le_sq (by linarith) τ0.le
  have score : (n k : ℝ)⁻¹ * ∑ i, |Inner.inner ℝ q (rows X i)| < A + 1 := by
    by_contra h
    refine c3 ⟨single q, single_orth hq, ?_⟩
    simpa only [meanOf, single_inner] using not_lt.1 h
  rcases le_total (share S) ρ with hw | hw
  · have w0 := share_nonneg S
    have w1 := hw.trans (min_le_left _ _)
    have sc : share Sᶜ = 1 - share S := by linarith [share_add hn S]
    have p1 : ‖part (rows X) S‖ ≤ √(share S) * τ := by
      refine le_of_sq_le_sq ?_ (by positivity)
      have h3 : mass X S < τ / u * d k * S.card := by
        by_contra h; exact c2 ⟨S, hS, hw, not_lt.1 h⟩
      rw [norm_part, mul_pow, Real.sq_sqrt w0, div_le_iff₀ (by positivity)]
      refine h3.le.trans ?_
      have e : share S * τ ^ 2 * (n k : ℝ) ^ 2 = τ / u * (u * τ * n k) * S.card := by
        unfold share; field_simp
      rw [e]
      have h4 := ((div_lt_iff₀ hn').1 h1).le
      gcongr
    have a := contrast_small hn hS mτ p1 (by rw [sc]; linarith) hq
    rw [sc] at a
    linarith [hδ _ w0 w1]
  · obtain ⟨θ, θ0, hs, hθ, key⟩ := contrast_skew (x := rows X) hn hS hcard
    have θ1 : θ ≤ Real.arsinh (1 / ρ) := by
      rw [← Real.sinh_le_sinh, Real.sinh_arsinh]; exact hθ ρ ρ0 hw
    have θ2 : θ₁ ≤ θ := by rw [← Real.sinh_le_sinh, hs]; exact uneven
    obtain ⟨θ', h3, h4⟩ := hnet θ θ2 θ1
    have a1 : (n k : ℝ)⁻¹ * ∑ i, skew θ' (Inner.inner ℝ q (rows X i) + ξ θ') < v + η := by
      by_contra h
      refine c4 θ' h3 ⟨single q, single_orth hq, ?_⟩
      rw [add_assoc, add_halves]
      simpa only [meanOf, single_inner] using not_lt.1 h
    have a2 := mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) =>
      h4 (Inner.inner ℝ q (rows X i))) (by positivity : 0 ≤ (n k : ℝ)⁻¹)
    rw [Finset.sum_add_distrib, mul_add, ← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at a2
    have a3 : (n k : ℝ)⁻¹ * (η / (A + 2) * (∑ i, |Inner.inner ℝ q (rows X i)| + n k)) =
        η / (A + 2) * ((n k : ℝ)⁻¹ * ∑ i, |Inner.inner ℝ q (rows X i)| + 1) := by field_simp
    have a4 : η / (A + 2) * ((n k : ℝ)⁻¹ * ∑ i, |Inner.inner ℝ q (rows X i)| + 1) ≤ η := by
      refine (mul_le_mul_of_nonneg_left (show _ ≤ A + 2 by linarith)
        (by positivity)).trans (le_of_eq ?_)
      field_simp
    have a5 := key q (ξ θ')
    linarith

/-- Groups whose share is away from one half have contrast bounded away from the optimum. -/
theorem contrast_even (hP : PressureFormula) (hu : 0 < u) (hg : Access.Growing n d u) {δ : ℝ}
    (hδ : 0 < δ) : ∃ g > 0, g < best u ∧ Tendsto (fun k => gmat (Fin (n k)) (Fin (d k))
      {X | ∃ S : Finset (Fin (n k)), S.Nonempty ∧ S.card ≤ Sᶜ.card ∧ share S ≤ 1 / 2 - δ ∧
        ∃ q, ‖q‖ = 1 ∧ best u - g ≤ contrast (rows X) S q}) atTop (𝓝 0) := by
  obtain ⟨R, hR, e⟩ := exists_best hu
  have gt := best_gt hu
  obtain ⟨η, η0, H⟩ := lopsided_tested hR.1 u (θ₁ := Real.arsinh (2 * δ))
    (Real.arsinh_pos_iff.2 (by positivity))
  rw [e] at H
  set A := best u
  set g₀ := min η ((A - u) / 2)
  have g0 : 0 < g₀ := lt_min η0 (by linarith)
  have g1 : g₀ ≤ η := min_le_left _ _
  have g2 : g₀ ≤ (A - u) / 2 := min_le_right _ _
  have T := contrast_high hP hu hg (θ₁ := Real.arsinh (2 * δ)) (v := A - g₀)
    (by linarith) (fun θ hθ ε hε => by
      obtain ⟨ξ, h⟩ := H θ hθ (ε + (η - g₀)) (by linarith)
      refine ⟨ξ, ?_⟩
      have : A - η + (ε + (η - g₀)) = A - g₀ + ε := by ring
      rwa [this] at h) (half_pos g0)
  refine ⟨g₀ / 2, half_pos g0, by linarith, ?_⟩
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds T (fun _ => bot_le) fun k =>
    measure_mono ?_
  rintro X ⟨S, hS, hc, hs, q, hq, h⟩
  refine ⟨S, hS, hc, ?_, q, hq, by linarith⟩
  have hn := hg.pos k
  have sum := share_add hn S
  have w0 := share_pos hn hS
  have p0 : 0 < share Sᶜ := by linarith
  have s0 : 0 < √(share Sᶜ * share S) := Real.sqrt_pos.2 (mul_pos p0 w0)
  have s1 : 2 * √(share Sᶜ * share S) ≤ 1 := by
    have : √(share Sᶜ * share S) ≤ 1 / 2 := Real.sqrt_le_iff.2 ⟨by norm_num, by nlinarith [sq_nonneg (share Sᶜ - share S)]⟩
    linarith
  rw [Real.sinh_arsinh, le_div_iff₀ (by positivity)]
  nlinarith

/-- No group has contrast above the optimum. -/
theorem contrast_top (hP : PressureFormula) (hu : 0 < u) (hg : Access.Growing n d u) {ε : ℝ}
    (hε : 0 < ε) : Tendsto (fun k => gmat (Fin (n k)) (Fin (d k))
      {X | ∃ S : Finset (Fin (n k)), S.Nonempty ∧ S.card ≤ Sᶜ.card ∧
        ∃ q, ‖q‖ = 1 ∧ best u + ε ≤ contrast (rows X) S q}) atTop (𝓝 0) := by
  obtain ⟨R, hR, e⟩ := exists_best hu
  have T := contrast_high hP hu hg (θ₁ := 0) (v := best u) (best_gt hu)
    (fun θ hθ ε hε => e ▸ skew_tested hR.1 u hθ hε) hε
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds T (fun _ => bot_le) fun k =>
    measure_mono ?_
  rintro X ⟨S, hS, hc, q, hq, h⟩
  refine ⟨S, hS, hc, ?_, q, hq, h⟩
  have hn := hg.pos k
  rw [Real.sinh_zero]
  refine div_nonneg (sub_nonneg.2 ?_) (by positivity)
  unfold share; gcongr

end GaussianRounds

#print axioms GaussianRounds.contrast_even
#print axioms GaussianRounds.contrast_top
