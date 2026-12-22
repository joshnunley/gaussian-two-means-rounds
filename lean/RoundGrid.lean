import RoundBlocks
import RoundLead

/-! Grids with `m + 1` steps whose loss is at most any constant above the optimal one, divided by `m`. -/

open MeasureTheory Set Filter
open scoped Topology

noncomputable section

namespace GaussianRounds

variable {k : ℝ → ℝ} {K : ℝ}

/-- Consecutive blocks of equal length with prescribed numbers of steps. -/
lemma blocks_loss (hk : MonotoneOn k (Icc 0 1)) (h0 : ∀ x ∈ Icc (0 : ℝ) 1, 0 ≤ k x)
    (hK : ∀ x ∈ Icc (0 : ℝ) 1, k x ≤ K) {θ : ℝ} (hθ : 0 < θ) (hθ1 : θ < 1) {N : ℕ} (hN : 0 < N)
    {c : ℕ → ℕ} (hc : ∀ i < N, 0 < c i) : ∀ M ≤ N, ∃ t, Steps t (∑ i ∈ Finset.range M, c i) 0 (M / N) ∧
      miss k t (∑ i ∈ Finset.range M, c i) ≤ ∑ i ∈ Finset.range M,
        (1 / N * (k ((i + 1 : ℕ) / N) - k (i / N)) / (2 * (1 - θ)) / c i +
          (4 / θ ^ 2 * K) / (1 - θ) / c i ^ 2) := by
  have N0 : (0 : ℝ) < N := by exact_mod_cast hN
  intro M
  induction M with
  | zero => exact fun _ => ⟨fun _ => 0, ⟨rfl, by simp, fun j hj => by simp at hj⟩, by simp [miss]⟩
  | succ M ih =>
    intro hM
    obtain ⟨a, sa, la⟩ := ih (by omega)
    have M1 : ((M + 1 : ℕ) : ℝ) ≤ N := by exact_mod_cast hM
    obtain ⟨b, sb, lb⟩ := block_loss hk h0 hK hθ hθ1 (hc M hM) (x := (M : ℝ) / N)
      (y := ((M + 1 : ℕ) : ℝ) / N) (by positivity) (by gcongr; omega) ((div_le_one N0).2 M1)
    obtain ⟨t, st, lt⟩ := steps_glue h0 le_rfl ((div_le_one N0).2 M1) sa sb
    refine ⟨t, by rw [Finset.sum_range_succ]; exact st, ?_⟩
    rw [Finset.sum_range_succ c, Finset.sum_range_succ]
    refine lt.trans (add_le_add la (lb.trans (le_of_eq ?_)))
    rw [show ((M + 1 : ℕ) : ℝ) / N - M / N = 1 / N by push_cast; ring]

/-- **Allocation of steps to blocks** in proportion to the weights `q`. -/
theorem allocate (hk : MonotoneOn k (Icc 0 1)) (h0 : ∀ x ∈ Icc (0 : ℝ) 1, 0 ≤ k x)
    (hK : ∀ x ∈ Icc (0 : ℝ) 1, k x ≤ K) {N : ℕ} (hN : 0 < N) {q : ℕ → ℝ} (hq : ∀ i < N, 0 < q i)
    (hqk : ∀ i < N, 1 / N * (k ((i + 1 : ℕ) / N) - k (i / N)) ≤ q i ^ 2) {X : ℝ}
    (hX : (∑ i ∈ Finset.range N, q i) ^ 2 / 2 < X) :
    ∃ m₀ : ℕ, 0 < m₀ ∧ ∀ m ≥ m₀, ∃ t, Steps t (m + 1) 0 1 ∧ miss k t (m + 1) ≤ X / m := by
  set Q := ∑ i ∈ Finset.range N, q i with hQ
  have Q0 : 0 < Q := Finset.sum_pos (fun i hi => hq i (Finset.mem_range.1 hi))
    (Finset.nonempty_range_iff.2 hN.ne')
  have X0 : 0 < X := lt_of_le_of_lt (by positivity) hX
  -- a taper that keeps the constant below X
  obtain ⟨θ, hθ, hθ1, hθX⟩ : ∃ θ : ℝ, 0 < θ ∧ θ < 1 ∧ Q ^ 2 / (2 * (1 - θ)) < X := by
    have c : Tendsto (fun θ : ℝ => Q ^ 2 / (2 * (1 - θ))) (𝓝[>] 0) (𝓝 (Q ^ 2 / (2 * (1 - 0)))) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds (ContinuousAt.tendsto ?_)
      exact continuousAt_const.div (by fun_prop) (by norm_num)
    have e1 := c.eventually_lt_const (by simpa using hX)
    have e2 : ∀ᶠ θ : ℝ in 𝓝[>] 0, θ < 1 := tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
      |>.eventually_lt_const one_pos
    obtain ⟨θ, ⟨a, b⟩, d⟩ := ((e1.and e2).and self_mem_nhdsWithin).exists
    exact ⟨θ, d, b, a⟩
  have T0 : 0 < 1 - θ := by linarith
  set C := (4 / θ ^ 2 * K) / (1 - θ)
  have K0 : 0 ≤ K := (h0 0 (left_mem_Icc.2 zero_le_one)).trans (hK 0 (left_mem_Icc.2 zero_le_one))
  have C0 : 0 ≤ C := by positivity
  -- lower bounds for the numbers of steps
  set g : ℕ → ℝ → ℝ := fun i J => J * q i / Q - 1 with hg
  have lim : Tendsto (fun J : ℝ => ∑ i ∈ Finset.range N,
      (q i ^ 2 / (2 * (1 - θ)) * (J / g i J) + C * (J / g i J * (1 / g i J)))) atTop
        (𝓝 (∑ i ∈ Finset.range N, (q i ^ 2 / (2 * (1 - θ)) * (Q / q i) + C * (Q / q i * 0)))) := by
    refine tendsto_finsetSum _ fun i hi => ?_
    have qi := hq i (Finset.mem_range.1 hi)
    have g1 : Tendsto (g i) atTop atTop := by
      have : Tendsto (fun J : ℝ => q i / Q * J) atTop atTop := tendsto_id.const_mul_atTop (by positivity)
      refine (tendsto_atTop_add_const_right _ (-1) this).congr fun J => ?_
      simp only [g]; ring
    have g2 : Tendsto (fun J => J / g i J) atTop (𝓝 (Q / q i)) := by
      have a : Tendsto (fun J : ℝ => 1 / (q i / Q - 1 / J)) atTop (𝓝 (1 / (q i / Q - 0))) := by
        refine tendsto_const_nhds.div (tendsto_const_nhds.sub ?_) (by rw [sub_zero]; positivity)
        exact tendsto_const_nhds.div_atTop tendsto_id
      rw [sub_zero, one_div_div] at a
      refine a.congr' ?_
      filter_upwards [eventually_gt_atTop 0] with J hJ
      simp only [g]
      rw [show q i / Q - 1 / J = (J * q i / Q - 1) / J by field_simp, one_div_div]
    exact (g2.const_mul _).add ((g2.mul (tendsto_const_nhds.div_atTop g1)).const_mul _)
  have val : ∑ i ∈ Finset.range N, (q i ^ 2 / (2 * (1 - θ)) * (Q / q i) + C * (Q / q i * 0)) =
      Q ^ 2 / (2 * (1 - θ)) := by
    have : ∀ i ∈ Finset.range N, q i ^ 2 / (2 * (1 - θ)) * (Q / q i) + C * (Q / q i * 0) =
        q i * (Q / (2 * (1 - θ))) := fun i hi => by
      have := hq i (Finset.mem_range.1 hi)
      field_simp; ring
    rw [Finset.sum_congr rfl this, ← Finset.sum_mul, ← hQ]; ring
  rw [val] at lim
  have ev := (lim.comp (tendsto_natCast_atTop_atTop (R := ℝ))).eventually_le_const hθX
  have pos : ∀ᶠ J : ℕ in atTop, ∀ i ∈ Finset.range N, 1 ≤ g i J := by
    rw [Filter.eventually_all_finset]
    intro i hi
    have qi := hq i (Finset.mem_range.1 hi)
    filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop (2 * Q / q i)] with J hJ
    rw [div_le_iff₀ qi] at hJ
    simp only [g]
    rw [le_sub_iff_add_le, le_div_iff₀ Q0]; linarith
  obtain ⟨m₀, hm₀⟩ := eventually_atTop.1 (ev.and pos)
  refine ⟨m₀ + 1, by omega, fun m hm => ?_⟩
  obtain ⟨a1, a2⟩ := hm₀ (m + 1) (by omega)
  have J0 : (0 : ℝ) < (m + 1 : ℕ) := by positivity
  -- numbers of steps
  set F : ℕ → ℕ := fun i => ⌊((m + 1 : ℕ) : ℝ) * (∑ l ∈ Finset.range i, q l) / Q⌋₊ with hF
  have Fm' : ∀ i < N, F i ≤ F (i + 1) := fun i hi => by
    refine Nat.floor_mono ?_
    rw [Finset.sum_range_succ]
    have := (hq i hi).le
    gcongr; linarith
  have cnt : ∀ i < N, g i (m + 1 : ℕ) ≤ ((F (i + 1) - F i : ℕ) : ℝ) := fun i hi => by
    rw [Nat.cast_sub (Fm' i hi)]
    have p0 : 0 ≤ ∑ l ∈ Finset.range i, q l :=
      Finset.sum_nonneg fun l hl => (hq l ((Finset.mem_range.1 hl).trans hi)).le
    have b1 := Nat.floor_le (a := ((m + 1 : ℕ) : ℝ) * (∑ l ∈ Finset.range i, q l) / Q) (by positivity)
    have b2 := Nat.lt_floor_add_one (((m + 1 : ℕ) : ℝ) * (∑ l ∈ Finset.range (i + 1), q l) / Q)
    have b3 : ((m + 1 : ℕ) : ℝ) * (∑ l ∈ Finset.range (i + 1), q l) / Q =
        ((m + 1 : ℕ) : ℝ) * (∑ l ∈ Finset.range i, q l) / Q + ((m + 1 : ℕ) : ℝ) * q i / Q := by
      rw [Finset.sum_range_succ]; ring
    simp only [g, F]
    linarith
  have tel : ∑ i ∈ Finset.range N, (F (i + 1) - F i) = m + 1 := by
    have : ∀ M ≤ N, ∑ i ∈ Finset.range M, (F (i + 1) - F i) = F M - F 0 := by
      intro M
      induction M with
      | zero => simp
      | succ M ih =>
        intro hM
        rw [Finset.sum_range_succ, ih (by omega)]
        have c1 := Fm' M (by omega)
        have c2 : F 0 = 0 := by simp [F]
        omega
    rw [this N le_rfl]
    have c2 : F 0 = 0 := by simp [F]
    have c3 : F N = m + 1 := by
      simp only [F]; rw [← hQ, mul_div_assoc, div_self Q0.ne', mul_one, Nat.floor_natCast]
    rw [c2, c3, Nat.sub_zero]
  have cp : ∀ i < N, 0 < F (i + 1) - F i := fun i hi => by
    have : (1 : ℝ) ≤ ((F (i + 1) - F i : ℕ) : ℝ) := (a2 i (Finset.mem_range.2 hi)).trans (cnt i hi)
    exact_mod_cast lt_of_lt_of_le one_pos this
  obtain ⟨t, st, lt⟩ := blocks_loss hk h0 hK hθ hθ1 hN cp N le_rfl
  rw [tel] at st lt
  rw [div_self (by exact_mod_cast hN.ne' : (N : ℝ) ≠ 0)] at st
  refine ⟨t, st, lt.trans ?_⟩
  have m0 : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have fin : ∑ i ∈ Finset.range N, (1 / N * (k ((i + 1 : ℕ) / N) - k (i / N)) / (2 * (1 - θ)) /
      ((F (i + 1) - F i : ℕ) : ℝ) + C / ((F (i + 1) - F i : ℕ) : ℝ) ^ 2) ≤ X / (m + 1 : ℕ) := by
    rw [le_div_iff₀ J0, Finset.sum_mul]
    refine le_trans (Finset.sum_le_sum fun i hi => ?_) a1
    have hi' := Finset.mem_range.1 hi
    have g0 : 0 < g i (m + 1 : ℕ) := lt_of_lt_of_le one_pos (a2 i hi)
    have b := cnt i hi'
    have b0 := g0.trans_le b
    set G := g i (m + 1 : ℕ)
    set c := ((F (i + 1) - F i : ℕ) : ℝ)
    set J := ((m + 1 : ℕ) : ℝ)
    have w := hqk i hi'
    calc _ ≤ (q i ^ 2 / (2 * (1 - θ)) / c + C / c ^ 2) * J := by gcongr
      _ ≤ (q i ^ 2 / (2 * (1 - θ)) / G + C / G ^ 2) * J := by gcongr
      _ = _ := by field_simp
  refine fin.trans ?_
  push_cast
  gcongr
  linarith

variable {R γ : ℝ → ℝ}

/-- **Grids that attain the optimal constant.** -/
theorem exists_times (h : Rate R) (h1 : 0 < R 1) (hγ : Wedge γ)
    (e : ∀ t ∈ Icc (0 : ℝ) 1, R t = tail (R 1) γ t) {X : ℝ}
    (hX : (∫ t in (0 : ℝ)..1, 1 / R t * √(γ t)) ^ 2 / 2 < X) :
    ∃ m₀ : ℕ, 0 < m₀ ∧ ∀ m ≥ m₀, ∃ t, Steps t (m + 1) 0 1 ∧
      miss (fun s => 1 / R s) t (m + 1) ≤ X / m := by
  have hf := (hγ.sqrt).price h h1
  set f : ℝ → ℝ := fun t => 1 / R t * √(γ t) with hfd
  set I := ∫ t in (0 : ℝ)..1, f t
  have I0 : 0 ≤ I := by
    refine intervalIntegral.integral_nonneg_of_ae_restrict zero_le_one ?_
    rw [← restrict_Ioo_eq_restrict_Icc]
    exact (ae_restrict_iff' measurableSet_Ioo).2 (Eventually.of_forall fun t ht => hf.nonneg t ht)
  set K := 1 / R 1
  have K0 : 0 < K := by positivity
  -- number of blocks
  obtain ⟨N, hN, hNX⟩ : ∃ N : ℕ, 0 < N ∧ (I + √(1 / N * K) + 1 / N) ^ 2 / 2 < X := by
    have z : Tendsto (fun N : ℕ => (1 : ℝ) / N) atTop (𝓝 0) := tendsto_one_div_atTop_nhds_zero_nat
    have a : Tendsto (fun N : ℕ => (I + √(1 / N * K) + 1 / N) ^ 2 / 2) atTop
        (𝓝 ((I + √(0 * K) + 0) ^ 2 / 2)) :=
      (((tendsto_const_nhds.add ((Real.continuous_sqrt.tendsto _).comp (z.mul_const K))).add z).pow 2).div_const 2
    rw [zero_mul, Real.sqrt_zero, add_zero, add_zero] at a
    obtain ⟨N, a1, a2⟩ := ((a.eventually_lt_const hX).and (eventually_gt_atTop 0)).exists
    exact ⟨N, a2, a1⟩
  have N0 : (0 : ℝ) < N := by exact_mod_cast hN
  have kmono : MonotoneOn (fun s => 1 / R s) (Icc 0 1) := fun s hs t ht hst =>
    one_div_le_one_div_of_le (low_price h h1 ht).2 (h.toCone.anti hs ht hst)
  have nm : ∀ i ≤ N, (i : ℝ) / N ∈ Icc (0 : ℝ) 1 := fun i hi =>
    ⟨by positivity, (div_le_one N0).2 (by exact_mod_cast hi)⟩
  set E : ℕ → ℝ := fun i => 1 / N * (1 / R ((i + 1 : ℕ) / N) - 1 / R (i / N)) with hE
  have E0 : ∀ i < N, 0 ≤ E i := fun i hi => mul_nonneg (by positivity) (sub_nonneg.2
    (kmono (nm i hi.le) (nm (i + 1) hi) (by gcongr; omega)))
  -- blocks before the last one
  have inner : ∀ i, i + 1 < N → √(E i) ≤ 1 / N * f ((i + 1 : ℕ) / N) := by
    intro i hi
    have mi := nm i (by omega)
    have mi' := nm (i + 1) hi.le
    have o' : ((i + 1 : ℕ) : ℝ) / N ∈ Ioo (0 : ℝ) 1 :=
      ⟨by positivity, (div_lt_one N0).2 (by exact_mod_cast hi)⟩
    have r1 := (low_price h h1 mi).2
    have r2 := (low_price h h1 mi').2
    have r3 := h.toCone.anti mi mi' (by gcongr; omega)
    have dr : R (i / N) - R ((i + 1 : ℕ) / N) ≤ 1 / N * γ ((i + 1 : ℕ) / N) := by
      have c := (cell_int hγ hN (k := i) hi.le).2 hi
      rw [e _ mi, e _ mi', tail, tail]
      have := intervalIntegral.integral_add_adjacent_intervals (hγ.int_sub mi mi')
        (hγ.int_sub mi' (right_mem_Icc.2 zero_le_one))
      linarith
    refine Real.sqrt_le_iff.2 ⟨mul_nonneg (by positivity) (hf.nonneg _ o'), ?_⟩
    have sq : (1 / (N : ℝ) * f ((i + 1 : ℕ) / N)) ^ 2 =
        1 / N * ((1 / N * γ ((i + 1 : ℕ) / N)) / R ((i + 1 : ℕ) / N) ^ 2) := by
      simp only [f]
      rw [mul_pow, mul_pow, Real.sq_sqrt (hγ.nonneg _ o')]; ring
    rw [sq]
    simp only [E]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [show 1 / R ((i + 1 : ℕ) / N) - 1 / R (i / N) = (R (i / N) - R ((i + 1 : ℕ) / N)) /
      (R ((i + 1 : ℕ) / N) * R (i / N)) by field_simp]
    have d0 : 0 ≤ R (i / N) - R ((i + 1 : ℕ) / N) := sub_nonneg.2 r3
    refine div_le_div₀ (d0.trans dr) dr (by positivity) ?_
    rw [pow_two]; exact mul_le_mul_of_nonneg_left r3 r2.le
  have total : ∑ i ∈ Finset.range N, √(E i) ≤ I + √(1 / N * K) := by
    obtain ⟨M, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hN.ne'
    rw [Finset.sum_range_succ]
    refine add_le_add ?_ (Real.sqrt_le_sqrt ?_)
    · refine le_trans (Finset.sum_le_sum fun i hi => inner i (by have := Finset.mem_range.1 hi; omega)) ?_
      have g := lower_grid hf hN (m := M + 1) le_rfl
      rw [Finset.sum_Ico_eq_sum_range] at g
      refine le_trans (le_of_eq (Finset.sum_congr (by simp) fun i _ => ?_)) g
      rw [add_comm 1 i]
    · have a := (low_price h h1 (nm M (by omega))).2
      have b : ((M + 1 : ℕ) : ℝ) / (M.succ : ℕ) = 1 := div_self (by positivity)
      simp only [E, b]
      have : 0 ≤ 1 / R (M / (M.succ : ℕ)) := by positivity
      gcongr
      linarith
  refine allocate kmono (fun s hs => (one_div_pos.2 (low_price h h1 hs).2).le)
    (K := K) (fun s hs => one_div_le_one_div_of_le h1 (low_price h h1 hs).1) hN
    (q := fun i => √(E i) + 1 / N ^ 2) (fun i _ => by positivity) (fun i hi => ?_) ?_
  · have a := Real.sq_sqrt (E0 i hi)
    have b := Real.sqrt_nonneg (E i)
    have c : (0 : ℝ) ≤ 1 / N ^ 2 := by positivity
    change E i ≤ _
    nlinarith
  · refine lt_of_le_of_lt ?_ hNX
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have : (N : ℝ) * (1 / N ^ 2) = 1 / N := by field_simp
    rw [this]
    have p : 0 ≤ ∑ i ∈ Finset.range N, √(E i) := Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _
    gcongr

end GaussianRounds
