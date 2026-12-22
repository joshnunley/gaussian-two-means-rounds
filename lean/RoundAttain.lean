import RoundPlace
import RoundGrid

/-! **A schedule that attains the constant of Theorem 3.** The displacement is built from a nearly
optimal sign, whose predictions follow the constraint up to any time before the end. -/

open MeasureTheory ProbabilityTheory Set Filter Matrix
open scoped NNReal Topology ENNReal

noncomputable section

namespace GaussianRounds

variable {R γ : ℝ → ℝ} {u : ℝ}

/-- The limiting load is at most the price of the budget. -/
lemma pay_load (h : Best u R) (hγ : Wedge γ) (e : ∀ t ∈ Icc (0 : ℝ) 1, R t = tail (R 1) γ t)
    (hc : ∀ t, 0 ≤ t → t < 1 → Gamma R t = pay u R t) :
    IntervalIntegrable (fun s => γ s * pay u R s) volume 0 1 ∧
      R 1 + ∫ s in (0 : ℝ)..1, γ s * pay u R s ≤ u ^ 2 * ∫ t in (0 : ℝ)..1, 1 / R t := by
  have i : IntervalIntegrable (fun s => γ s * pay u R s) volume 0 1 :=
    hγ.int.mul_continuousOn (by rw [uIcc_of_le zero_le_one]; exact pay_cont h)
  refine ⟨i, ?_⟩
  have a := lower h hγ e
  have b : ∫ s in (0 : ℝ)..1, γ s * Gamma R s = ∫ s in (0 : ℝ)..1, γ s * pay u R s := by
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [ioo_ae] with s hs hs'
    rw [hc s (hs hs').1.le (hs hs').2]
  rwa [b] at a

/-- **Load of a sign that follows the constraint.** -/
lemma load_follow (h : Best u R) (hγ : Wedge γ) (e : ∀ t ∈ Icc (0 : ℝ) 1, R t = tail (R 1) γ t)
    (hc : ∀ t, 0 ≤ t → t < 1 → Gamma R t = pay u R t) {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {n : ℕ} (hn : 0 < n) (W : Walk μ n (mesh n)) {T : Ω → ℝ} {s ε : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) (hε : 0 ≤ ε)
    (hG : ∀ k ≤ n, (k : ℝ) / n ≤ s → W.Gam T k ≤ pay u R ((k : ℝ) / n) + ε) :
    W.load R T ≤ u ^ 2 * (∫ t in (0 : ℝ)..1, 1 / R t) + ε * R 0 + (R s - R 1) := by
  have C := h.1.toCone
  have n0 : (0 : ℝ) < n := by exact_mod_cast hn
  obtain ⟨ii, le⟩ := pay_load h hγ e hc
  set a : ℕ → ℝ := fun k => R (node n k) - R (node n (k + 1)) with ha
  have a0 : ∀ k, 0 ≤ a k := fun k => sub_nonneg.2
    (C.anti (node_mem n k) (node_mem n (k + 1)) (node_mono n k.le_succ))
  have P0 : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ pay u R t := fun t ht => (pay_mem h ht).1
  -- cells
  have cell1 : ∀ k < n, a k * pay u R (node n k) ≤ ∫ t in node n k..node n (k + 1), γ t * pay u R t := by
    intro k _
    have mk := node_mem n k
    have mk' := node_mem n (k + 1)
    have mm := node_mono n k.le_succ
    have j : IntervalIntegrable γ volume (node n k) (node n (k + 1)) := hγ.int_sub mk mk'
    have eq : a k = ∫ t in node n k..node n (k + 1), γ t := by
      have := intervalIntegral.integral_add_adjacent_intervals j
        (hγ.int_sub mk' (right_mem_Icc.2 zero_le_one))
      simp only [a]
      rw [e _ mk, e _ mk', tail, tail]; linarith
    rw [eq, ← intervalIntegral.integral_mul_const]
    refine intervalIntegral.integral_mono_on_of_le_Ioo mm (j.mul_const _) (ii.mono_set ?_) fun t ht => ?_
    · rw [uIcc_of_le mm, uIcc_of_le zero_le_one]; exact Icc_subset_Icc mk.1 mk'.2
    · have t1 : t ∈ Ioo (0 : ℝ) 1 := ⟨mk.1.trans_lt ht.1, ht.2.trans_le mk'.2⟩
      exact mul_le_mul_of_nonneg_left (pay_mono h mk ⟨t1.1.le, t1.2.le⟩ ht.1.le) (hγ.nonneg t t1)
  have all : ∑ k ∈ Finset.range n, a k * pay u R (node n k) ≤ ∫ t in (0 : ℝ)..1, γ t * pay u R t := by
    refine (Finset.sum_le_sum fun k hk => cell1 k (Finset.mem_range.1 hk)).trans (le_of_eq ?_)
    rw [intervalIntegral.sum_integral_adjacent_intervals fun k _ => ii.mono_set ?_, node_zero, node_end hn]
    rw [uIcc_of_le (node_mono n k.le_succ), uIcc_of_le zero_le_one]
    exact Icc_subset_Icc (node_mem n k).1 (node_mem n (k + 1)).2
  have tele : ∀ m, ∑ k ∈ Finset.range m, a k = R 0 - R (node n m) := fun m => by
    have := Finset.sum_range_sub' (fun k => R (node n k)) m
    simp only [a]; rw [this, node_zero]
  -- steps after s
  have late : ∑ k ∈ Finset.range n, (if (k : ℝ) / n ≤ s then 0 else a k) ≤ R s - R 1 := by
    have g : ∀ m ≤ n, ∑ k ∈ Finset.range m, (if (k : ℝ) / n ≤ s then 0 else a k) ≤
        R s - R (max s (node n m)) := by
      intro m
      induction m with
      | zero => intro _; simp [node_zero, max_eq_left hs.1]
      | succ m ih =>
        intro hm
        rw [Finset.sum_range_succ]
        have := ih (by omega)
        have nm : node n m = m / n := node_of_le (by omega)
        split_ifs with c
        · rw [max_eq_left (nm ▸ c)] at this
          have := C.anti hs ⟨hs.1.trans (le_max_left _ _), max_le hs.2 (node_mem n (m + 1)).2⟩
            (le_max_left s (node n (m + 1)))
          linarith
        · have c' := (not_le.1 c).le
          rw [max_eq_right (nm ▸ c')] at this
          rw [max_eq_right (c'.trans (nm ▸ node_mono n m.le_succ))]
          simp only [a]; linarith
    have := g n le_rfl
    rwa [node_end hn, max_eq_right hs.2] at this
  have main : ∀ k ∈ Finset.range n, a k * W.Gam T k ≤ a k * pay u R (node n k) + ε * a k +
      (if (k : ℝ) / n ≤ s then 0 else a k) := fun k hk => by
    have hk := (Finset.mem_range.1 hk).le
    have nk : node n k = k / n := node_of_le hk
    have p0 := mul_nonneg (a0 k) (P0 _ (node_mem n k))
    have p1 := mul_nonneg hε (a0 k)
    split_ifs with c
    · have := mul_le_mul_of_nonneg_left (hG k hk c) (a0 k)
      rw [nk]; linarith
    · have := mul_le_mul_of_nonneg_left (Walk.Gam_le (W := W) T k) (a0 k)
      linarith
  have sum := Finset.sum_le_sum main
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, tele, node_end hn] at sum
  have r1 : 0 ≤ ε * R 1 := mul_nonneg hε C.last
  unfold Walk.load
  change ∑ k ∈ Finset.range n, a k * W.Gam T k + R 1 ≤ _
  linarith

/-- Cauchy--Schwarz on one step. -/
lemma cell_sq (h : Best u R) (h1 : 0 < R 1) {s t : ℝ} (hs : 0 ≤ s) (hst : s < t) (ht : t ≤ 1) :
    (u * ∫ x in s..t, 1 / R x) ^ 2 ≤ (t - s) * (pay u R t - pay u R s) := by
  have ms : s ∈ Icc (0 : ℝ) 1 := ⟨hs, hst.le.trans ht⟩
  have mt : t ∈ Icc (0 : ℝ) 1 := ⟨hs.trans hst.le, ht⟩
  obtain ⟨eq, j⟩ := pay_sub h ms mt
  have sub : uIcc s t ⊆ uIcc 0 1 := by
    rw [uIcc_of_le hst.le, uIcc_of_le zero_le_one]; exact Icc_subset_Icc hs ht
  have i := h.1.inv.mono_set sub
  have L := sub_pos.2 hst
  set I := ∫ x in s..t, 1 / R x with hI
  set c := I / (t - s) with hc
  have a : 0 ≤ ∫ x in s..t, (u ^ 2 / R x ^ 2 - (2 * c * u ^ 2 * (1 / R x) - c ^ 2 * u ^ 2)) := by
    refine intervalIntegral.integral_nonneg hst.le fun x hx => ?_
    have := (low_price h.1 h1 ⟨hs.trans hx.1, hx.2.trans ht⟩).2
    have e : u ^ 2 / R x ^ 2 - (2 * c * u ^ 2 * (1 / R x) - c ^ 2 * u ^ 2) =
        (u * (1 / R x - c)) ^ 2 := by field_simp; ring
    rw [e]; exact sq_nonneg _
  rw [intervalIntegral.integral_sub j ((i.const_mul _).sub (by simp)), intervalIntegral.integral_sub
    (i.const_mul _) (by simp), intervalIntegral.integral_const_mul, intervalIntegral.integral_const,
    ← eq, smul_eq_mul, ← hI] at a
  have ci : I = c * (t - s) := by rw [hc]; field_simp
  rw [ci] at a ⊢
  nlinarith

/-- **Value of a grid.** -/
theorem grid_value (h : Best u R) (hu : 0 < u) (h1 : 0 < R 1) (hγ : Wedge γ)
    (e : ∀ t ∈ Icc (0 : ℝ) 1, R t = tail (R 1) γ t)
    (hc : ∀ t, 0 ≤ t → t < 1 → Gamma R t = pay u R t) {m : ℕ} {t : ℕ → ℝ}
    (ht : Steps t (m + 1) 0 1) {ε : ℝ} (hε : 0 < ε) : ∃ ν ∈ Access.roundOutputs 1 m u,
      total u R - u ^ 2 * miss (fun s => 1 / R s) t (m + 1) - ε ≤ ∫ x, |x 0| ∂ν ∧
        ∫ x, x 0 ∂ν = 0 := by
  have C := h.1.toCone
  have tm : ∀ j ≤ m + 1, t j ∈ Icc (0 : ℝ) 1 := fun j hj => ht.mem hj
  have tl : t m < 1 := ht.stop ▸ ht.inc m (by omega)
  have R0 : 0 < R 0 := (low_price h.1 h1 (left_mem_Icc.2 zero_le_one)).2
  -- a time after the last cut where the price is close to its end
  obtain ⟨s, s1, s2, s3⟩ : ∃ s, t m ≤ s ∧ s < 1 ∧ R s - R 1 ≤ ε := by
    have c : ContinuousWithinAt R (Icc 0 1) 1 := C.cont 1 (right_mem_Icc.2 zero_le_one)
    have c' : Tendsto R (𝓝[<] 1) (𝓝 (R 1)) := c.tendsto.mono_left
      (nhdsWithin_le_of_mem (Icc_mem_nhdsLT_of_mem ⟨one_pos, le_rfl⟩))
    have a1 := c'.eventually_le_const (by linarith : R 1 < R 1 + ε)
    have a2 : ∀ᶠ s : ℝ in 𝓝[<] 1, t m ≤ s ∧ s < 1 :=
      Filter.eventually_of_mem (Ioo_mem_nhdsLT tl) fun s hs => ⟨hs.1.le, hs.2⟩
    obtain ⟨s, b1, b2⟩ := (a1.and a2).exists
    exact ⟨s, b2.1, b2.2, by linarith⟩
  have ms : s ∈ Icc (0 : ℝ) 1 := ⟨(tm m (by omega)).1.trans s1, s2.le⟩
  set G : ℕ → ℝ := fun l => pay u R (t (l + 1)) - pay u R (t l) with hG
  have G0 : ∀ l < m + 1, 0 < G l := fun l hl => by
    have a := cell_sq h h1 (tm l hl.le).1 (ht.inc l hl) (tm (l + 1) hl).2
    have L := sub_pos.2 (ht.inc l hl)
    have b : 0 < ∫ x in t l..t (l + 1), 1 / R x := by
      refine intervalIntegral.intervalIntegral_pos_of_pos_on (h.1.inv.mono_set ?_) (fun x hx => ?_)
        (ht.inc l hl)
      · rw [uIcc_of_le (ht.inc l hl).le, uIcc_of_le zero_le_one]
        exact Icc_subset_Icc (tm l hl.le).1 (tm (l + 1) hl).2
      · exact one_div_pos.2 (low_price h.1 h1 ⟨(tm l hl.le).1.trans hx.1.le,
          hx.2.le.trans (tm (l + 1) hl).2⟩).2
    have c : 0 < (t (l + 1) - t l) * G l := lt_of_lt_of_le (by positivity) a
    exact (mul_pos_iff_of_pos_left L).1 c
  set V : ℝ := ∑ l ∈ Finset.range m, √((t (l + 2) - t (l + 1)) * G l) with hV
  -- comparison with the loss of the grid
  have goal1 : u ^ 2 * (∫ x in (0 : ℝ)..1, 1 / R x) - u * V ≤
      u ^ 2 * miss (fun s => 1 / R s) t (m + 1) := by
    have a : ∫ x in (0 : ℝ)..1, 1 / R x = ∑ j ∈ Finset.range (m + 1), cell (fun s => 1 / R s) t j := by
      unfold cell
      rw [intervalIntegral.sum_integral_adjacent_intervals fun k hk => h.1.inv.mono_set ?_, ht.start,
        ht.stop]
      rw [uIcc_of_le (ht.inc k hk).le, uIcc_of_le zero_le_one]
      exact Icc_subset_Icc (tm k hk.le).1 (tm (k + 1) hk).2
    have b : u ^ 2 * ∑ j ∈ Finset.range m, cell (fun s => 1 / R s) t j *
        √((t (j + 2) - t (j + 1)) / (t (j + 1) - t j)) ≤ u * V := by
      rw [pow_two, mul_assoc, Finset.mul_sum]
      refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun l hl => ?_) hu.le
      have hl := Finset.mem_range.1 hl
      have q := cell_sq h h1 (tm l (by omega)).1 (ht.inc l (by omega)) (tm (l + 1) (by omega)).2
      have L := sub_pos.2 (ht.inc l (by omega))
      have L' := sub_pos.2 (ht.inc (l + 1) (by omega))
      refine Real.le_sqrt_of_sq_le ?_
      rw [← mul_assoc, mul_pow, Real.sq_sqrt (div_nonneg L'.le L.le)]
      calc _ ≤ (t (l + 1) - t l) * G l * ((t (l + 2) - t (l + 1)) / (t (l + 1) - t l)) :=
            mul_le_mul_of_nonneg_right q (div_nonneg L'.le L.le)
        _ = _ := by field_simp
    unfold miss
    rw [a, mul_sub, Nat.add_sub_cancel]
    linarith
  -- a small error for the sign
  obtain ⟨ε', p1, p2, p3⟩ : ∃ ε' > 0, (∀ l ∈ Finset.range m, 2 * ε' < G l) ∧
      ε' + ε' * R 0 / 2 ≤ ε / 8 ∧
        u * V - ε / 8 < u * ∑ l ∈ Finset.range m, √((t (l + 2) - t (l + 1)) * (G l - 2 * ε')) := by
    have z : Tendsto (fun x : ℝ => x) (𝓝[>] 0) (𝓝 0) := tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
    have a1 : ∀ᶠ x : ℝ in 𝓝[>] 0, ∀ l ∈ Finset.range m, 2 * x < G l := by
      rw [Filter.eventually_all_finset]
      intro l hl
      have := z.const_mul 2
      rw [mul_zero] at this
      exact this.eventually_lt_const (G0 l (by have := Finset.mem_range.1 hl; omega))
    have a2 : ∀ᶠ x : ℝ in 𝓝[>] 0, x + x * R 0 / 2 ≤ ε / 8 := by
      have := z.add ((z.mul_const (R 0)).div_const 2)
      rw [zero_mul, zero_div, add_zero] at this
      exact this.eventually_le_const (by positivity)
    have a3 : ∀ᶠ x : ℝ in 𝓝[>] 0, u * V - ε / 8 <
        u * ∑ l ∈ Finset.range m, √((t (l + 2) - t (l + 1)) * (G l - 2 * x)) := by
      have : Tendsto (fun x : ℝ => u * ∑ l ∈ Finset.range m, √((t (l + 2) - t (l + 1)) * (G l - 2 * x)))
          (𝓝[>] 0) (𝓝 (u * ∑ l ∈ Finset.range m, √((t (l + 2) - t (l + 1)) * (G l - 2 * 0)))) :=
        (tendsto_finsetSum _ fun l _ => (Real.continuous_sqrt.tendsto _).comp
          ((tendsto_const_nhds.sub (z.const_mul 2)).const_mul _)).const_mul u
      simp only [mul_zero, sub_zero] at this
      exact this.eventually_const_lt (by linarith)
    obtain ⟨x, ⟨⟨b1, b2⟩, b3⟩, b4⟩ := (((a1.and a2).and a3).and self_mem_nhdsWithin).exists
    exact ⟨x, b4, b1, b2, b3⟩
  obtain ⟨_, -, key⟩ := anchor h h1 hc one_pos
  obtain ⟨N₀, N0, sig⟩ := key ε' p1 s s2
  -- cuts on a fine grid
  set q : ℕ → ℕ → ℕ := fun n j => ⌊(n : ℝ) * t j⌋₊ with hq
  have qlim : ∀ j ≤ m + 1, Tendsto (fun n : ℕ => (q n j : ℝ) / n) atTop (𝓝 (t j)) := fun j hj => by
    have a := (tendsto_nat_floor_mul_div_atTop (R := ℝ) (tm j hj).1).comp tendsto_natCast_atTop_atTop
    refine a.congr fun n => ?_
    simp only [Function.comp, q, mul_comm]
  have wlim : ∀ j < m + 1, Tendsto (fun n : ℕ => width (q n) j / n) atTop (𝓝 (t (j + 1) - t j)) :=
    fun j hj => by
      refine ((qlim (j + 1) hj).sub (qlim j hj.le)).congr fun n => ?_
      unfold width; ring
  have plim : ∀ j ≤ m + 1, Tendsto (fun n : ℕ => pay u R ((q n j : ℝ) / n)) atTop (𝓝 (pay u R (t j))) := by
    intro j hj
    have c := pay_cont h (t j) (tm j hj)
    refine c.tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨qlim j hj, ?_⟩)
    filter_upwards [eventually_gt_atTop 0] with n hn
    have n0 : (0 : ℝ) < n := by exact_mod_cast hn
    refine ⟨by positivity, (div_le_one n0).2 ?_⟩
    have a := Nat.floor_le (mul_nonneg n0.le (tm j hj).1)
    have b := mul_le_mul_of_nonneg_left (tm j hj).2 n0.le
    simp only [q]; linarith
  have b1 : ∀ᶠ n : ℕ in atTop, ∀ j ∈ Finset.range (m + 1), 0 < width (q n) j / n := by
    rw [Filter.eventually_all_finset]
    exact fun j hj => (wlim j (Finset.mem_range.1 hj)).eventually_const_lt
      (sub_pos.2 (ht.inc j (Finset.mem_range.1 hj)))
  have b2 : ∀ᶠ n : ℕ in atTop, ∀ l ∈ Finset.range m,
      2 * ε' < pay u R ((q n (l + 1) : ℝ) / n) - pay u R ((q n l : ℝ) / n) := by
    rw [Filter.eventually_all_finset]
    intro l hl
    have hl' := Finset.mem_range.1 hl
    exact ((plim (l + 1) (by omega)).sub (plim l (by omega))).eventually_const_lt (p2 l hl)
  have b3 : ∀ᶠ n : ℕ in atTop, u * V - ε / 8 < u * ∑ l ∈ Finset.range m,
      √(width (q n) (l + 1) / n * (pay u R ((q n (l + 1) : ℝ) / n) - pay u R ((q n l : ℝ) / n) -
        2 * ε')) := by
    refine Tendsto.eventually_const_lt p3.2 (Tendsto.const_mul u (tendsto_finsetSum _ fun l hl => ?_))
    have hl' := Finset.mem_range.1 hl
    exact (Real.continuous_sqrt.tendsto _).comp ((wlim (l + 1) (by omega)).mul
      (((plim (l + 1) (by omega)).sub (plim l (by omega))).sub tendsto_const_nhds))
  obtain ⟨n₁, hn₁⟩ := eventually_atTop.1 ((b1.and b2).and b3)
  obtain ⟨n, hn⟩ : ∃ n, n = N₀ * (n₁ + 1) := ⟨_, rfl⟩
  have nn : n₁ + 1 ≤ n := hn ▸ Nat.le_mul_of_pos_left _ N0
  have npos : 0 < n := by omega
  have n0 : (0 : ℝ) < n := by exact_mod_cast npos
  obtain ⟨⟨c1, c2⟩, c3⟩ := hn₁ n (by omega)
  obtain ⟨T, sT, vT, gT, -⟩ := sig (n₁ + 1) (by omega) n hn (seeded n)
  have cut : Cut (q n) (m + 1) n := by
    refine ⟨by simp [q, ht.start], by simp [q, ht.stop], fun j hj => ?_⟩
    have a := (div_pos_iff_of_pos_right n0).1 (c1 j (Finset.mem_range.2 hj))
    unfold width at a
    exact_mod_cast sub_pos.1 a
  have qn : ∀ j ≤ m, q n j ≤ n ∧ (q n j : ℝ) / n ≤ s := fun j hj => by
    refine ⟨(cut.mono j (m + 1) (by omega) le_rfl).trans cut.last.le, ?_⟩
    rw [div_le_iff₀ n0]
    have a := Nat.floor_le (mul_nonneg n0.le (tm j (by omega)).1)
    have b := mul_le_mul_of_nonneg_left ((ht.mono j m hj (by omega)).trans s1) n0.le
    simp only [q]; linarith
  have gd : ∀ l < m, pay u R ((q n (l + 1) : ℝ) / n) - pay u R ((q n l : ℝ) / n) - 2 * ε' ≤
      (seeded n).Gam T (q n (l + 1)) - (seeded n).Gam T (q n l) := fun l hl => by
    have a := abs_le.1 (gT _ (qn (l + 1) hl).1 (qn (l + 1) hl).2)
    have b := abs_le.1 (gT _ (qn l hl.le).1 (qn l hl.le).2)
    linarith [a.1, b.2]
  obtain ⟨ν, hν, val, mean⟩ := sign_schedule (u := u) npos cut sT fun l hl =>
    lt_of_lt_of_le (by linarith [c2 l (Finset.mem_range.2 hl)]) (gd l hl)
  refine ⟨ν, hν, le_trans ?_ val, mean⟩
  have s4 : u * ∑ l ∈ Finset.range m, √(width (q n) (l + 1) / n *
      (pay u R ((q n (l + 1) : ℝ) / n) - pay u R ((q n l : ℝ) / n) - 2 * ε')) ≤
      u * ∑ l ∈ Finset.range m, √(width (q n) (l + 1) / n *
        ((seeded n).Gam T (q n (l + 1)) - (seeded n).Gam T (q n l))) := by
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun l hl => Real.sqrt_le_sqrt ?_) hu.le
    have hl' := Finset.mem_range.1 hl
    exact mul_le_mul_of_nonneg_left (gd l hl') (c1 (l + 1) (Finset.mem_range.2 (by omega))).le
  have ld := load_follow h hγ e hc npos (seeded n) ms p1.le
    fun k hk hks => sub_le_iff_le_add'.1 (abs_le.1 (gT k hk hks)).2
  have sc : (seeded n).score R T = ∫ p, T p * (seeded n).pos n p ∂(Access.inputs n (even n)) +
    (seeded n).load R T / 2 := rfl
  have tt : total u R = u ^ 2 / 2 * (∫ t in (0 : ℝ)..1, 1 / R t) + value R := rfl
  linarith [p3.1]

/-- **A schedule attaining the constant.** -/
theorem schedule_gain (h : Best u R) (hu : 0 < u) (h1 : 0 < R 1) (hγ : Wedge γ)
    (e : ∀ t ∈ Icc (0 : ℝ) 1, R t = tail (R 1) γ t)
    (hc : ∀ t, 0 ≤ t → t < 1 → Gamma R t = pay u R t) {X : ℝ}
    (hX : u ^ 2 / 2 * (∫ t in (0 : ℝ)..1, 1 / R t * √(γ t)) ^ 2 < X) :
    ∃ m₀ : ℕ, 0 < m₀ ∧ ∀ m ≥ m₀, ∃ ν ∈ Access.roundOutputs 1 m u,
      total u R - X / m ≤ ∫ x, |x 0| ∂ν ∧ ∫ x, x 0 ∂ν = 0 := by
  set I := (∫ t in (0 : ℝ)..1, 1 / R t * √(γ t)) ^ 2
  have u2 : 0 < u ^ 2 := by positivity
  obtain ⟨Y, y1, y2⟩ := exists_between hX
  obtain ⟨m₀, m0, key⟩ := exists_times h.1 h1 hγ e (X := Y / u ^ 2) (by
    rw [lt_div_iff₀ u2]; linarith)
  refine ⟨m₀, m0, fun m hm => ?_⟩
  have mp : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  obtain ⟨t, st, lt⟩ := key m hm
  obtain ⟨ν, hν, val, mean⟩ := grid_value h hu h1 hγ e hc st (ε := (X - Y) / m) (by
    have := sub_pos.2 y2; positivity)
  refine ⟨ν, hν, le_trans ?_ val, mean⟩
  have a := mul_le_mul_of_nonneg_left lt u2.le
  have b : u ^ 2 * (Y / u ^ 2 / m) = Y / m := by field_simp
  rw [b] at a
  rw [sub_div]
  linarith

end GaussianRounds
