import RoundIdentity
import RoundMerge
import RoundPattern

/-! The shape of the excess on intervals of constant slope, from the curvature inequality for
finitely many slopes. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal Topology Interval ENNReal

set_option linter.unusedSectionVars false

noncomputable section

namespace GaussianRounds

variable {R γ : ℝ → ℝ} {u : ℝ}

/-- **Curvature inequality, the hypothesis named in the main results.** Take finitely many constant
slopes that are nonnegative and nondecreasing in time. Consider one step of slope `m > 0` and length
`D`, with `k` steps before it and `n` steps after it. Let `G s` be the mean square slope of the
optimal motion from zero at time `s` inside that step. Then `G` has three derivatives, the first one
`M` is positive, and `M' ≥ 0` implies `3 / 2 * M' ^ 2 ≤ M * M''`. This is inequality (8) of the paper
for finitely many slopes. -/
def Curvature : Prop := ∀ (l l' : ℕ → ℝ) (d d' : ℕ → ℝ≥0) (k n : ℕ) (m : ℝ) (D : ℝ≥0),
  (∀ i, 0 ≤ l i) → (∀ i, 0 ≤ l' i) → (∀ i j, i ≤ j → j < k → l i ≤ l j) →
  (∀ i j, i ≤ j → j < n → l' i ≤ l' j) → (∀ i < k, l i ≤ m) → (∀ i < n, m ≤ l' i) →
  (∀ i, d i ≠ 0) → (∀ i, d' i ≠ 0) → 0 < m → D ≠ 0 → ∃ M M1 M2 : ℝ → ℝ, ∀ s ∈ Ioo (0 : ℝ) D,
    HasDerivAt (fun s => inner l d k m D (run l' d' (fun x => |x|) 0 n)
      (pull l' d' (fun x => |x|) sgn 0 n) s.toNNReal) (M s) s ∧
    HasDerivAt M (M1 s) s ∧ HasDerivAt M1 (M2 s) s ∧ 0 < M s ∧
    (0 ≤ M1 s → 3 / 2 * M1 s ^ 2 ≤ M s * M2 s)

lemma slope_mono {β : ℝ → ℝ} (h : Cone β) {N i j : ℕ} (hij : i ≤ j) (hj : j < N) :
    slope β N i ≤ slope β N j := by
  induction j, hij using Nat.le_induction with
  | base => exact le_rfl
  | succ j hij ih =>
    refine (ih (by omega)).trans ?_
    have hN : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
    have e0 : node N j = j / N := node_of_le (by omega)
    have e1 : node N (j + 1) = j / N + 1 / N := by rw [node_of_le (by omega)]; push_cast; ring
    have e2 : node N (j + 1 + 1) = j / N + 2 / N := by rw [node_of_le (by omega)]; push_cast; ring
    have p : (0 : ℝ) < 1 / N := by positivity
    have q : (2 : ℝ) / N = 1 / N + 1 / N := by ring
    have a := h.conc.slope_anti_adjacent (node_mem N j) (node_mem N (j + 1 + 1))
      (y := node N (j + 1)) (by rw [e0, e1]; linarith) (by rw [e1, e2, q]; linarith)
    have d1 : node N (j + 1) - node N j = 1 / N := by rw [e0, e1]; ring
    have d2 : node N (j + 1 + 1) - node N (j + 1) = 1 / N := by rw [e1, e2, q]; ring
    rw [d1, d2, div_div_eq_mul_div, div_one, div_div_eq_mul_div, div_one] at a
    unfold slope; linarith

lemma chain_zero {β : ℝ → ℝ} (h : Cone β) {K : ℕ} (hK : 2 ≤ K) : chain (slope β K) K 0 = 0 := by
  obtain ⟨c, hc, _⟩ := curve h hK
  have := even_slope hc (run_even (fun x => abs_neg x) _ _)
  simp only [chain, Nat.sub_zero]
  change (pull (slope β K) (mesh K) (fun x => |x|) sgn 0 K 0) ^ 2 = 0
  rw [this]; norm_num

lemma line (hγ : Wedge γ) (e : ∀ t ∈ Icc (0 : ℝ) 1, R t = tail (R 1) γ t) {a b m : ℝ} (ha : 0 ≤ a)
    (hb : b ≤ 1) (hm : ∀ s ∈ Ioo a b, γ s = m) {s t : ℝ} (hs : a ≤ s) (hst : s ≤ t) (ht : t ≤ b) :
    R s - R t = m * (t - s) := by
  have ms : s ∈ Icc (0 : ℝ) 1 := ⟨ha.trans hs, hst.trans (ht.trans hb)⟩
  have mt : t ∈ Icc (0 : ℝ) 1 := ⟨ms.1.trans hst, ht.trans hb⟩
  rw [e s ms, e t mt, tail_sub hγ ms mt]
  have : ∫ r in s..t, γ r = ∫ _ in s..t, m := by
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [Measure.ae_ne volume t] with r hr hr'
    rw [uIoc_of_le hst] at hr'
    exact hm r ⟨hs.trans_lt hr'.1, (hr'.2.lt_of_ne hr).trans_le ht⟩
  rw [this, intervalIntegral.integral_const, smul_eq_mul]; ring

lemma pay_deriv (h : Best u R) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (pay u R) (u ^ 2 / R t ^ 2) t := by
  have c : ContinuousOn (fun s => u ^ 2 / R s ^ 2) (Ioo 0 1) :=
    continuousOn_const.div ((h.1.cont.mono Ioo_subset_Icc_self).pow 2) fun s hs =>
      (pow_pos (h.1.pos s (Ioo_subset_Ico_self hs)) 2).ne'
  exact intervalIntegral.integral_hasDerivAt_right (pay_sub h (left_mem_Icc.2 zero_le_one)
    (Ioo_subset_Icc_self ht)).2 (c.stronglyMeasurableAtFilter isOpen_Ioo t ht)
      (c.continuousAt (isOpen_Ioo.mem_nhds ht))

/-- Shape on one grid. -/
lemma grid_shape (H : Curvature) (h : Best u R) (hu : 0 < u) (hγ : Wedge γ)
    (e : ∀ t ∈ Icc (0 : ℝ) 1, R t = tail (R 1) γ t) {a b m : ℝ} (ha : 0 ≤ a) (hb : b ≤ 1)
    (hm0 : 0 < m) (hm : ∀ s ∈ Ioo a b, γ s = m) {K k q : ℕ} (hK : 0 < K) (hk : a ≤ (k : ℝ) / K)
    (hq : (q : ℝ) / K ≤ b) (hkq : k < q) : ∃ s1 s2, (k : ℝ) / K ≤ s1 ∧ s1 ≤ s2 ∧ s2 ≤ (q : ℝ) / K ∧
      ∀ i j, k < i → i ≤ j → j < q →
        ((j : ℝ) / K < s1 → chain (slope R K) K i - pay u R (i / K) ≤
          chain (slope R K) K j - pay u R (j / K)) ∧
        (s1 < (i : ℝ) / K → (j : ℝ) / K < s2 → chain (slope R K) K j - pay u R (j / K) ≤
          chain (slope R K) K i - pay u R (i / K)) ∧
        (s2 < (i : ℝ) / K → chain (slope R K) K i - pay u R (i / K) ≤
          chain (slope R K) K j - pay u R (j / K)) := by
  have hK' : (0 : ℝ) < K := by exact_mod_cast hK
  obtain ⟨J, rfl⟩ : ∃ J, q = k + J := ⟨q - k, by omega⟩
  have hJ : 0 < J := by omega
  have hJ' : (0 : ℝ) < J := by exact_mod_cast hJ
  have hkJ : k + J ≤ K := by
    have := (div_le_one hK').1 (hq.trans hb); exact_mod_cast this
  have cone := h.1.toCone
  have hl := slope_nonneg cone K
  have sm : ∀ i, k ≤ i → i < k + J → slope R K i = m := fun i h1 h2 => by
    have p1 : (k : ℝ) / K ≤ i / K := by gcongr
    have p2 : ((i + 1 : ℕ) : ℝ) / K ≤ ((k + J : ℕ) : ℝ) / K :=
      div_le_div_of_nonneg_right (by exact_mod_cast h2) hK'.le
    rw [slope, node_of_le (by omega), node_of_le (by omega), line hγ e ha hb hm (hk.trans p1)
      (by gcongr; omega) (p2.trans hq)]
    push_cast; field_simp; ring
  have lk := sm k le_rfl (by omega)
  set D : ℝ≥0 := J * (1 / K)
  have De : (D : ℝ) = J / K := by simp only [D]; push_cast; ring
  have D0 : D ≠ 0 := by rw [← NNReal.coe_ne_zero, De]; positivity
  obtain ⟨M, M1, M2, hM⟩ := H (slope R K) (fun i => slope R K (k + J + i)) (mesh K) (mesh K) k
    (K - (k + J)) m D hl (fun i => hl _) (fun i j h1 h2 => slope_mono cone h1 (by omega))
    (fun i j h1 h2 => slope_mono cone (by omega) (by omega))
    (fun i hi => (slope_mono cone hi.le (by omega)).trans lk.le)
    (fun i hi => lk.ge.trans (slope_mono cone (by omega) (by omega))) (mesh_ne hK) (mesh_ne hK) hm0 D0
  set G : ℝ → ℝ := fun s => inner (slope R K) (mesh K) k m D
    (run (fun i => slope R K (k + J + i)) (mesh K) (fun x => |x|) 0 (K - (k + J)))
    (pull (fun i => slope R K (k + J + i)) (mesh K) (fun x => |x|) sgn 0 (K - (k + J))) s.toNNReal
  have k0 : 0 ≤ (k : ℝ) / K := by positivity
  have eD : (k : ℝ) / K + D = ((k + J : ℕ) : ℝ) / K := by rw [De]; push_cast; ring
  have inside : ∀ s ∈ Ioo (0 : ℝ) D, (k : ℝ) / K + s ∈ Ioo (0 : ℝ) 1 := fun s hs =>
    ⟨by linarith [hs.1], by linarith [hs.2, eD ▸ hq]⟩
  have lin : ∀ s ∈ Ioo (0 : ℝ) D, R (k / K + s) = R (k / K) - m * s := fun s hs => by
    have := line hγ e ha hb hm hk (by linarith [hs.1] : (k : ℝ) / K ≤ k / K + s)
      (by linarith [hs.2, eD ▸ hq])
    rw [add_sub_cancel_left] at this; linarith
  obtain ⟨s1, s2, h1, h12, h2, p1, p2, p3⟩ := pattern (G := G) (q := fun s => pay u R (k / K + s))
    (ρ := fun s => R (k / K) - m * s) (D := D) (NNReal.coe_pos.2 (pos_iff_ne_zero.2 D0)) hm0 hu
    (fun s hs => (hM s hs).1) (fun s hs => (hM s hs).2.1) (fun s hs => (hM s hs).2.2.1)
    (fun s hs => (hM s hs).2.2.2.1) (fun s hs => (hM s hs).2.2.2.2)
    (fun s _ => by simpa using ((hasDerivAt_id s).const_mul m).const_sub (R (k / K)))
    (fun s hs => by rw [← lin s hs]; exact h.1.pos _ (Ioo_subset_Ico_self (inside s hs)))
    (fun s hs => by
      rw [← lin s hs]
      have := (pay_deriv h (inside s hs)).comp_const_add ((k : ℝ) / K) s
      exact this)
  have val : ∀ j, j ≤ J → chain (slope R K) K (k + j) - pay u R (((k + j : ℕ) : ℝ) / K) =
      G (j / K) - pay u R (k / K + j / K) := fun j hj => by
    rw [chain_inner hl hK hkJ hj sm]
    have e1 : ((j : ℝ≥0) * (1 / K)) = Real.toNNReal ((j : ℝ) / K) := by
      rw [← NNReal.coe_inj, Real.coe_toNNReal _ (by positivity)]; push_cast; ring
    have e2 : ((k + j : ℕ) : ℝ) / K = k / K + j / K := by push_cast; ring
    rw [e1, e2]
  refine ⟨k / K + s1, k / K + s2, by linarith, by linarith, by rw [← eD]; linarith, ?_⟩
  intro i j hi hij hj
  obtain ⟨i, rfl⟩ : ∃ i', i = k + i' := ⟨i - k, by omega⟩
  obtain ⟨j, rfl⟩ : ∃ j', j = k + j' := ⟨j - k, by omega⟩
  have i0 : (0 : ℝ) < (i : ℝ) / K := div_pos (by exact_mod_cast (by omega : 0 < i)) hK'
  have ij : (i : ℝ) / K ≤ j / K := by gcongr; omega
  have jD : (j : ℝ) / K < D := by rw [De]; gcongr; omega
  rw [val i (by omega), val j (by omega)]
  have e2 : ∀ j : ℕ, ((k + j : ℕ) : ℝ) / K = k / K + j / K := fun j => by push_cast; ring
  rw [e2, e2]
  refine ⟨fun h3 => ?_, fun h3 h4 => ?_, fun h3 => ?_⟩
  · exact p1 ⟨i0, by linarith⟩ ⟨by linarith, by linarith⟩ ij
  · exact p2 ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ij
  · exact p3 ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ij

lemma floor_lim {t : ℝ} (ht : 0 ≤ t) :
    Tendsto (fun i : ℕ => (⌊t * 2 ^ i⌋₊ : ℝ) / 2 ^ i) atTop (𝓝 t) :=
  (tendsto_nat_floor_mul_div_atTop ht).comp (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)

lemma excess_lim (h : Best u R) {t : ℝ} (h0 : 0 ≤ t) (h1 : t < 1) :
    Tendsto (fun i : ℕ => chain (slope R (2 ^ i)) (2 ^ i) ⌊t * 2 ^ i⌋₊ -
      pay u R ((⌊t * 2 ^ i⌋₊ : ℝ) / (2 ^ i : ℕ))) atTop (𝓝 (excess u R t)) := by
  refine (flow_lim h.1.toCone h0 h1).sub ?_
  have c := (pay_cont h) t ⟨h0, h1.le⟩
  refine c.tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun i => ?_⟩)
  · simpa using floor_lim h0
  · push_cast
    refine ⟨by positivity, (div_le_one (by positivity)).2 ?_⟩
    exact (Nat.floor_le (by positivity)).trans (mul_le_of_le_one_left (by positivity) h1.le)

/-- **Shape of the excess** from the curvature inequality. -/
theorem shape (H : Curvature) (h : Best u R) (hu : 0 < u) (hγ : Wedge γ)
    (e : ∀ t ∈ Icc (0 : ℝ) 1, R t = tail (R 1) γ t) : Shape u R γ := by
  have big : ∀ c : ℝ, ∀ᶠ i : ℕ in atTop, c < 2 ^ i := fun c =>
    (tendsto_pow_atTop_atTop_of_one_lt one_lt_two).eventually_gt_atTop c
  refine ⟨fun a b m ha hab hb hm0 hm => ?_, fun b hb0 hb hm s r hs hsr hr => ?_⟩
  · set 𝓤 : Filter ℕ := (hyperfilter ℕ : Filter ℕ)
    have le : 𝓤 ≤ atTop := Nat.hyperfilter_le_atTop
    have pick : ∀ i : ℕ, ∃ s1 s2, a ≤ s1 ∧ s1 ≤ s2 ∧ s2 ≤ b ∧
        (⌈a * 2 ^ i⌉₊ < ⌊b * 2 ^ i⌋₊ → ∀ p q, ⌈a * 2 ^ i⌉₊ < p → p ≤ q → q < ⌊b * 2 ^ i⌋₊ →
          ((q : ℝ) / (2 ^ i : ℕ) < s1 → chain (slope R (2 ^ i)) (2 ^ i) p - pay u R (p / (2 ^ i : ℕ)) ≤
            chain (slope R (2 ^ i)) (2 ^ i) q - pay u R (q / (2 ^ i : ℕ))) ∧
          (s1 < (p : ℝ) / (2 ^ i : ℕ) → (q : ℝ) / (2 ^ i : ℕ) < s2 →
            chain (slope R (2 ^ i)) (2 ^ i) q - pay u R (q / (2 ^ i : ℕ)) ≤
              chain (slope R (2 ^ i)) (2 ^ i) p - pay u R (p / (2 ^ i : ℕ))) ∧
          (s2 < (p : ℝ) / (2 ^ i : ℕ) → chain (slope R (2 ^ i)) (2 ^ i) p - pay u R (p / (2 ^ i : ℕ)) ≤
            chain (slope R (2 ^ i)) (2 ^ i) q - pay u R (q / (2 ^ i : ℕ)))) := fun i => by
      have p : (0 : ℝ) < 2 ^ i := by positivity
      by_cases hc : ⌈a * 2 ^ i⌉₊ < ⌊b * 2 ^ i⌋₊
      · have h1 : a ≤ (⌈a * 2 ^ i⌉₊ : ℝ) / (2 ^ i : ℕ) := by
          push_cast; rw [le_div_iff₀ p]; exact Nat.le_ceil _
        have h2 : (⌊b * 2 ^ i⌋₊ : ℝ) / (2 ^ i : ℕ) ≤ b := by
          push_cast; rw [div_le_iff₀ p]; exact Nat.floor_le (by nlinarith)
        obtain ⟨s1, s2, k1, k2, k3, k4⟩ := grid_shape H h hu hγ e ha hb hm0 hm
          (K := 2 ^ i) (by positivity) h1 h2 hc
        exact ⟨s1, s2, h1.trans k1, k2, k3.trans h2, fun _ => k4⟩
      · exact ⟨a, a, le_rfl, le_rfl, hab.le, fun h => absurd h hc⟩
    choose σ1 σ2 g1 g12 g2 gs using pick
    have ul : ∀ σ : ℕ → ℝ, (∀ i, σ i ∈ Icc a b) → ∃ x ∈ Icc a b, Tendsto σ 𝓤 (𝓝 x) := fun σ hσ => by
      obtain ⟨x, hx, hl⟩ := (isCompact_Icc (a := a) (b := b)).ultrafilter_le_nhds
        ((hyperfilter ℕ).map σ) (by
          rw [le_principal_iff]
          change Icc a b ∈ Filter.map σ (hyperfilter ℕ : Filter ℕ)
          exact mem_map.2 (Eventually.of_forall hσ))
      exact ⟨x, hx, hl⟩
    obtain ⟨s1, m1, l1⟩ := ul σ1 fun i => ⟨g1 i, (g12 i).trans (g2 i)⟩
    obtain ⟨s2, m2, l2⟩ := ul σ2 fun i => ⟨(g1 i).trans (g12 i), g2 i⟩
    -- points inside are inside on fine grids
    have ins : ∀ x y, a < x → x ≤ y → y < b → ∀ᶠ i in 𝓤, ⌈a * 2 ^ i⌉₊ < ⌊x * 2 ^ i⌋₊ ∧
        ⌊x * 2 ^ i⌋₊ ≤ ⌊y * 2 ^ i⌋₊ ∧ ⌊y * 2 ^ i⌋₊ < ⌊b * 2 ^ i⌋₊ := fun x y hx hxy hy => by
      refine le ?_
      filter_upwards [big (2 / (x - a)), big (1 / (b - y))] with i h1 h2
      rw [div_lt_iff₀ (by linarith)] at h1 h2
      have p : (0 : ℝ) < 2 ^ i := by positivity
      refine ⟨?_, Nat.floor_mono (by gcongr), ?_⟩
      · have a1 := Nat.ceil_lt_add_one (by positivity : 0 ≤ a * 2 ^ i)
        have a2 := Nat.lt_floor_add_one (x * 2 ^ i)
        have : (⌈a * 2 ^ i⌉₊ : ℝ) < ⌊x * 2 ^ i⌋₊ := by nlinarith
        exact_mod_cast this
      · have a1 := Nat.floor_le (by nlinarith : 0 ≤ y * 2 ^ i)
        rw [Nat.lt_iff_add_one_le, Nat.le_floor_iff (by nlinarith)]
        push_cast; nlinarith
    have fl : ∀ x, 0 ≤ x → Tendsto (fun i : ℕ => (⌊x * 2 ^ i⌋₊ : ℝ) / (2 ^ i : ℕ)) 𝓤 (𝓝 x) :=
      fun x hx => by simpa using (floor_lim hx).mono_left le
    have ex : ∀ x ∈ Ioo a b, Tendsto (fun i : ℕ => chain (slope R (2 ^ i)) (2 ^ i) ⌊x * 2 ^ i⌋₊ -
        pay u R ((⌊x * 2 ^ i⌋₊ : ℝ) / (2 ^ i : ℕ))) 𝓤 (𝓝 (excess u R x)) := fun x hx =>
      (excess_lim h (ha.trans hx.1.le) (hx.2.trans_le hb)).mono_left le
    refine ⟨s1, s2, m1.1, le_of_tendsto_of_tendsto l1 l2 (Eventually.of_forall g12), m2.2,
      fun x hx y hy hxy => ?_, fun x hx y hy hxy => ?_, fun x hx y hy hxy => ?_⟩
    · have yb : y < b := hy.2.trans_le m1.2
      refine le_of_tendsto_of_tendsto (ex x ⟨hx.1, hxy.trans_lt yb⟩) (ex y ⟨hy.1, yb⟩) ?_
      filter_upwards [ins x y hx.1 hxy yb, (fl y (ha.trans hy.1.le)).eventually_lt l1 hy.2]
        with i ⟨i1, i2, i3⟩ i4
      exact (gs i (i1.trans (i2.trans_lt i3)) _ _ i1 i2 i3).1 i4
    · have ax : a < x := m1.1.trans_lt hx.1
      have yb : y < b := hy.2.trans_le m2.2
      refine le_of_tendsto_of_tendsto (ex y ⟨ax.trans_le hxy, yb⟩) (ex x ⟨ax, hxy.trans_lt yb⟩) ?_
      filter_upwards [ins x y ax hxy yb, (fl y (ha.trans (ax.le.trans hxy))).eventually_lt l2 hy.2,
        l1.eventually_lt (fl x (ha.trans ax.le)) hx.1] with i ⟨i1, i2, i3⟩ i4 i5
      exact (gs i (i1.trans (i2.trans_lt i3)) _ _ i1 i2 i3).2.1 i5 i4
    · have ax : a < x := m2.1.trans_lt hx.1
      refine le_of_tendsto_of_tendsto (ex x ⟨ax, hx.2⟩) (ex y ⟨ax.trans_le hxy, hy.2⟩) ?_
      filter_upwards [ins x y ax hxy hy.2, l2.eventually_lt (fl x (ha.trans ax.le)) hx.1]
        with i ⟨i1, i2, i3⟩ i5
      exact (gs i (i1.trans (i2.trans_lt i3)) _ _ i1 i2 i3).2.2 i5
  · have cone := h.1.toCone
    have r0 : 0 < r := hs.trans hsr
    have r1 : r < 1 := hr.trans_le hb
    -- the payment is linear
    have pl : ∀ t ∈ Ioo 0 b, pay u R t = t * (u ^ 2 / R 0 ^ 2) := fun t ht => by
      have : ∫ x in (0 : ℝ)..t, u ^ 2 / R x ^ 2 = ∫ _ in (0 : ℝ)..t, u ^ 2 / R 0 ^ 2 := by
        refine intervalIntegral.integral_congr fun x hx => ?_
        rw [uIcc_of_le ht.1.le] at hx
        have := line hγ e le_rfl hb hm le_rfl hx.1 (hx.2.trans ht.2.le)
        rw [show R x = R 0 by linarith]
      unfold pay
      rw [this, intervalIntegral.integral_const, smul_eq_mul, sub_zero]
    have key : r * Gamma R s ≤ s * Gamma R r := by
      refine le_of_tendsto_of_tendsto ((floor_lim r0.le).mul (flow_lim cone hs.le (hsr.trans r1)))
        ((floor_lim hs.le).mul (flow_lim cone r0.le r1)) ?_
      filter_upwards [eventually_ge_atTop 1] with i hi
      have p : (0 : ℝ) < 2 ^ i := by positivity
      have fr := floor_lt r0.le r1 i
      have := chain_star (slope_nonneg cone (2 ^ i)) (K := 2 ^ i) (k := ⌊r * 2 ^ i⌋₊) (by positivity)
        fr.le (fun j hj => by
          have : (j + 1 : ℕ) ≤ r * 2 ^ i := (Nat.le_floor_iff (by positivity)).1 hj
          have h2 : ((j + 1 : ℕ) : ℝ) / (2 ^ i : ℕ) ≤ b := by
            push_cast at this ⊢; rw [div_le_iff₀ p]; nlinarith
          rw [slope, node_of_le (by omega), node_of_le (by omega), line hγ e le_rfl hb hm
            (by positivity) (by gcongr; omega) h2]
          ring) (chain_zero cone (by
            calc 2 = 2 ^ 1 := rfl
              _ ≤ _ := Nat.pow_le_pow_right (by norm_num) hi))
        (Nat.floor_mono (by gcongr) : ⌊s * 2 ^ i⌋₊ ≤ ⌊r * 2 ^ i⌋₊) le_rfl
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div]
      exact div_le_div_of_nonneg_right this p.le
    unfold excess
    rw [pl s ⟨hs, hsr.trans hr⟩, pl r ⟨r0, hr⟩]
    linarith

/-- **Contact at every time**, from the curvature inequality. -/
theorem contact_all (H : Curvature) (h : Best u R) (hu : 0 < u) {t : ℝ} (h0 : 0 ≤ t) (h1 : t < 1) :
    Gamma R t = pay u R t := by
  obtain ⟨γ, hγ, e⟩ := cone_tail h.1.toCone
  exact contact h hu hγ e (shape H h hu hγ e) h0 h1

end GaussianRounds

#print axioms GaussianRounds.shape
#print axioms GaussianRounds.contact_all
