import RoundShape
import RoundOrder

/-! The final value of the optimal reciprocal price is positive. The curvature of the recursion,
averaged along the optimal motion, pays for the growth of the mean square slope at the rate of the
price. It starts bounded and stays nonnegative, so contact keeps the price bounded. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal Topology

noncomputable section

namespace GaussianRounds

section arc
variable {l : ℕ → ℝ} {K : ℕ}

/-- Mean curvature at time `k / K` along the optimal motion with `K` steps. -/
def arc (l : ℕ → ℝ) (K k : ℕ) : ℝ :=
  pull l (mesh K) (run l (mesh K) (fun x => |x|) k (K - k))
    (bend l (mesh K) (fun x => |x|) sgn 0 k (K - k)) 0 k 0

lemma Fine.grow {f s c : ℝ → ℝ} (h : Fine f s c) : Grow c := by
  obtain ⟨C, hC⟩ := h.cb
  exact Grow.bdd h.cm.measurable fun y => by rw [abs_of_nonneg (h.c0 y)]; exact hC y

lemma Fine.grow_sq {f s c : ℝ → ℝ} (h : Fine f s c) : Grow fun y => s y ^ 2 :=
  Grow.bdd (C := 1) (h.mono.measurable.pow_const 2) fun y => by
    rw [abs_of_nonneg (sq_nonneg _)]
    exact (sq_le_one_iff_abs_le_one _).2 (h.bdd y)

/-- One step of the motion turns curvature into mean square slope at the current rate. -/
lemma arc_step (hl : ∀ k, 0 ≤ l k) {k : ℕ} (hk : k + 1 < K) :
    arc l K (k + 1) = arc l K k - l k * (chain l K (k + 1) - chain l K k) ∧
      chain l K k ≤ chain l K (k + 1) ∧ 0 ≤ arc l K (k + 1) := by
  have hK : 0 < K := by omega
  have hd := mesh_ne hK
  obtain ⟨n, hn⟩ : ∃ n, K - (k + 1) = n + 1 := ⟨K - (k + 1) - 1, by omega⟩
  have hn' : K - k = n + 1 + 1 := by omega
  have G := run_fine (c := 0) hl hd nice_abs (k + 1) n
  have H := run_fine (c := 0) hl hd nice_abs k (n + 1)
  set F := run l (mesh K) (fun x => |x|) (k + 1) (n + 1) with hF
  set s := pull l (mesh K) (fun x => |x|) sgn (k + 1) (n + 1) with hs
  set c := bend l (mesh K) (fun x => |x|) sgn 0 (k + 1) (n + 1) with hc
  set F' := run l (mesh K) (fun x => |x|) k (n + 1 + 1) with hF'
  set s' := pull l (mesh K) (fun x => |x|) sgn k (n + 1 + 1) with hs'
  set c' := bend l (mesh K) (fun x => |x|) sgn 0 k (n + 1 + 1) with hc'
  have eF : F' = back (l k) (mesh K k) F := rfl
  have es : s' = tilt (l k) (mesh K k) F s := rfl
  set q := tilt (l k) (mesh K k) F fun y => s y ^ 2 with hq
  have ec : ∀ x, tilt (l k) (mesh K k) F c x = 1 * c' x + -l k * (1 * q x + -1 * s' x ^ 2) := fun x => by
    have a : c' x = _ := back_curv (l := l k) (hd k) G x
    rw [a, es]; ring
  have short' : Short F' := H.short
  have gq : Grow q := tilt_Grow (hl k) (hd k) G.short G.grow_sq
  have gd : Grow fun y => 1 * q y + -1 * s' y ^ 2 := by
    obtain ⟨m1, C1, h1, b1⟩ := gq
    obtain ⟨m2, C2, h2, b2⟩ := H.grow_sq
    refine ⟨(m1.const_mul 1).add (m2.const_mul (-1)), C1 + C2, by positivity, fun y => ?_⟩
    refine (abs_add_le _ _).trans ?_
    rw [one_mul, neg_one_mul, abs_neg, add_mul]
    exact add_le_add (b1 y) (b2 y)
  have next : ∀ φ : ℝ → ℝ, pull l (mesh K) F φ 0 (k + 1) =
      pull l (mesh K) F' (tilt (l k) (mesh K k) F φ) 0 k := fun φ => by
    rw [pull_add k 1 0, zero_add]; rfl
  have e1 : arc l K (k + 1) = pull l (mesh K) F' (fun x => 1 * c' x + -l k * (1 * q x + -1 * s' x ^ 2))
      0 k 0 := by
    unfold arc; rw [hn]; change pull l (mesh K) F c 0 (k + 1) 0 = _
    rw [next, funext ec]
  have e2 : arc l K k = pull l (mesh K) F' c' 0 k 0 := by unfold arc; rw [hn']
  have e3 : chain l K (k + 1) = pull l (mesh K) F' q 0 k 0 := by
    unfold chain; rw [hn]; exact congrFun (next _) 0
  have e4 : chain l K k = pull l (mesh K) F' (fun y => s' y ^ 2) 0 k 0 := by
    unfold chain; rw [hn']
  refine ⟨?_, ?_, ?_⟩
  · rw [e1, pull_comb hl hd short' H.grow gd, pull_comb hl hd short' gq H.grow_sq, e2, e3, e4]; ring
  · rw [e3, e4]
    have b1 : ∀ x, |s x ^ 2| ≤ 1 := fun x => by
      rw [abs_of_nonneg (sq_nonneg _)]
      exact (sq_le_one_iff_abs_le_one _).2 (G.bdd x)
    have b2 : ∀ x, |s' x ^ 2| ≤ 1 := fun x => by
      rw [abs_of_nonneg (sq_nonneg _)]
      exact (sq_le_one_iff_abs_le_one _).2 (H.bdd x)
    exact pull_mono hl hd short' (H.mono.measurable.pow_const 2) b2 gq.1
      (tilt_abs G.short G.grow_sq.mild b1) (fun x => tilt_sq G.short G.mild x) k 0 0
  · obtain ⟨C, hC⟩ := G.cb
    have C0 : 0 ≤ C := (G.c0 0).trans (hC 0)
    have a := pull_mono hl hd G.short (φ := fun _ => 0) (ψ := c) (C := C) measurable_const
      (fun x => by simpa using C0) G.cm.measurable
      (fun x => by rw [abs_of_nonneg (G.c0 x)]; exact hC x) G.c0 (k + 1) 0 0
    rw [pull_const hl G.short] at a
    unfold arc; rw [hn]; exact a

/-- Over several steps at rates at least `L`. -/
lemma arc_span (hl : ∀ k, 0 ≤ l k) {L : ℝ} {a b : ℕ} (hab : a ≤ b) (hb : b < K)
    (hL : ∀ i, a ≤ i → i < b → L ≤ l i) :
    L * (chain l K b - chain l K a) ≤ arc l K a - arc l K b := by
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ b hab ih =>
    have h1 := ih (by omega) fun i h1 h2 => hL i h1 (by omega)
    obtain ⟨h2, h3, -⟩ := arc_step hl hb
    have h4 := mul_le_mul_of_nonneg_right (hL b hab b.lt_succ_self) (sub_nonneg.2 h3)
    linarith

end arc

variable {β R : ℝ → ℝ} {u : ℝ}

lemma arc_zero (h : Cone β) {K : ℕ} (hK : 2 ≤ K) : arc (slope β K) K 0 ≤ 2 * β 0 + 2 := by
  obtain ⟨c, hc, hC⟩ := curve h hK
  obtain ⟨n, hn⟩ : ∃ n, K = n + 1 := ⟨K - 1, by omega⟩
  have G := run_fine (c := 0) (slope_nonneg h K) (mesh_ne (by omega : 0 < K)) nice_abs 0 n
  rw [← hn] at G
  have e := (hc.unique G).2
  have : arc (slope β K) K 0 = c 0 := by rw [e]; rfl
  rw [this]; exact hC 0

/-- Growth of the mean square slope against the drops of the price on a dyadic grid. -/
lemma flow_pay (h : Cone β) (p q J : ℕ) (hJ : J < 2 ^ p) (hp : 1 ≤ p) :
    ∑ j ∈ Finset.Ico 1 J, 2 ^ p * (β (((j - 1 : ℕ) : ℝ) / 2 ^ p) - β ((j : ℝ) / 2 ^ p)) *
      (flow β (p + q) (((j + 1 : ℕ) : ℝ) / 2 ^ p) - flow β (p + q) ((j : ℝ) / 2 ^ p)) ≤ 2 * β 0 + 2 := by
  set K := 2 ^ (p + q) with hK
  have pw : K = 2 ^ p * 2 ^ q := pow_add _ _ _
  have q0 : 0 < 2 ^ q := by positivity
  have K2 : 2 ≤ K := by
    calc 2 = 2 ^ 1 := rfl
      _ ≤ _ := Nat.pow_le_pow_right (by norm_num) (by omega)
  have K0 : 0 < K := by omega
  set l := slope β K
  have hl := slope_nonneg h K
  have fl : ∀ j : ℕ, flow β (p + q) ((j : ℝ) / 2 ^ p) = chain l K (j * 2 ^ q) := fun j => by
    have : (j : ℝ) / 2 ^ p * 2 ^ (p + q) = ((j * 2 ^ q : ℕ) : ℝ) := by
      push_cast; rw [pow_add]; field_simp
    rw [flow, this, Nat.floor_natCast]
  have nd : ∀ j ≤ 2 ^ p, node K (j * 2 ^ q) = (j : ℝ) / 2 ^ p := fun j hj => by
    rw [node_of_le (by rw [pw]; gcongr), pw]; push_cast; field_simp
  have rate : ∀ j, 1 ≤ j → j < 2 ^ p → ∀ i, j * 2 ^ q ≤ i → i < (j + 1) * 2 ^ q →
      2 ^ p * (β (((j - 1 : ℕ) : ℝ) / 2 ^ p) - β ((j : ℝ) / 2 ^ p)) ≤ l i := by
    intro j h1 h2 i h3 h4
    have iK : i < K := h4.trans_le (by rw [pw]; gcongr; omega)
    have ha : (j - 1) * 2 ^ q ≤ j * 2 ^ q := by gcongr; omega
    have tel : ∑ x ∈ Finset.Ico ((j - 1) * 2 ^ q) (j * 2 ^ q), l x * (1 / K) =
        β (((j - 1 : ℕ) : ℝ) / 2 ^ p) - β ((j : ℝ) / 2 ^ p) := by
      simp only [l, slope_div K0]
      rw [← nd (j - 1) (by omega), ← nd j h2.le]
      have := Finset.sum_Ico_sub (fun x => β (node K x)) ha
      rw [← neg_inj, ← Finset.sum_neg_distrib, neg_sub, ← this]
      exact Finset.sum_congr rfl fun x _ => by ring
    have card : ∑ x ∈ Finset.Ico ((j - 1) * 2 ^ q) (j * 2 ^ q), l x * (1 / K) ≤
        2 ^ q * (l i * (1 / K)) := by
      refine (Finset.sum_le_card_nsmul _ _ (l i * (1 / K)) fun x hx => ?_).trans (le_of_eq ?_)
      · refine mul_le_mul_of_nonneg_right (slope_mono h ?_ iK) (by positivity)
        exact ((Finset.mem_Ico.1 hx).2.le).trans h3
      · rw [Nat.card_Ico, ← Nat.sub_mul, nsmul_eq_mul]
        have : j - (j - 1) = 1 := by omega
        rw [this, one_mul]; push_cast; rfl
    rw [tel] at card
    have := mul_le_mul_of_nonneg_left card (by positivity : (0 : ℝ) ≤ 2 ^ p)
    refine this.trans (le_of_eq ?_)
    rw [hK]; push_cast; rw [pow_add]; field_simp
  have step : ∀ j ∈ Finset.Ico 1 J, 2 ^ p * (β (((j - 1 : ℕ) : ℝ) / 2 ^ p) - β ((j : ℝ) / 2 ^ p)) *
      (flow β (p + q) (((j + 1 : ℕ) : ℝ) / 2 ^ p) - flow β (p + q) ((j : ℝ) / 2 ^ p)) ≤
        arc l K (j * 2 ^ q) - arc l K ((j + 1) * 2 ^ q) := fun j hj => by
    obtain ⟨h1, h2⟩ := Finset.mem_Ico.1 hj
    rw [fl, fl]
    refine arc_span hl (by gcongr; omega) ?_ (rate j h1 (by omega))
    rw [pw]; exact Nat.mul_lt_mul_of_pos_right (by omega) q0
  refine (Finset.sum_le_sum step).trans ?_
  rcases Nat.lt_or_ge J 1 with hJ1 | hJ1
  · rw [Finset.Ico_eq_empty (by omega), Finset.sum_empty]
    have := h.nonneg (left_mem_Icc.2 zero_le_one); linarith
  have tel := Finset.sum_Ico_sub (fun j => arc l K (j * 2 ^ q)) hJ1
  have e : ∑ j ∈ Finset.Ico 1 J, (arc l K (j * 2 ^ q) - arc l K ((j + 1) * 2 ^ q)) =
      arc l K (1 * 2 ^ q) - arc l K (J * 2 ^ q) := by
    rw [← neg_inj, ← Finset.sum_neg_distrib, neg_sub, ← tel]
    exact Finset.sum_congr rfl fun x _ => by ring
  rw [e]
  have JK : J * 2 ^ q < K := by rw [pw]; exact Nat.mul_lt_mul_of_pos_right hJ q0
  have a1 := arc_span (L := 0) hl (Nat.zero_le (1 * 2 ^ q))
    (lt_of_le_of_lt (by gcongr) JK) fun i _ _ => hl i
  have a2 : 0 ≤ arc l K (J * 2 ^ q) := by
    obtain ⟨m, hm⟩ : ∃ m, J * 2 ^ q = m + 1 := ⟨J * 2 ^ q - 1, by have := Nat.mul_pos hJ1 q0; omega⟩
    rw [hm]; exact (arc_step hl (by omega)).2.2
  have a3 := arc_zero h K2
  linarith

/-- **The optimal price is bounded.** -/
theorem price_bdd (h : Best u R) (hu : 0 < u)
    (hc : ∀ t, 0 ≤ t → t < 1 → Gamma R t = pay u R t) {t : ℝ} (h0 : 0 ≤ t) (h1 : t < 1) :
    1 / R t ≤ 1 / R 0 + (2 * R 0 + 2) / u ^ 2 := by
  have cone := h.1.toCone
  obtain ⟨p, hp⟩ : ∃ p : ℕ, 2 / (1 - t) + 2 < 2 ^ p := by
    obtain ⟨p, hp⟩ := exists_nat_gt (2 / (1 - t) + 2)
    exact ⟨p, hp.trans (by exact_mod_cast Nat.lt_two_pow_self)⟩
  have t1 : 0 < 1 - t := by linarith
  have t2 : 0 < 2 / (1 - t) := by positivity
  have P0 : (0 : ℝ) < 2 ^ p := by positivity
  have P2 : 2 < 2 ^ p := by have : (2 : ℝ) < 2 ^ p := by linarith
                            exact_mod_cast this
  have p1 : 1 ≤ p := by
    by_contra hh
    have : p = 0 := by omega
    rw [this] at P2; norm_num at P2
  obtain ⟨m, hm⟩ : ∃ m, 2 ^ p = m + 2 := ⟨2 ^ p - 2, by omega⟩
  have mP : (2 : ℝ) ^ p = m + 2 := by exact_mod_cast hm
  obtain ⟨τ, hτ⟩ : ∃ τ : ℕ → ℝ, ∀ j : ℕ, τ j = (j : ℝ) / 2 ^ p := ⟨_, fun _ => rfl⟩
  have mem : ∀ j < 2 ^ p, τ j ∈ Ico (0 : ℝ) 1 := fun j hj =>
    ⟨by rw [hτ]; positivity, by rw [hτ]; exact (div_lt_one P0).2 (by exact_mod_cast hj)⟩
  have mem' : ∀ j < 2 ^ p, τ j ∈ Icc (0 : ℝ) 1 := fun j hj => Ico_subset_Icc_self (mem j hj)
  have pos : ∀ j < 2 ^ p, 0 < R (τ j) := fun j hj => h.1.pos _ (mem j hj)
  have fl : ∀ j < 2 ^ p, Tendsto (fun q => flow R (p + q) (τ j)) atTop (𝓝 (pay u R (τ j))) :=
    fun j hj => by
      have sh : Tendsto (fun q => p + q) atTop atTop := tendsto_atTop_mono (fun q => Nat.le_add_left q p)
        tendsto_id
      have a := (flow_lim cone (mem j hj).1 (mem j hj).2).comp sh
      rwa [hc _ (mem j hj).1 (mem j hj).2] at a
  have lim : Tendsto (fun q => ∑ j ∈ Finset.Ico 1 (m + 1), 2 ^ p * (R (τ (j - 1)) - R (τ j)) *
      (flow R (p + q) (τ (j + 1)) - flow R (p + q) (τ j))) atTop
        (𝓝 (∑ j ∈ Finset.Ico 1 (m + 1), 2 ^ p * (R (τ (j - 1)) - R (τ j)) *
          (pay u R (τ (j + 1)) - pay u R (τ j)))) :=
    tendsto_finsetSum _ fun j hj => ((fl (j + 1) (by have := (Finset.mem_Ico.1 hj).2; omega)).sub
      (fl j (by have := (Finset.mem_Ico.1 hj).2; omega))).const_mul _
  have bd := le_of_tendsto lim (Eventually.of_forall fun q => by
    have := flow_pay cone p q (m + 1) (by omega) p1
    simpa only [← hτ] using this)
  have each : ∀ j ∈ Finset.Ico 1 (m + 1), u ^ 2 * (1 / R (τ j) - 1 / R (τ (j - 1))) ≤
      2 ^ p * (R (τ (j - 1)) - R (τ j)) * (pay u R (τ (j + 1)) - pay u R (τ j)) := fun j hj => by
    obtain ⟨hj1, hj2⟩ := Finset.mem_Ico.1 hj
    have r1 := pos j (by omega)
    have r2 := pos (j - 1) (by omega)
    have tt : τ j ≤ τ (j + 1) := by rw [hτ, hτ]; gcongr; omega
    have t' : τ (j - 1) ≤ τ j := by rw [hτ, hτ]; gcongr; omega
    have d0 : 0 ≤ R (τ (j - 1)) - R (τ j) :=
      sub_nonneg.2 (cone.anti (mem' _ (by omega)) (mem' _ (by omega)) t')
    have len : τ (j + 1) - τ j = 1 / 2 ^ p := by rw [hτ, hτ]; push_cast; ring
    have b1 : 1 / 2 ^ p * (u ^ 2 / R (τ j) ^ 2) ≤ pay u R (τ (j + 1)) - pay u R (τ j) := by
      obtain ⟨e, i⟩ := pay_sub h (mem' j (by omega)) (mem' (j + 1) (by omega))
      rw [e, ← len, ← smul_eq_mul, ← intervalIntegral.integral_const]
      refine intervalIntegral.integral_mono_on tt (by simp) i fun r hr => ?_
      have rm : r ∈ Ico (0 : ℝ) 1 := ⟨(mem j (by omega)).1.trans hr.1,
        hr.2.trans_lt (mem (j + 1) (by omega)).2⟩
      have := cone.anti (mem' j (by omega)) (Ico_subset_Icc_self rm) hr.1
      have := h.1.pos r rm
      gcongr
    have b2 := mul_le_mul_of_nonneg_left b1 (mul_nonneg P0.le d0)
    refine le_trans ?_ b2
    have b3 : 2 ^ p * (R (τ (j - 1)) - R (τ j)) * (1 / 2 ^ p * (u ^ 2 / R (τ j) ^ 2)) =
        u ^ 2 * ((R (τ (j - 1)) - R (τ j)) / (R (τ j) * R (τ j))) := by field_simp
    rw [b3]
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg u)
    have b4 : 1 / R (τ j) - 1 / R (τ (j - 1)) = (R (τ (j - 1)) - R (τ j)) / (R (τ j) * R (τ (j - 1))) := by
      field_simp
    rw [b4]
    have : R (τ j) ≤ R (τ (j - 1)) := by linarith
    gcongr
  have tot := (Finset.sum_le_sum each).trans bd
  rw [← Finset.mul_sum, Finset.sum_Ico_eq_sum_range] at tot
  have tel : ∑ k ∈ Finset.range (m + 1 - 1), (1 / R (τ (1 + k)) - 1 / R (τ (1 + k - 1))) =
      1 / R (τ m) - 1 / R (τ 0) := by
    rw [Nat.add_sub_cancel, ← Finset.sum_range_sub (fun k => 1 / R (τ k))]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Nat.add_sub_cancel_left, add_comm 1 k]
  rw [tel] at tot
  have z : τ 0 = 0 := by simp [hτ]
  rw [z] at tot
  have fin : 1 / R (τ m) ≤ 1 / R 0 + (2 * R 0 + 2) / u ^ 2 := by
    rw [← sub_le_iff_le_add', le_div_iff₀ (by positivity)]
    linarith
  refine le_trans ?_ fin
  have tm : t ≤ τ m := by
    have a : 2 / (1 - t) < 2 ^ p := by linarith
    rw [div_lt_iff₀ t1] at a
    have b : (m : ℝ) = 2 ^ p - 2 := by linarith
    rw [hτ, b, le_div_iff₀ P0]; nlinarith
  exact one_div_le_one_div_of_le (pos m (by omega))
    (cone.anti ⟨h0, h1.le⟩ (mem' m (by omega)) tm)

/-- **The final value of the optimal reciprocal price is positive.** -/
theorem final_pos (h : Best u R) (hu : 0 < u)
    (hc : ∀ t, 0 ≤ t → t < 1 → Gamma R t = pay u R t) : 0 < R 1 := by
  have cone := h.1.toCone
  have R0 : 0 < R 0 := h.1.pos 0 ⟨le_rfl, one_pos⟩
  set B := 1 / R 0 + (2 * R 0 + 2) / u ^ 2
  have B0 : 0 < B := by positivity
  have low : ∀ t ∈ Ico (0 : ℝ) 1, 1 / B ≤ R t := fun t ht => by
    have a := price_bdd h hu hc ht.1 ht.2
    exact (one_div_le (h.1.pos t ht) B0).1 a
  have cl : (1 : ℝ) ∈ closure (Ico (0 : ℝ) 1) := by
    rw [closure_Ico zero_ne_one]; exact right_mem_Icc.2 zero_le_one
  have c1 : ContinuousWithinAt R (Ico 0 1) 1 :=
    (cone.cont 1 (right_mem_Icc.2 zero_le_one)).mono Ico_subset_Icc_self
  have := mem_closure_iff_nhdsWithin_neBot.1 cl
  have ge : 1 / B ≤ R 1 := ge_of_tendsto c1 (eventually_nhdsWithin_of_forall low)
  exact lt_of_lt_of_le (by positivity) ge

end GaussianRounds

#print axioms GaussianRounds.final_pos
