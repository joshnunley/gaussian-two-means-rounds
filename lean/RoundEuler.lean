import RoundDrift

/-! Time stepping converges to the solution of `x t = b t + ∫ γ v_x (s, x s) ds`, for every continuous
path `b`. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal Topology

noncomputable section

namespace GaussianRounds

variable {β γ b x : ℝ → ℝ}

/-- `γ` is the rate at which the price `β` falls. -/
structure Falls (β γ : ℝ → ℝ) : Prop where
  int : IntervalIntegrable γ volume 0 1
  pos : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ γ t
  eq : ∀ t ∈ Icc (0 : ℝ) 1, β t = β 1 + ∫ s in t..1, γ s

/-- The continuous path `x` solves `x t = b t + ∫ s in 0..t, γ s * v_x (s, x s)` on the unit interval,
where `v` is the value function of the price `β`. -/
structure Solves (β γ b x : ℝ → ℝ) : Prop where
  cont : ContinuousOn x (Icc 0 1)
  eq : ∀ t ∈ Icc (0 : ℝ) 1, x t = b t + ∫ s in (0 : ℝ)..t, γ s * drift β s (x s)

/-- Feedback path driven by the increments `z`. -/
def trace (l : ℕ → ℝ) (d : ℕ → ℝ≥0) (p : ℕ → ℝ → ℝ) (z : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | k + 1 => trace l d p z k + l k * d k * p k (trace l d p z k) + z k

/-- The feedback `p` follows the slopes of the recursion, except in a last part of length about `η`. -/
def Guided (β : ℝ → ℝ) (K M : ℕ) (η : ℝ) (p : ℕ → ℝ → ℝ) : Prop :=
  ∃ m : ℕ, (m : ℝ) ≤ η * (K * M : ℕ) + 3 ∧
    ∀ k, k + m < K * M → p k = heat (mesh (K * M) k) (swell β K M (k + 1))

lemma gron {e g r : ℕ → ℝ} {C : ℝ} (hC : 0 ≤ C) (hg : ∀ k, 0 ≤ g k) (hr : ∀ k, 0 ≤ r k)
    (h0 : e 0 ≤ 0) {J : ℕ} (h : ∀ k < J, e (k + 1) ≤ (1 + C * g k) * e k + r k) : ∀ k ≤ J,
      e k ≤ Real.exp (C * ∑ i ∈ Finset.range k, g i) * ∑ i ∈ Finset.range k, r i := by
  intro k
  induction k with
  | zero => intro _; simpa using h0
  | succ k ih =>
    intro hk
    have a := ih (by omega)
    set G := ∑ i ∈ Finset.range k, g i
    set Q := ∑ i ∈ Finset.range k, r i with hQ
    have Q0 : 0 ≤ Q := Finset.sum_nonneg fun i _ => hr i
    have G0 : 0 ≤ G := Finset.sum_nonneg fun i _ => hg i
    have g0 := mul_nonneg hC (hg k)
    rw [Finset.sum_range_succ, Finset.sum_range_succ, ← hQ, mul_add C, Real.exp_add, mul_add]
    have b := (h k (by omega)).trans (add_le_add (mul_le_mul_of_nonneg_left a (by linarith)) le_rfl)
    have c : 1 + C * g k ≤ Real.exp (C * g k) := by linarith [Real.add_one_le_exp (C * g k)]
    have c1 : 1 ≤ Real.exp (C * G) * Real.exp (C * g k) := by
      rw [← Real.exp_add]; exact Real.one_le_exp (add_nonneg (mul_nonneg hC G0) g0)
    have d := le_mul_of_one_le_left (hr k) c1
    have f : (1 + C * g k) * (Real.exp (C * G) * Q) ≤ Real.exp (C * g k) * (Real.exp (C * G) * Q) :=
      mul_le_mul_of_nonneg_right c (by positivity)
    have f' : Real.exp (C * g k) * (Real.exp (C * G) * Q) =
        Real.exp (C * G) * Real.exp (C * g k) * Q := by ring
    linarith

lemma heat_near' {f : ℝ → ℝ} {C : ℝ} (hC : 0 < C) (hf : ∀ x y, |f x - f y| ≤ C * |x - y|)
    (e : ℝ≥0) (x : ℝ) : |heat e f x - f x| ≤ C * √e := by
  have l : Lip 1 fun y => C⁻¹ * f y := fun x y => by
    rw [← mul_sub, abs_mul, abs_of_pos (inv_pos.2 hC), one_mul, inv_mul_le_iff₀ hC]
    exact hf x y
  have a := heat_near l e x
  rwa [heat_smul, ← mul_sub, abs_mul, abs_of_pos (inv_pos.2 hC), inv_mul_le_iff₀ hC] at a

namespace Falls

lemma part (hγ : Falls β γ) {s t : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1) :
    IntervalIntegrable γ volume s t :=
  hγ.int.mono_set (uIcc_subset_uIcc (by rwa [uIcc_of_le zero_le_one]) (by rwa [uIcc_of_le zero_le_one]))

lemma cell (hγ : Falls β γ) {s t : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1) :
    ∫ r in s..t, γ r = β s - β t := by
  have h1 := right_mem_Icc.2 (zero_le_one (α := ℝ))
  rw [hγ.eq s hs, hγ.eq t ht, ← intervalIntegral.integral_add_adjacent_intervals (hγ.part hs ht)
    (hγ.part ht h1)]
  ring

/-- The drift term is integrable. -/
lemma push (hγ : Falls β γ) (h : Cone β) (hx : ContinuousOn x (Icc 0 1)) {s t : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1) :
    IntervalIntegrable (fun r => γ r * drift β r (x r)) volume s t := by
  have a : IntervalIntegrable (fun r => γ r * drift β r (x r)) volume 0 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one]
    have i := (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).1 hγ.int
    have c := (drift_cont h (hx.mono Ico_subset_Icc_self)).mono Ioo_subset_Ico_self
    refine Integrable.mul_bdd (c := 1) i (c.aestronglyMeasurable measurableSet_Ioo) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
    exact drift_abs h (Ioo_subset_Ico_self hr) _
  exact a.mono_set (uIcc_subset_uIcc (by rwa [uIcc_of_le zero_le_one])
    (by rwa [uIcc_of_le zero_le_one]))

end Falls

/-- Change of a solution over an interval, compared with a constant slope. -/
lemma Solves.step (h : Cone β) (hγ : Falls β γ) (hx : Solves β γ b x) {s t : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1) (hst : s ≤ t) {q D : ℝ}
    (hD : ∀ r ∈ Ioo s t, |q - drift β r (x r)| ≤ D) :
    |(β s - β t) * q - (x t - x s - (b t - b s))| ≤ D * (β s - β t) := by
  have h0 := left_mem_Icc.2 (zero_le_one (α := ℝ))
  have i1 := hγ.push h hx.cont h0 hs
  have i2 := hγ.push h hx.cont h0 ht
  have i3 := hγ.push h hx.cont hs ht
  have i4 := hγ.part hs ht
  have e : x t - x s - (b t - b s) = ∫ r in s..t, γ r * drift β r (x r) := by
    rw [hx.eq t ht, hx.eq s hs, ← intervalIntegral.integral_interval_sub_left i2 i1]; ring
  have e2 : (β s - β t) * q - (x t - x s - (b t - b s)) =
      ∫ r in s..t, γ r * (q - drift β r (x r)) := by
    rw [e, ← hγ.cell hs ht, ← intervalIntegral.integral_mul_const,
      ← intervalIntegral.integral_sub (i4.mul_const q) i3]
    refine intervalIntegral.integral_congr fun r _ => ?_
    ring
  rw [e2, ← hγ.cell hs ht, ← intervalIntegral.integral_const_mul, ← Real.norm_eq_abs]
  refine intervalIntegral.norm_integral_le_of_norm_le hst ?_ (i4.const_mul D)
  have ne : ∀ᵐ r ∂(volume : Measure ℝ), r ≠ t := by simp [ae_iff]
  filter_upwards [ne] with r hr hrs
  have hr' : r ∈ Ioo s t := ⟨hrs.1, lt_of_le_of_ne hrs.2 hr⟩
  have g0 := hγ.pos r ⟨hs.1.trans hrs.1.le, hrs.2.trans ht.2⟩
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg g0, mul_comm D]
  exact mul_le_mul_of_nonneg_left (hD r hr') g0

/-- Increments of a path on the grid with `N` steps. -/
def jumps (b : ℝ → ℝ) (N k : ℕ) : ℝ := b (node N (k + 1)) - b (node N k)

lemma node_step (N k : ℕ) : node N (k + 1) - node N k ≤ 1 / N := by
  unfold node
  have e : ((k + 1 : ℕ) : ℝ) / N = k / N + 1 / N := by push_cast; ring
  rw [e]
  rcases le_total ((k : ℝ) / N) 1 with q | q
  · rw [min_eq_left q]; linarith [min_le_left ((k : ℝ) / N + 1 / N) 1]
  · have : (0 : ℝ) ≤ 1 / N := by positivity
    rw [min_eq_right q, min_eq_right (by linarith)]; linarith

/-- A guided feedback is close to the slope of the value function. -/
lemma guide_near (h : Cone β) {δ κ : ℝ} (hδ : 0 < δ) (hκ : 0 < κ) : ∃ K0 : ℕ, 0 < K0 ∧ ∀ K ≥ K0,
    ∀ M > 0, ∀ k : ℕ, ((k + 1 : ℕ) : ℝ) / (K * M : ℕ) ≤ 1 - δ → ∀ w,
      |heat (mesh (K * M) k) (swell β K M (k + 1)) w - drift β (node (K * M) k) w| ≤ 2 * κ := by
  have C0 := bound_pos h hδ
  obtain ⟨K1, hK1, ρ, ρ0, sw⟩ := swell_drift h hδ hκ
  obtain ⟨K3, hK3, sm⟩ := small_step (show 0 < min ρ (min (δ / 4) ((κ / bound β δ) ^ 2)) by positivity)
  refine ⟨max K1 K3, lt_of_lt_of_le hK3 (le_max_right _ _), fun K hK M hM k low1 w => ?_⟩
  have kK1 : K1 ≤ K := (le_max_left _ _).trans hK
  have kK3 : K3 ≤ K := (le_max_right _ _).trans hK
  have hK0 : 0 < K := lt_of_lt_of_le hK3 kK3
  have K' : (0 : ℝ) < K := by exact_mod_cast hK0
  have N0 : 0 < K * M := Nat.mul_pos hK0 hM
  have N' : (0 : ℝ) < (K * M : ℕ) := by exact_mod_cast N0
  have step := sm (K * M) (kK3.trans (Nat.le_mul_of_pos_right K hM))
  have low0 : (k : ℝ) / (K * M : ℕ) ≤ 1 - δ := by
    refine le_trans ?_ low1; gcongr; exact_mod_cast k.le_succ
  have kN : k ≤ K * M := by
    rw [div_le_iff₀ N'] at low0
    have : (k : ℝ) ≤ (K * M : ℕ) := by nlinarith
    exact_mod_cast this
  have n0 : node (K * M) k = k / (K * M : ℕ) := node_of_le kN
  obtain ⟨c, hc, hcC⟩ := ripple_fine h hδ hM (K := K) (j := k + 1) (by
    have := (sm K kK3).trans ((min_le_right _ _).trans (min_le_left _ _))
    rw [div_le_iff₀ K'] at this
    rw [div_le_iff₀ hδ]; linarith) low1
  have a := heat_near' C0 (fun u v => hc.lipc hcC u v) (mesh (K * M) k) w
  have a2 : bound β δ * √(mesh (K * M) k : ℝ≥0) ≤ κ := by
    rw [mesh_coe, ← le_div_iff₀' C0]
    exact Real.sqrt_le_iff.2 ⟨by positivity, step.trans ((min_le_right _ _).trans (min_le_right _ _))⟩
  have b := sw K kK1 M hM (k + 1) low1 (node (K * M) k)
    ⟨(node_mem _ k).1, by rw [n0]; exact low0⟩ (by
      rw [n0, ← sub_div, Nat.cast_succ, add_sub_cancel_left, abs_of_nonneg (by positivity)]
      exact step.trans (min_le_left _ _)) w
  have a' := abs_le.1 (a.trans a2)
  have b' := abs_le.1 b
  rw [abs_le]; constructor <;> linarith [a'.1, a'.2, b'.1, b'.2]

section one
variable {l : ℕ → ℝ} {p : ℕ → ℝ → ℝ} {N : ℕ}

lemma trace_step (k : ℕ) (z : ℕ → ℝ) : trace l (mesh N) p z (k + 1) = trace l (mesh N) p z k +
    l k * (1 / N) * p k (trace l (mesh N) p z k) + z k := by
  simp only [trace, mesh_coe]

/-- Error of one time step. -/
lemma trace_one (h : Cone β) (hγ : Falls β γ) (hx : Solves β γ b x) (hN : 0 < N)
    (hp : ∀ k y, |p k y| ≤ 1) {δ κ : ℝ} (hδ : 0 < δ) {k : ℕ} (low : node N (k + 1) ≤ 1 - δ)
    (pk : ∀ w, |p k w - drift β (node N k) w| ≤ 2 * κ)
    (tm : ∀ s ∈ Ioo (node N k) (node N (k + 1)), ∀ w, |drift β (node N k) w - drift β s w| ≤ κ)
    (md : ∀ s ∈ Ioo (node N k) (node N (k + 1)), bound β δ * |x (node N k) - x s| ≤ κ) :
    |trace l (mesh N) p (jumps b N) (k + 1) - x (node N (k + 1))| ≤
      (1 + bound β δ * (β (node N k) - β (node N (k + 1)))) *
        |trace l (mesh N) p (jumps b N) k - x (node N k)| +
        (|l k - slope β N k| * (1 / N) + (β (node N k) - β (node N (k + 1))) * (4 * κ)) := by
  set y := trace l (mesh N) p (jumps b N)
  have ys : y (k + 1) = y k + l k * (1 / N) * p k (y k) + jumps b N k := trace_step k _
  have le1 := node_mono N k.le_succ
  have in0 : node N k ∈ Icc (0 : ℝ) (1 - δ) := ⟨(node_mem N k).1, le1.trans low⟩
  have s1 := hx.step h hγ (node_mem N k) (node_mem N (k + 1)) le1
    (q := p k (y k)) (D := bound β δ * |y k - x (node N k)| + 4 * κ) fun s hs => by
      have a1 := abs_le.1 (pk (y k))
      have a2 := abs_le.1 (drift_lip h hδ in0 (y k) (x (node N k)))
      have a3 := abs_le.1 ((drift_lip h hδ in0 (x (node N k)) (x s)).trans (md s hs))
      have a4 := abs_le.1 (tm s hs (x s))
      rw [abs_le]
      constructor <;> linarith [a1.1, a1.2, a2.1, a2.2, a3.1, a3.2, a4.1, a4.2]
  have gs := slope_div (β := β) hN k
  have e : y (k + 1) - x (node N (k + 1)) = (y k - x (node N k)) +
      (l k - slope β N k) * (1 / N) * p k (y k) + ((β (node N k) - β (node N (k + 1))) * p k (y k) -
        (x (node N (k + 1)) - x (node N k) - (b (node N (k + 1)) - b (node N k)))) := by
    rw [ys, ← gs, jumps]; ring
  have t2 : |(l k - slope β N k) * (1 / N) * p k (y k)| ≤ |l k - slope β N k| * (1 / N) := by
    have q : (0 : ℝ) ≤ 1 / N := by positivity
    rw [abs_mul, abs_mul, abs_of_nonneg q]
    exact mul_le_of_le_one_right (by positivity) (hp k _)
  rw [e]
  refine (abs_add_le _ _).trans ((add_le_add ((abs_add_le _ _).trans (add_le_add le_rfl t2)) s1).trans
    (le_of_eq ?_))
  ring

/-- Error of the last part. -/
lemma trace_late (h : Cone β) (hγ : Falls β γ) (hx : Solves β γ b x) (hN : 0 < N)
    (hl : ∀ k, 0 ≤ l k) (hp : ∀ k y, |p k y| ≤ 1) {J : ℕ} (JN : J ≤ N) :
    |trace l (mesh N) p (jumps b N) N - x 1| ≤
      |trace l (mesh N) p (jumps b N) J - x (node N J)| + 2 * (β (node N J) - β 1) +
        ∑ i ∈ Finset.range N, |l i - slope β N i| * (1 / N) := by
  have h1 := right_mem_Icc.2 (zero_le_one (α := ℝ))
  set y := trace l (mesh N) p (jumps b N)
  have ys : ∀ k, y (k + 1) = y k + l k * (1 / N) * p k (y k) + jumps b N k := fun k => trace_step k _
  have sx := hx.step h hγ (node_mem N J) h1 (node_mem N J).2 (q := 0) (D := 1) fun s hs => by
    rw [zero_sub, abs_neg]
    exact drift_abs h ⟨(node_mem N J).1.trans hs.1.le, hs.2⟩ _
  have sy : ∀ k, J ≤ k → |y k - y J - (b (node N k) - b (node N J))| ≤
      ∑ i ∈ Finset.Ico J k, l i * (1 / N) := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base => simp
    | succ k hk ih =>
      have q : 0 ≤ l k * (1 / (N : ℝ)) := mul_nonneg (hl k) (by positivity)
      have c : |l k * (1 / N) * p k (y k)| ≤ l k * (1 / N) := by
        rw [abs_mul, abs_of_nonneg q]; exact mul_le_of_le_one_right q (hp k _)
      rw [Finset.sum_Ico_succ_top hk, ys, show y k + l k * (1 / N) * p k (y k) + jumps b N k - y J -
        (b (node N (k + 1)) - b (node N J)) = (y k - y J - (b (node N k) - b (node N J))) +
          l k * (1 / N) * p k (y k) by rw [jumps]; ring]
      exact (abs_add_le _ _).trans (add_le_add ih c)
  have sy := sy N JN
  have ls : ∑ i ∈ Finset.Ico J N, l i * (1 / N) ≤ ∑ i ∈ Finset.range N,
      |l i - slope β N i| * (1 / N) + (β (node N J) - β 1) := by
    have a : ∑ i ∈ Finset.Ico J N, l i * (1 / (N : ℝ)) ≤ ∑ i ∈ Finset.Ico J N,
        (|l i - slope β N i| * (1 / N) + slope β N i * (1 / N)) := Finset.sum_le_sum fun i _ => by
      rw [← add_mul]
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      linarith [le_abs_self (l i - slope β N i)]
    refine a.trans ?_
    rw [Finset.sum_add_distrib, slope_tele hN JN, node_end hN]
    refine add_le_add ?_ le_rfl
    exact Finset.sum_le_sum_of_subset_of_nonneg (fun i hi =>
      Finset.mem_range.2 (Finset.mem_Ico.1 hi).2) fun i _ _ => by positivity
  rw [node_end hN] at sy
  have m' := neg_abs_le (y J - x (node N J))
  have m'' := le_abs_self (y J - x (node N J))
  have x' := abs_le.1 sx
  have y' := abs_le.1 (sy.trans ls)
  rw [abs_le]
  constructor <;> linarith [x'.1, x'.2, y'.1, y'.2]

/-- Error before the last part. -/
lemma trace_mid (h : Cone β) (hγ : Falls β γ) (hx : Solves β γ b x) (hb0 : b 0 = 0) (hN : 0 < N)
    (hp : ∀ k y, |p k y| ≤ 1) {δ κ : ℝ} (hδ : 0 < δ) (hκ : 0 ≤ κ) {J : ℕ} (JN : J ≤ N)
    (low : ∀ k < J, node N (k + 1) ≤ 1 - δ)
    (pk : ∀ k < J, ∀ w, |p k w - drift β (node N k) w| ≤ 2 * κ)
    (tm : ∀ k < J, ∀ s ∈ Ioo (node N k) (node N (k + 1)), ∀ w,
      |drift β (node N k) w - drift β s w| ≤ κ)
    (md : ∀ k < J, ∀ s ∈ Ioo (node N k) (node N (k + 1)), bound β δ * |x (node N k) - x s| ≤ κ) :
    |trace l (mesh N) p (jumps b N) J - x (node N J)| ≤ Real.exp (bound β δ * β 0) *
      (∑ i ∈ Finset.range N, |l i - slope β N i| * (1 / N) + β 0 * (4 * κ)) := by
  have C0 := bound_pos h hδ
  set g : ℕ → ℝ := fun k => β (node N k) - β (node N (k + 1)) with hg
  have g0 : ∀ k, 0 ≤ g k := fun k => sub_nonneg.2 (h.anti (node_mem _ _) (node_mem _ _)
    (node_mono N k.le_succ))
  set r : ℕ → ℝ := fun k => |l k - slope β N k| * (1 / N) + g k * (4 * κ) with hr
  have r0 : ∀ k, 0 ≤ r k := fun k => by have := g0 k; simp only [hr]; positivity
  have start : |trace l (mesh N) p (jumps b N) 0 - x (node N 0)| ≤ 0 := by
    have : x 0 = 0 := by rw [hx.eq 0 (left_mem_Icc.2 zero_le_one), hb0]; simp
    rw [node_zero, this]; simp [trace]
  have big := gron (e := fun k => |trace l (mesh N) p (jumps b N) k - x (node N k)|) C0.le g0 r0 start
    (fun k hk => trace_one h hγ hx hN hp hδ (low k hk) (pk k hk) (tm k hk) (md k hk)) J le_rfl
  refine big.trans ?_
  have sumg : ∑ i ∈ Finset.range J, g i ≤ β 0 := by
    have := slope_sum (β := β) hN J
    simp only [slope_div hN] at this
    rw [this]; linarith [h.nonneg (node_mem N J)]
  have sumd : ∑ i ∈ Finset.range J, |l i - slope β N i| * (1 / (N : ℝ)) ≤
      ∑ i ∈ Finset.range N, |l i - slope β N i| * (1 / N) :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono JN) fun i _ _ => by positivity
  refine mul_le_mul (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left sumg C0.le)) ?_
    (Finset.sum_nonneg fun i _ => r0 i) (Real.exp_pos _).le
  simp only [hr]
  rw [Finset.sum_add_distrib, ← Finset.sum_mul (f := g)]
  exact add_le_add sumd (mul_le_mul_of_nonneg_right sumg (by positivity))

end one

/-- **Time stepping converges**, uniformly over guided feedbacks. -/
theorem trace_end (h : Cone β) (hγ : Falls β γ) (hx : Solves β γ b x) (hb0 : b 0 = 0)
    {ε : ℝ} (hε : 0 < ε) : ∃ K0 : ℕ, 0 < K0 ∧ ∃ η > 0, ∀ K ≥ K0, ∀ M > 0, ∀ p : ℕ → ℝ → ℝ,
      (∀ k y, |p k y| ≤ 1) → Guided β K M η p →
        |trace (fun j => slope β K (j / M)) (mesh (K * M)) p (jumps b (K * M)) (K * M) - x 1| ≤ ε := by
  have h0 := left_mem_Icc.2 (zero_le_one (α := ℝ))
  have h1 := right_mem_Icc.2 (zero_le_one (α := ℝ))
  have b0 := h.nonneg h0
  obtain ⟨δ₀, δ₀0, tail⟩ := modulus h (show 0 < ε / 8 by positivity)
  set δ := min (δ₀ / 3) (1 / 3) with hδ
  have δ0 : 0 < δ := by positivity
  have δ1 : 3 * δ ≤ δ₀ := by have := min_le_left (δ₀ / 3) (1 / 3 : ℝ); linarith
  have δ2 : 3 * δ ≤ 1 := by have := min_le_right (δ₀ / 3) (1 / 3 : ℝ); linarith
  have C0 := bound_pos h δ0
  set C := bound β δ
  set E := Real.exp (C * β 0) with hE
  have E1 : 1 ≤ E := Real.one_le_exp (by positivity)
  have E0 : 0 < E := one_pos.trans_le E1
  set κ := ε / (16 * E * (β 0 + 1)) with hκ
  have κ0 : 0 < κ := by positivity
  obtain ⟨K1, hK1, gu⟩ := guide_near h δ0 κ0
  obtain ⟨ρ₂, ρ₂0, tm⟩ := drift_time h δ0 κ0
  obtain ⟨ρ₃, ρ₃0, md⟩ := Metric.uniformContinuousOn_iff.1
    (isCompact_Icc.uniformContinuousOn_of_continuous hx.cont) (κ / C) (by positivity)
  obtain ⟨K2, hK2, df⟩ := defect_small h (show 0 < ε / (8 * E) by positivity)
  obtain ⟨K3, hK3, sm⟩ := small_step (show 0 < min ρ₂ (min (ρ₃ / 2) (δ / 4)) by positivity)
  refine ⟨max (max K1 K2) K3, lt_of_lt_of_le hK3 (le_max_right _ _), δ, δ0,
    fun K hK M hM p hp ⟨m, hm, guide⟩ => ?_⟩
  have kK1 : K1 ≤ K := ((le_max_left _ _).trans (le_max_left _ _)).trans hK
  have kK2 : K2 ≤ K := ((le_max_right _ _).trans (le_max_left _ _)).trans hK
  have kK3 : K3 ≤ K := (le_max_right _ _).trans hK
  have hK0 : 0 < K := lt_of_lt_of_le hK3 kK3
  have def1 : ∑ i ∈ Finset.range (K * M), |slope β K (i / M) - slope β (K * M) i| *
    (1 / ((K * M : ℕ) : ℝ)) ≤ ε / (8 * E) := df K kK2 M hM
  have gu := gu K kK1 M hM
  have step := sm (K * M) (kK3.trans (Nat.le_mul_of_pos_right K hM))
  have N0 : 0 < K * M := Nat.mul_pos hK0 hM
  have l0 : ∀ j, 0 ≤ slope β K (j / M) := fun j => slope_nonneg h _ _
  generalize K * M = N at *
  have N' : (0 : ℝ) < N := by exact_mod_cast N0
  have st2 : (1 : ℝ) / N ≤ ρ₂ := step.trans (min_le_left _ _)
  have st3 : (1 : ℝ) / N < ρ₃ := by
    have := step.trans ((min_le_right _ _).trans (min_le_left _ _)); linarith
  have st4 : (1 : ℝ) / N ≤ δ / 4 := step.trans ((min_le_right _ _).trans (min_le_right _ _))
  have Nδ : 4 ≤ δ * N := by rw [div_le_iff₀ N'] at st4; linarith
  set J := ⌊(1 - 2 * δ) * N⌋₊ with hJ
  have J1 : (J : ℝ) ≤ (1 - 2 * δ) * N := Nat.floor_le (mul_nonneg (by linarith) N'.le)
  have J2 : (1 - 2 * δ) * N < J + 1 := Nat.lt_floor_add_one _
  have JN : J ≤ N := by
    have : (J : ℝ) ≤ N := by nlinarith
    exact_mod_cast this
  have kJ : ∀ k < J, ((k + 1 : ℕ) : ℝ) ≤ (1 - 2 * δ) * N := fun k hk =>
    le_trans (by exact_mod_cast hk) J1
  have low1 : ∀ k < J, ((k + 1 : ℕ) : ℝ) / N ≤ 1 - δ := fun k hk => by
    rw [div_le_iff₀ N']; nlinarith [kJ k hk]
  have low : ∀ k < J, node N (k + 1) ≤ 1 - δ := fun k hk => by
    rw [node_of_le (by omega)]; exact low1 k hk
  have near : ∀ k, ∀ s ∈ Ioo (node N k) (node N (k + 1)), |node N k - s| ≤ 1 / N := fun k s hs => by
    rw [abs_sub_comm, abs_of_pos (sub_pos.2 hs.1)]; linarith [node_step N k, hs.2]
  have mid := trace_mid (l := fun j => slope β K (j / M)) h hγ hx hb0 N0 hp δ0 κ0.le JN low
    (fun k hk w => by
      rw [guide k (by
        have a := kJ k hk
        have : ((k + m : ℕ) : ℝ) < N := by push_cast at *; nlinarith
        exact_mod_cast this)]
      exact gu k (low1 k hk) w)
    (fun k hk s hs w => tm _ ⟨(node_mem N k).1, (node_mono N k.le_succ).trans (low k hk)⟩ s
      ⟨(node_mem N k).1.trans hs.1.le, hs.2.le.trans (low k hk)⟩ ((near k s hs).trans st2) w)
    (fun k _ s hs => by
      have := (md _ (node_mem N k) s ⟨(node_mem N k).1.trans hs.1.le,
        hs.2.le.trans (node_mem N (k + 1)).2⟩ (by
          rw [Real.dist_eq]; exact (near k s hs).trans_lt st3)).le
      rwa [Real.dist_eq, le_div_iff₀' C0] at this)
  have last := trace_late h hγ hx N0 l0 hp JN
  have nJ : node N J = J / N := node_of_le JN
  have late : β (node N J) - β 1 ≤ ε / 8 := (abs_le.1 (tail _ (node_mem N J) 1 h1 (by
    have : 1 - 3 * δ ≤ node N J := by rw [nJ, le_div_iff₀ N']; nlinarith
    have := (node_mem N J).2
    rw [abs_le]; constructor <;> linarith))).2
  have mid' : Real.exp (C * β 0) * (∑ i ∈ Finset.range N, |slope β K (i / M) - slope β N i| *
      (1 / (N : ℝ)) + β 0 * (4 * κ)) ≤ 3 * ε / 8 := by
    refine (mul_le_mul_of_nonneg_left (add_le_add def1 le_rfl) E0.le).trans ?_
    have e1 : E * (ε / (8 * E)) = ε / 8 := by field_simp
    have e2 : E * (β 0 * (4 * κ)) = ε / 4 * (β 0 / (β 0 + 1)) := by rw [hκ]; field_simp; ring
    have e3 : β 0 / (β 0 + 1) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
    rw [mul_add, e1, e2]
    nlinarith
  have def2 : ε / (8 * E) ≤ ε / 8 := by gcongr; linarith
  have mid2 := mid.trans mid'
  have def3 := def1.trans def2
  linarith

end GaussianRounds

#print axioms GaussianRounds.trace_end
