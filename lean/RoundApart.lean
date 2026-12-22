import RoundFar

/-! The average end on the positive side, given that the end is positive, strictly increases in the
starting point, with a bound that does not depend on the grid. The slopes stay bounded before the last
eighth of the time. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal Topology

noncomputable section

namespace GaussianRounds

variable {l : ℕ → ℝ} {d : ℕ → ℝ≥0} {f φ : ℝ → ℝ}

/-- Several transitions are bounded below by the free average. -/
theorem pull_root (hl : ∀ k, 0 ≤ l k) (hd : ∀ k, d k ≠ 0) (hf : Lip 1 f) (hm : Measurable φ)
    (h0 : ∀ y, 0 ≤ φ y) (h1 : ∀ y, φ y ≤ 1) (n : ℕ) : ∀ k x,
      heat (∑ i ∈ Finset.Ico k (k + n), d i) (fun y => √(φ y)) x ^ 2 ≤
        Real.exp (∑ i ∈ Finset.Ico k (k + n), l i ^ 2 * d i) * pull l d f φ k n x := by
  have ab : ∀ y, |φ y| ≤ 1 := fun y => by rw [abs_of_nonneg (h0 y)]; exact h1 y
  have rm : Mild fun y => √(φ y) := .bdd hm.sqrt (A := 1) fun y => by
    rw [abs_of_nonneg (Real.sqrt_nonneg _)]; exact Real.sqrt_le_one.2 (h1 y)
  induction n with
  | zero => intro k x; simp [heat_none, pull, Real.sq_sqrt (h0 x)]
  | succ n ih =>
    intro k x
    have cut : ∀ {α : Type} [AddCommMonoid α] (F : ℕ → α), ∑ i ∈ Finset.Ico k (k + (n + 1)), F i =
        F k + ∑ i ∈ Finset.Ico (k + 1) (k + 1 + n), F i := fun F => by
      rw [show k + 1 + n = k + (n + 1) by ring]
      exact Finset.sum_eq_sum_Ico_succ_bot (by omega) _
    rw [cut, cut, pull_succ, ← heat_heat rm]
    set τ := ∑ i ∈ Finset.Ico (k + 1) (k + 1 + n), d i
    set s := ∑ i ∈ Finset.Ico (k + 1) (k + 1 + n), l i ^ 2 * d i
    set p := pull l d f φ (k + 1) n with hp
    obtain ⟨pm, pb⟩ := pull_mild hl hd hf.short hm ab n (k + 1)
    have gz : Grow fun _ : ℝ => (0 : ℝ) := .bdd measurable_const (C := 0) fun y => by simp
    have gφ : Grow φ := .bdd hm ab
    have p0 : ∀ y, 0 ≤ p y := fun y => by
      have a := pull_mono' hl hd hf.short gz gφ h0 n (k + 1) y
      rwa [pull_const hl hf.short] at a
    have p1 : ∀ y, p y ≤ 1 := fun y => (le_abs_self _).trans (pb y)
    have mp : Mild p := .bdd pm pb
    have rp : Mild fun y => √(p y) := .bdd pm.sqrt (A := 1) fun y => by
      rw [abs_of_nonneg (Real.sqrt_nonneg _)]; exact Real.sqrt_le_one.2 (p1 y)
    have mh : Mild (heat τ fun y => √(φ y)) := by
      refine .bdd (A := 1) ?_ fun y => ?_
      · have sm : StronglyMeasurable fun q : ℝ × ℝ => √(φ (q.1 + q.2)) :=
          (hm.comp (measurable_fst.add measurable_snd)).sqrt.stronglyMeasurable
        exact (sm.integral_prod_right (ν := gau τ)).measurable
      · have a := heat_mono (d := τ) rm (Mild.const 1) (fun y => Real.sqrt_le_one.2 (h1 y)) y
        rw [heat_const] at a
        have b : 0 ≤ heat τ (fun y => √(φ y)) y := integral_nonneg fun _ => Real.sqrt_nonneg _
        rw [abs_of_nonneg b]; exact a
    have step : heat (d k) (heat τ fun y => √(φ y)) x ≤ √(Real.exp s) * heat (d k) (fun y => √(p y)) x := by
      rw [← heat_smul]
      refine heat_mono mh ((Mild.const _).mul rp) (fun y => ?_) x
      rw [← Real.sqrt_mul (Real.exp_pos _).le]
      exact Real.le_sqrt_of_sq_le (ih (k + 1) y)
    have n0 : 0 ≤ heat (d k) (heat τ fun y => √(φ y)) x :=
      integral_nonneg fun _ => integral_nonneg fun _ => Real.sqrt_nonneg _
    have root := tilt_root (hd k) (run_lip hl d hf n (k + 1)) (l k) mp p0 rp x
    calc _ ≤ (√(Real.exp s) * heat (d k) (fun y => √(p y)) x) ^ 2 := pow_le_pow_left₀ n0 step 2
      _ = Real.exp s * heat (d k) (fun y => √(p y)) x ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (Real.exp_pos _).le]
      _ ≤ Real.exp s * (Real.exp (l k ^ 2 * d k) *
          tilt (l k) (d k) (run l d f (k + 1) n) p x) := mul_le_mul_of_nonneg_left root (Real.exp_pos _).le
      _ = _ := by rw [Real.exp_add]; ring

/-- Mass of an interval in a bounded range. -/
lemma gau_low {τ : ℝ≥0} (hτ : τ ≠ 0) {a b K : ℝ} (hab : a ≤ b) (ha : -K ≤ a) (hb : b ≤ K) :
    (b - a) * gaussianPDFReal 0 τ K ≤ (gau τ).real (Icc a b) := by
  have e : (gau τ).real (Icc a b) = ∫ x in Icc a b, gaussianPDFReal 0 τ x := by
    rw [measureReal_def, gaussianReal_apply_eq_integral _ hτ, ENNReal.toReal_ofReal]
    exact integral_nonneg fun x => gaussianPDFReal_nonneg _ _ _
  have c : (b - a) * gaussianPDFReal 0 τ K = ∫ _ in Icc a b, gaussianPDFReal 0 τ K := by
    rw [setIntegral_const, smul_eq_mul, Real.volume_real_Icc_of_le hab]
  rw [e, c]
  refine setIntegral_mono_on (by simp) (integrable_gaussianPDFReal 0 τ).integrableOn
    measurableSet_Icc fun x hx => ?_
  unfold gaussianPDFReal
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity)
  have : x ^ 2 ≤ K ^ 2 := sq_le_sq' (by linarith [hx.1]) (by linarith [hx.2])
  rw [sub_zero, sub_zero]
  have t0 : (0 : ℝ) < τ := d_pos hτ
  gcongr

lemma heat_low {τ : ℝ≥0} (hτ : τ ≠ 0) (hm : Measurable φ) (h0 : ∀ y, 0 ≤ φ y) (h1 : ∀ y, φ y ≤ 1)
    {a b K x : ℝ} (hab : a ≤ b) (ha : -K ≤ a - x) (hb : b - x ≤ K) (h : ∀ y ∈ Icc a b, φ y = 1) :
    (b - a) * gaussianPDFReal 0 τ K ≤ heat τ φ x := by
  have e := gau_low hτ (sub_le_sub_right hab x) ha hb
  rw [sub_sub_sub_cancel_right] at e
  refine e.trans ?_
  have i : (gau τ).real (Icc (a - x) (b - x)) =
      ∫ z, (Icc (a - x) (b - x)).indicator (fun _ => (1 : ℝ)) z ∂(gau τ) := by
    rw [integral_indicator_const _ measurableSet_Icc]; simp
  rw [i]
  have ab : ∀ y, |φ y| ≤ 1 := fun y => by rw [abs_of_nonneg (h0 y)]; exact h1 y
  refine integral_mono ((integrable_const _).indicator measurableSet_Icc)
    ((Mild.bdd hm ab).int_shift τ x) fun z => ?_
  by_cases hz : z ∈ Icc (a - x) (b - x)
  · rw [indicator_of_mem hz, h _ ⟨by linarith [hz.1], by linarith [hz.2]⟩]
  · rw [indicator_of_notMem hz]; exact h0 _

/-- Exponentials of functions with bounded second derivative. -/
lemma Fine.semi {F s c : ℝ → ℝ} (h : Fine F s c) {Q m : ℝ} (hc : ∀ y, c y ≤ Q) (hm : 0 ≤ m) :
    Semi (m * Q) fun y => Real.exp (-(m * F y)) := fun η hη v w hvw => by
  have s1 : ∀ x, s (x + η) - s x ≤ Q * η := fun x => by
    have := image_sub_le_mul_sub_of_deriv_le (fun y => (h.derc y).differentiableAt)
      (fun y => by rw [(h.derc y).deriv]; exact hc y) (by linarith : x ≤ x + η)
    rwa [add_sub_cancel_left] at this
  have d1 : ∀ x, HasDerivAt (fun x => F (x + η) - F x) (s (x + η) - s x) x := fun x =>
    ((h.ders (x + η)).comp_add_const x η).sub (h.ders x)
  have a := image_sub_le_mul_sub_of_deriv_le (fun y => (d1 y).differentiableAt)
    (fun y => by rw [(d1 y).deriv]; exact s1 y) hvw
  rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
  refine Real.exp_le_exp.2 ?_
  have := mul_le_mul_of_nonneg_left a hm
  linarith

section chain
variable (hl : ∀ k, 0 ≤ l k) (hd : ∀ k, d k ≠ 0) (N : ℕ)

/-- The recursion of the absolute value up to the final step `N`. -/
def full (l : ℕ → ℝ) (d : ℕ → ℝ≥0) (N k : ℕ) : ℝ → ℝ := run l d (fun y => |y|) k (N - k)

/-- Weight of one transition toward the positive side. -/
def lean (l : ℕ → ℝ) (d : ℕ → ℝ≥0) (N k : ℕ) (y : ℝ) : ℝ :=
  hit l d (k + 1) (N - (k + 1)) y * Real.exp (l k * full l d N (k + 1) y)

variable {N}

lemma full_step {k : ℕ} (hk : k < N) : full l d N k = back (l k) (d k) (full l d N (k + 1)) := by
  unfold full
  rw [show N - k = (N - (k + 1)) + 1 by omega]; rfl

lemma hit_step {k : ℕ} (hk : k < N) : hit l d k (N - k) =
    tilt (l k) (d k) (full l d N (k + 1)) (hit l d (k + 1) (N - (k + 1))) := by
  unfold full hit
  rw [show N - k = (N - (k + 1)) + 1 by omega]; rfl

lemma gone_step {k : ℕ} (hk : k < N) : gone l d k (N - k) =
    tilt (l k) (d k) (full l d N (k + 1)) (gone l d (k + 1) (N - (k + 1))) := by
  unfold full gone
  rw [show N - k = (N - (k + 1)) + 1 by omega]; rfl

include hl in
lemma full_short (k : ℕ) : Short (full l d N k) := run_short hl d lip_abs.short _ k

include hl hd in
lemma lean_mild (k : ℕ) : Mild (lean l d N k) :=
  (hit_grow hl hd _ _).mild.mul ((full_short hl (k + 1)).exp _)

include hl hd in
lemma lean_nonneg (k : ℕ) (y : ℝ) : 0 ≤ lean l d N k y :=
  mul_nonneg (hit_mem hl hd _ _ y).1 (Real.exp_pos _).le

include hl in
lemma lean_heat {k : ℕ} (hk : k < N) (y : ℝ) : heat (d k) (lean l d N k) y =
    hit l d k (N - k) y * Real.exp (l k * full l d N k y) := by
  have s := full_short (d := d) (N := N) hl (k + 1)
  rw [hit_step hk, full_step hk, exp_back' s, tilt, div_mul_cancel₀ _ (heat_exp_pos s _ _ _).ne']
  rfl

lemma improve {s b e : ℝ} (hs : 0 < s) (hb : 0 ≤ b) (he : 0 < e) :
    (1 / s + b) / (1 + (1 / s + b) * e) ≤ 1 / (e + s) + b := by
  have a0 : 0 < 1 / s := by positivity
  have e1 : 1 / (e + s) = 1 / s / (1 + 1 / s * e) := by field_simp; ring
  rw [e1]
  set a := 1 / s
  have h1 : 0 < 1 + a * e := by positivity
  have h2 : 0 < 1 + (a + b) * e := by positivity
  rw [div_add' _ _ _ h1.ne', div_le_div_iff₀ h2 h1]
  have : 0 ≤ (a + b) * b * e + a * b * e * (1 + (a + b) * e) := by positivity
  nlinarith

variable {T : ℕ} {Q : ℝ} (hQ : ∀ k < T, ∃ s c, Fine (full l d N k) s c ∧ ∀ y, c y ≤ Q)
  (hm : ∀ i j, i ≤ j → j < T → l i ≤ l j) (hT : T ≤ N)
include hl hd hQ hm hT

lemma lean_next {k : ℕ} (hk : k + 1 < T) {a : ℝ} (h : Semi a (heat (d (k + 1)) (lean l d N (k + 1)))) :
    Semi (a + (l (k + 1) - l k) * Q) (lean l d N k) := by
  obtain ⟨s, c, hF, hc⟩ := hQ (k + 1) hk
  have m0 : 0 ≤ l (k + 1) - l k := sub_nonneg.2 (hm _ _ k.le_succ hk)
  have a1 := h.mul (hF.semi hc m0) (fun y => integral_nonneg fun z => lean_nonneg hl hd _ _)
    fun y => (Real.exp_pos _).le
  have e : (fun y => heat (d (k + 1)) (lean l d N (k + 1)) y *
      Real.exp (-((l (k + 1) - l k) * full l d N (k + 1) y))) = lean l d N k := by
    ext y
    rw [lean_heat hl (by omega : k + 1 < N), mul_assoc, ← Real.exp_add, lean]
    congr 2; ring
  rwa [e] at a1

/-- Averages toward the positive side are log-convex up to a square. -/
theorem lean_semi (j : ℕ) : ∀ k, k + (j + 1) = T →
    Semi (1 / (∑ i ∈ Finset.Ico k T, (d i : ℝ)) + Q * (l (T - 1) - l k))
      (heat (d k) (lean l d N k)) := by
  have Q0 : 0 < T → 0 ≤ Q := fun h => by
    obtain ⟨s, c, hF, hc⟩ := hQ 0 h
    exact (hF.c0 0).trans (hc 0)
  induction j with
  | zero =>
    intro k hk
    have e : T = k + 1 := hk.symm
    have a := semi_first (hd k) (lean_mild hl hd (N := N) k) (lean_nonneg hl hd k)
    have e1 : T - 1 = k := by omega
    rw [e1, e]
    simpa using a
  | succ j ih =>
    intro k hk
    have h1 := lean_next hl hd hQ hm hT (by omega) (ih (k + 1) (by omega))
    have cut : ∑ i ∈ Finset.Ico k T, (d i : ℝ) = d k + ∑ i ∈ Finset.Ico (k + 1) T, (d i : ℝ) :=
      Finset.sum_eq_sum_Ico_succ_bot (by omega) _
    set s := ∑ i ∈ Finset.Ico (k + 1) T, (d i : ℝ)
    have s0 : 0 < s := Finset.sum_pos (fun i _ => d_pos (hd i)) ⟨k + 1, by simp; omega⟩
    have b0 : 0 ≤ Q * (l (T - 1) - l k) :=
      mul_nonneg (Q0 (by omega)) (sub_nonneg.2 (hm _ _ (by omega) (by omega)))
    have e : 1 / s + Q * (l (T - 1) - l (k + 1)) + (l (k + 1) - l k) * Q =
        1 / s + Q * (l (T - 1) - l k) := by ring
    rw [e] at h1
    rw [cut]
    exact (h1.heat (by positivity) (hd k) (lean_mild hl hd k)).weaken
      (fun y => integral_nonneg fun z => lean_nonneg hl hd _ _) (improve s0 b0 (d_pos (hd k)))

omit hT hm hQ in
lemma hit_pos (k n : ℕ) (x : ℝ) : 0 < hit l d k (n + 1) x := by
  have hs : ∀ y, √(side y) = side y := fun y => by unfold side; split_ifs <;> simp
  have a := pull_root hl hd lip_abs side_grow.1 (fun y => (side_mem y).1) (fun y => (side_mem y).2)
    (n + 1) k x
  simp only [hs] at a
  have t0 : ∑ i ∈ Finset.Ico k (k + (n + 1)), d i ≠ 0 := by
    refine (Finset.sum_pos (fun i _ => pos_iff_ne_zero.2 (hd i)) ⟨k, by simp⟩).ne'
  have b := heat_low t0 side_grow.1 (fun y => (side_mem y).1) (fun y => (side_mem y).2)
    (a := |x| + 1) (b := |x| + 2) (K := 2 * |x| + 2) (x := x) (by linarith)
    (by linarith [abs_nonneg x, le_abs_self x]) (by linarith [neg_abs_le x])
    fun y hy => by unfold side; rw [if_pos (by linarith [hy.1, abs_nonneg x])]
  have c : 0 < gaussianPDFReal 0 (∑ i ∈ Finset.Ico k (k + (n + 1)), d i) (2 * |x| + 2) :=
    gaussianPDFReal_pos _ _ _ t0
  have e : |x| + 2 - (|x| + 1) = 1 := by ring
  rw [e, one_mul] at b
  have := pow_pos (c.trans_le b) 2
  exact pos_of_mul_pos_right (this.trans_le a) (Real.exp_pos _).le

/-- Average end on the positive side, given that the end is there. -/
def mean (l : ℕ → ℝ) (d : ℕ → ℝ≥0) (k n : ℕ) (x : ℝ) : ℝ := gone l d k n x / hit l d k n x

omit hT hm hQ in
lemma mean_mono (k n : ℕ) : Monotone (mean l d k (n + 1)) := fun x y hxy => by
  have a := pull_order hl hd lip_abs.short plus_grow side_grow plus_side (n + 1) k x y hxy
  unfold mean
  rw [div_le_div_iff₀ (hit_pos hl hd k n x) (hit_pos hl hd k n y)]
  exact a

omit hT hm hQ in
lemma mean_nonneg (k n : ℕ) (x : ℝ) : 0 ≤ mean l d k n x :=
  div_nonneg (gone_nonneg hl hd k n x) (hit_mem hl hd k n x).1

omit hT hm hQ in
lemma mean_grow (k n : ℕ) : Grow (mean l d k (n + 1)) := by
  obtain ⟨m, C, C0, hC⟩ := gone_grow hl hd k (n + 1)
  have pos : ∀ y, 0 ≤ y → mean l d k (n + 1) y ≤ 2 * C * (1 + |y|) := fun y hy => by
    unfold mean
    rw [div_le_iff₀ (hit_pos hl hd k n y)]
    have a := (le_abs_self _).trans (hC y)
    have b := hit_half hl hd k n hy
    have c : 0 ≤ C * (1 + |y|) := by positivity
    nlinarith
  refine ⟨m.div (hit_grow hl hd k (n + 1)).1, 2 * C, by positivity, fun y => ?_⟩
  rw [abs_of_nonneg (mean_nonneg hl hd k (n + 1) y)]
  rcases le_total 0 y with h | h
  · exact pos y h
  · refine (mean_mono hl hd k n h).trans ((pos 0 le_rfl).trans ?_)
    rw [abs_zero]
    exact mul_le_mul_of_nonneg_left (by linarith [abs_nonneg y]) (by positivity)

omit hT hm hQ in
/-- **A shift of the starting point is carried along the motion.** -/
theorem carry {t : ℕ} (ht : t < N) {C e : ℝ} (hC : 0 ≤ C) (he : 0 ≤ e)
    (hG : ∀ k < t, Semi C (lean l d N k)) (j : ℕ) : ∀ k, k + j = t → ∀ x,
      pull l d (full l d N t) (fun y => (mean l d t (N - t) (y + e) - mean l d t (N - t) y) *
        hit l d t (N - t) y) k j x ≤
      (mean l d k (N - k) (x + e * ∏ i ∈ Finset.Ico k t, (1 + C * d i)) - mean l d k (N - k) x) *
        hit l d k (N - k) x := by
  have hq : ∀ k ≤ t, ∃ n, N - k = n + 1 := fun k hk => ⟨N - k - 1, by omega⟩
  have gq : ∀ k ≤ t, Grow (mean l d k (N - k)) := fun k hk => by
    obtain ⟨n, hn⟩ := hq k hk; rw [hn]; exact mean_grow hl hd k n
  have pq : ∀ k ≤ t, ∀ y, 0 < hit l d k (N - k) y := fun k hk y => by
    obtain ⟨n, hn⟩ := hq k hk; rw [hn]; exact hit_pos hl hd k n y
  have mq : ∀ k ≤ t, Monotone (mean l d k (N - k)) := fun k hk => by
    obtain ⟨n, hn⟩ := hq k hk; rw [hn]; exact mean_mono hl hd k n
  have ahead : ∀ k ≤ t, ∀ η : ℝ, Grow fun y => mean l d k (N - k) (y + η) := fun k hk η => by
    obtain ⟨m, C, C0, h⟩ := gq k hk
    refine ⟨m.comp (measurable_id.add_const η), C * (1 + |η|), by positivity, fun y => (h _).trans ?_⟩
    have := abs_add_le y η
    have := mul_nonneg (abs_nonneg y) (abs_nonneg η)
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (by nlinarith) C0
  have dm : ∀ k ≤ t, ∀ η : ℝ, Mild fun y => (mean l d k (N - k) (y + η) - mean l d k (N - k) y) *
      hit l d k (N - k) y := fun k hk η =>
    ((ahead k hk η).mild.sub (gq k hk).mild).mul (hit_grow hl hd _ _).mild
  have dg : ∀ k ≤ t, ∀ η : ℝ, Grow fun y => (mean l d k (N - k) (y + η) - mean l d k (N - k) y) *
      hit l d k (N - k) y := fun k hk η => by
    obtain ⟨m1, C1, C10, h1⟩ := ahead k hk η
    obtain ⟨m2, C2, C20, h2⟩ := gq k hk
    refine ⟨(m1.sub m2).mul (hit_grow hl hd _ _).1, C1 + C2, by positivity, fun y => ?_⟩
    obtain ⟨a1, a2⟩ := hit_mem hl hd k (N - k) y
    rw [abs_mul, abs_of_nonneg a1]
    refine (mul_le_of_le_one_right (abs_nonneg _) a2).trans ((abs_sub _ _).trans ?_)
    have := h1 y; have := h2 y; linarith
  induction j with
  | zero =>
    intro k hk x
    rw [add_zero] at hk
    rw [hk]; simp [pull]
  | succ j ih =>
    intro k hk x
    have kt : k < t := by omega
    have kN : k < N := by omega
    set η' := e * ∏ i ∈ Finset.Ico (k + 1) t, (1 + C * d i) with hη'
    have dk := d_pos (hd k)
    have p : 0 < 1 + C * d k := by positivity
    have hη : e * ∏ i ∈ Finset.Ico k t, (1 + C * d i) = η' * (1 + C * d k) := by
      rw [hη', Finset.prod_eq_prod_Ico_succ_bot kt]; ring
    have η0 : 0 ≤ η' := mul_nonneg he (Finset.prod_nonneg fun i _ => by positivity)
    rw [hη]
    set η := η' * (1 + C * d k) with hηd
    have hdiv : η / (1 + C * d k) = η' := by rw [hηd]; field_simp
    have rr : run l d (full l d N t) (k + 1) j = full l d N (k + 1) := by
      unfold full
      rw [show N - (k + 1) = j + (N - t) by omega, run_add, show k + 1 + j = t by omega]
    have sF := full_short (d := d) (N := N) hl (k + 1)
    have sT := full_short (d := d) (N := N) hl t
    rw [pull_succ, rr]
    have a1 := tilt_mono (l := l k) (d := d k) sF
      (pull_Grow hl hd sT (dg t le_rfl e) j (k + 1)).mild (dm (k + 1) (by omega) η')
      (ih (k + 1) (by omega)) x
    refine a1.trans ?_
    set q := mean l d (k + 1) (N - (k + 1))
    have b := semi_ahead (hd k) (lean_mild hl hd (N := N) k) (gq (k + 1) (by omega)).mild
      (mq (k + 1) (by omega)) (hG k kt) hC (by positivity : 0 ≤ η) x
    rw [hdiv] at b
    have Z := heat_exp_pos sF (l k) (d k)
    have h1 : ∀ x, heat (d k) (lean l d N k) x = hit l d k (N - k) x *
        heat (d k) (fun y => Real.exp (l k * full l d N (k + 1) y)) x := fun x => by
      rw [lean_heat hl kN, full_step kN, exp_back' sF]
    have h2 : ∀ x, heat (d k) (fun y => q y * lean l d N k y) x = mean l d k (N - k) x *
        heat (d k) (lean l d N k) x := fun x => by
      have e1 : (fun y => q y * lean l d N k y) = fun y => gone l d (k + 1) (N - (k + 1)) y *
          Real.exp (l k * full l d N (k + 1) y) := by
        ext y
        simp only [q, mean, lean]
        rw [← mul_assoc, div_mul_cancel₀ _ (pq (k + 1) (by omega) y).ne']
      have e2 : mean l d k (N - k) x * hit l d k (N - k) x = gone l d k (N - k) x :=
        div_mul_cancel₀ _ (pq k kt.le x).ne'
      rw [e1, h1, ← mul_assoc, e2, gone_step kN, tilt, div_mul_cancel₀ _ (Z x).ne']
    have G0 : ∀ x, 0 < heat (d k) (lean l d N k) x := fun x => by
      rw [h1]; exact mul_pos (pq k kt.le x) (Z x)
    rw [h2] at b
    have b' : heat (d k) (fun y => q (y + η') * lean l d N k y) x ≤
        mean l d k (N - k) (x + η) * heat (d k) (lean l d N k) x := by
      refine le_of_mul_le_mul_right (b.trans (le_of_eq ?_)) (G0 (x + η))
      ring
    have e3 : tilt (l k) (d k) (full l d N (k + 1)) (fun y => (q (y + η') - q y) *
        hit l d (k + 1) (N - (k + 1)) y) x = (heat (d k) (fun y => q (y + η') * lean l d N k y) x -
          heat (d k) (fun y => q y * lean l d N k y) x) /
            heat (d k) (fun y => Real.exp (l k * full l d N (k + 1) y)) x := by
      rw [tilt, ← heat_sub ((ahead (k + 1) (by omega) η').mild.mul (lean_mild hl hd k))
        ((gq (k + 1) (by omega)).mild.mul (lean_mild hl hd k))]
      congr 2; ext y; simp only [lean]; ring
    rw [e3, div_le_iff₀ (Z x), h2, mul_assoc, ← h1]
    linarith

end chain

end GaussianRounds
