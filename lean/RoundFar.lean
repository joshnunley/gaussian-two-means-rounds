import RoundSemi
import RoundSkew

/-! Elementary bounds for the averages of the two half lines along the recursion of the absolute value. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal Topology

noncomputable section

namespace GaussianRounds

variable {l : ℕ → ℝ} {d : ℕ → ℝ≥0} {f g φ ψ : ℝ → ℝ}

lemma Short.grow (h : Short f) : Grow f := by
  have m := h.mild.1
  obtain ⟨L, hL, hf⟩ := h
  refine ⟨m, |f 0| + L, by positivity, fun y => (hf.growth y).trans ?_⟩
  have := mul_nonneg (abs_nonneg (f 0)) (abs_nonneg y)
  nlinarith [abs_nonneg y, abs_nonneg (f 0)]

lemma run_lip (hl : ∀ k, 0 ≤ l k) (d : ℕ → ℝ≥0) {L : ℝ} (hf : Lip L f) (n : ℕ) :
    ∀ k, Lip L (run l d f k n) := by
  induction n with
  | zero => exact fun _ => hf
  | succ n ih => exact fun k => back_lip (hl k) (d k) (ih (k + 1))

lemma pull_mono' (hl : ∀ k, 0 ≤ l k) (hd : ∀ k, d k ≠ 0) (hf : Short f) (hφ : Grow φ) (hψ : Grow ψ)
    (h : ∀ y, φ y ≤ ψ y) (n : ℕ) : ∀ k x, pull l d f φ k n x ≤ pull l d f ψ k n x := by
  induction n with
  | zero => exact fun _ => h
  | succ n ih =>
    exact fun k x => tilt_mono (run_short hl d hf n (k + 1))
      (pull_Grow hl hd hf hφ n (k + 1)).mild (pull_Grow hl hd hf hψ n (k + 1)).mild (ih (k + 1)) x

/-- Averages of a change of the end value are at most the change of the recursion. -/
lemma pull_le_gap (hl : ∀ k, 0 ≤ l k) (hd : ∀ k, d k ≠ 0) (hf : Short f) (hg : Short g)
    (hφ : Grow φ) (e : ∀ y, φ y ≤ g y - f y) (n : ℕ) : ∀ k x,
      pull l d f φ k n x ≤ run l d g k n x - run l d f k n x := by
  induction n with
  | zero => exact fun _ => e
  | succ n ih =>
    intro k x
    have h1 := run_short hl d hf n (k + 1)
    have h2 := run_short hl d hg n (k + 1)
    exact (tilt_mono h1 (pull_Grow hl hd hf hφ n (k + 1)).mild (h2.mild.sub h1.mild) (ih (k + 1)) x).trans
      (tilt_le_gap h1 h2 (hl k) (d k) x)

/-- The recursion lies little above the free average. -/
lemma run_le_free (hl : ∀ k, 0 ≤ l k) (hd : ∀ k, d k ≠ 0) (hf : Lip 1 f) (n : ℕ) : ∀ k x,
    run l d f k n x ≤ heat (∑ i ∈ Finset.Ico k (k + n), d i) f x +
      ∑ i ∈ Finset.Ico k (k + n), l i * d i := by
  induction n with
  | zero => intro k x; simp [run, heat_none]
  | succ n ih =>
    intro k x
    have h1 := run_lip hl d hf n (k + 1)
    have cut : ∀ {α : Type} [AddCommMonoid α] (F : ℕ → α), ∑ i ∈ Finset.Ico k (k + (n + 1)), F i =
        F k + ∑ i ∈ Finset.Ico (k + 1) (k + 1 + n), F i := fun F => by
      rw [show k + 1 + n = k + (n + 1) by ring]
      exact Finset.sum_eq_sum_Ico_succ_bot (by omega) _
    rw [cut, cut, run_succ, ← heat_heat hf.short.mild]
    have a := back_le_heat (hd k) h1 (hl k) x
    have m : Mild (heat (∑ i ∈ Finset.Ico (k + 1) (k + 1 + n), d i) f) :=
      (heat_lip hf _).short.mild
    have b := heat_mono (d := d k) h1.short.mild (m.add (Mild.const _)) (ih (k + 1)) x
    rw [heat_add m (Mild.const _), heat_const] at b
    linarith

lemma heat_abs {τ : ℝ≥0} (hτ : τ ≤ 1) (x : ℝ) : heat τ (fun y => |y|) x ≤ |x| + 1 := by
  have v : ∫ z, z ^ 2 ∂(gau τ) = τ := by
    have := variance_id_gaussianReal (μ := 0) (v := τ)
    rw [variance_eq_integral (by fun_prop)] at this
    simpa using this
  have sq : Integrable (fun z : ℝ => z ^ 2) (gau τ) := Mild.id.sq.int τ
  have a : heat τ (fun y => |y|) x ≤ ∫ z, (|x| + (1 + z ^ 2) / 2) ∂(gau τ) := by
    refine integral_mono (lip_abs.short.mild.int_shift τ x)
      ((integrable_const _).add (((integrable_const _).add sq).div_const 2)) fun z => ?_
    have h1 := abs_add_le x z
    have h2 : |z| ≤ (1 + z ^ 2) / 2 := by nlinarith [sq_nonneg (|z| - 1), sq_abs z]
    simp only; linarith
  refine a.trans ?_
  have h1 : Integrable (fun z : ℝ => (1 + z ^ 2) / 2) (gau τ) :=
    ((integrable_const _).add sq).div_const 2
  rw [integral_add (integrable_const _) h1, integral_div, integral_add (integrable_const _) sq, v]
  have : (τ : ℝ) ≤ 1 := by exact_mod_cast hτ
  simp; linarith

/-- Positive part and its indicator. -/
def plus (y : ℝ) : ℝ := max y 0
def side (y : ℝ) : ℝ := if 0 < y then 1 else 0

lemma side_mem (y : ℝ) : 0 ≤ side y ∧ side y ≤ 1 := by unfold side; split_ifs <;> simp

lemma side_grow : Grow side :=
  .bdd (Measurable.ite measurableSet_Ioi measurable_const measurable_const) (C := 1) fun y => by
    rw [abs_of_nonneg (side_mem y).1]; exact (side_mem y).2

lemma plus_grow : Grow plus := ⟨by unfold plus; fun_prop, 1, zero_le_one, fun y => by
  unfold plus
  rw [abs_of_nonneg (le_max_right _ _), one_mul]
  exact max_le (by linarith [le_abs_self y]) (by positivity)⟩

lemma one_grow : Grow fun _ : ℝ => (1 : ℝ) := .bdd measurable_const (C := 1) fun y => by simp

lemma plus_side (y z : ℝ) (h : y ≤ z) : plus y * side z ≤ plus z * side y := by
  unfold plus side
  rcases le_or_gt y 0 with h1 | h1
  · rw [max_eq_right h1, if_neg (not_lt.2 h1)]; simp
  · rw [if_pos (h1.trans_le h), if_pos h1, mul_one, mul_one]
    exact max_le_max h le_rfl

variable {n k : ℕ}

/-- Probability of ending on the positive side. -/
def hit (l : ℕ → ℝ) (d : ℕ → ℝ≥0) (k n : ℕ) : ℝ → ℝ := pull l d (fun y => |y|) side k n
/-- Average end on the positive side. -/
def gone (l : ℕ → ℝ) (d : ℕ → ℝ≥0) (k n : ℕ) : ℝ → ℝ := pull l d (fun y => |y|) plus k n

section facts
variable (hl : ∀ k, 0 ≤ l k) (hd : ∀ k, d k ≠ 0)
include hl hd

lemma hit_grow (k n : ℕ) : Grow (hit l d k n) := pull_Grow hl hd lip_abs.short side_grow n k
lemma gone_grow (k n : ℕ) : Grow (gone l d k n) := pull_Grow hl hd lip_abs.short plus_grow n k

lemma hit_mem (k n : ℕ) (x : ℝ) : 0 ≤ hit l d k n x ∧ hit l d k n x ≤ 1 := by
  have z : Grow fun _ : ℝ => (0 : ℝ) := .bdd measurable_const (C := 0) fun y => by simp
  have a := pull_mono' hl hd lip_abs.short z side_grow (fun y => (side_mem y).1) n k x
  have b := pull_mono' hl hd lip_abs.short side_grow one_grow (fun y => (side_mem y).2) n k x
  rw [pull_const hl lip_abs.short] at a b
  exact ⟨a, b⟩

lemma gone_nonneg (k n : ℕ) (x : ℝ) : 0 ≤ gone l d k n x := by
  have z : Grow fun _ : ℝ => (0 : ℝ) := .bdd measurable_const (C := 0) fun y => by simp
  have a := pull_mono' hl hd lip_abs.short z plus_grow (fun y => le_max_right _ _) n k x
  rwa [pull_const hl lip_abs.short] at a

lemma hit_mono (k n : ℕ) : Monotone (hit l d k n) := fun x y hxy => by
  have a := pull_order hl hd lip_abs.short side_grow one_grow (fun y z hyz => by
    unfold side; split_ifs with h1 h2 h2 <;> linarith) n k x y hxy
  rw [pull_const hl lip_abs.short] at a
  unfold hit; linarith

lemma hit_flip (k n : ℕ) (x : ℝ) : hit l d k (n + 1) x + hit l d k (n + 1) (-x) = 1 := by
  have he : ∀ x : ℝ, |(-x)| = |x| := abs_neg
  have go : Grow fun y : ℝ => if y = 0 then (1 : ℝ) else 0 := .bdd (Measurable.ite
    (measurableSet_singleton 0) measurable_const measurable_const) (C := 1) fun y => by
      split_ifs <;> simp
  have gq : Grow fun y => side (-y) := .bdd (side_grow.1.comp measurable_neg) (C := 1) fun y => by
    rw [abs_of_nonneg (side_mem _).1]; exact (side_mem _).2
  have fl : hit l d k (n + 1) (-x) = pull l d (fun y => |y|) (fun y => side (-y)) k (n + 1) x :=
    pull_flip he (n + 1) k x
  have a := pull_comb hl hd lip_abs.short side_grow gq 1 1 (n + 1) k x
  have b := pull_comb hl hd lip_abs.short one_grow go 1 (-1) (n + 1) k x
  have e : (fun y => 1 * side y + 1 * side (-y)) =
      fun y => 1 * (1 : ℝ) + -1 * (if y = 0 then (1 : ℝ) else 0) := by
    ext y; simp only [side]
    rcases lt_trichotomy y 0 with h | h | h
    · simp [h, h.not_gt, h.ne]
    · simp [h]
    · simp [h, h.not_gt, h.ne']
  rw [e, b, pull_const hl lip_abs.short, pull_point hd] at a
  rw [fl]; unfold hit; linarith

lemma hit_half (k n : ℕ) {x : ℝ} (hx : 0 ≤ x) : 1 / 2 ≤ hit l d k (n + 1) x := by
  have a := hit_flip hl hd k n x
  have b := hit_mono hl hd k (n + 1) (by linarith : -x ≤ x)
  linarith

variable {B : ℝ} (hs : ∑ i ∈ Finset.Ico k (k + n), d i ≤ 1)
  (hB : ∑ i ∈ Finset.Ico k (k + n), l i * d i ≤ B)
include hs hB

lemma run_abs_le (x : ℝ) : run l d (fun y => |y|) k n x ≤ |x| + 1 + B :=
  (run_le_free hl hd lip_abs n k x).trans (add_le_add (heat_abs hs x) hB)

lemma gone_le (x : ℝ) : gone l d k n x ≤ |x| + 2 + 4 * B := by
  have h2 : Short fun y : ℝ => 2 * |y| := ⟨2, by norm_num, fun x y => by
    rw [← mul_sub, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    exact mul_le_mul_of_nonneg_left (abs_abs_sub_abs_le_abs_sub x y) (by norm_num)⟩
  have a := pull_le_gap hl hd lip_abs.short h2 plus_grow (fun y => by
    unfold plus; exact max_le (by linarith [le_abs_self y]) (by linarith [abs_nonneg y])) n k x
  rw [(run_scale (l := l) (d := d) two_ne_zero (fun y => |y|) side n k).1] at a
  have hs2 : ∑ i ∈ Finset.Ico k (k + n), l i * 2 * d i ≤ 2 * B := by
    have : ∑ i ∈ Finset.Ico k (k + n), l i * 2 * d i = 2 * ∑ i ∈ Finset.Ico k (k + n), l i * d i := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
    rw [this]; linarith
  have b := run_abs_le (l := fun i => l i * 2) (fun i => by have := hl i; positivity) hd hs hs2 x
  have c := skew_le_run (d := d) hl 0 n k x
  rw [skew_zero] at c
  unfold gone
  simp only at a c
  linarith

lemma le_gone {x : ℝ} (hx : 0 ≤ x) : x - 1 - B ≤ gone l d k n x := by
  have g1 : Lip 1 fun y : ℝ => max (-y) 0 := fun x y => by
    rw [one_mul]
    refine (abs_max_sub_max_le_abs _ _ _).trans ?_
    rw [neg_sub_neg, abs_sub_comm]
  have gn : Grow fun y => -1 * plus y + 0 * plus y := by
    have e : (fun y => -1 * plus y + 0 * plus y) = fun y => -plus y := by ext y; ring
    rw [e]
    obtain ⟨m, C, h0, h⟩ := plus_grow
    exact ⟨m.neg, C, h0, fun y => by rw [abs_neg]; exact h y⟩
  have a := pull_le_gap hl hd lip_abs.short g1.short gn (fun y => by
    unfold plus
    rcases le_total 0 y with h | h
    · rw [max_eq_left h, max_eq_right (by linarith), abs_of_nonneg h]; linarith
    · rw [max_eq_right h, max_eq_left (by linarith), abs_of_nonpos h]; linarith) n k x
  rw [pull_comb hl hd lip_abs.short plus_grow plus_grow] at a
  have b := run_le_free hl hd g1 n k x
  have c := skew_le_run (d := d) hl 0 n k x
  rw [skew_zero] at c
  have e : heat (∑ i ∈ Finset.Ico k (k + n), d i) (fun y => max (-y) 0) x ≤ 1 := by
    have e1 := heat_abs hs 0
    rw [abs_zero, zero_add] at e1
    refine le_trans ?_ e1
    refine integral_mono (g1.short.mild.int_shift _ x) (lip_abs.short.mild.int_shift _ 0) fun z => ?_
    simp only [zero_add]
    exact max_le (by linarith [neg_abs_le z]) (abs_nonneg z)
  simp only [abs_of_nonneg hx] at c
  unfold gone
  linarith

end facts

end GaussianRounds
