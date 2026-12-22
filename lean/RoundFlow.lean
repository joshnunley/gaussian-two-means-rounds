import RoundRecur
import RoundWalk
import Mathlib.MeasureTheory.Group.IntegralConvolution

/-! The backward recursion over several steps, its slopes, and the tilted averages that follow the
optimal motion. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal Topology

noncomputable section

namespace GaussianRounds

variable {l : ℕ → ℝ} {d : ℕ → ℝ≥0} {f s c φ ψ : ℝ → ℝ}

/-- Average of `φ` at the end of `n` steps from `k` along the tilted transitions of the recursion
with end value `f`. -/
def pull (l : ℕ → ℝ) (d : ℕ → ℝ≥0) (f φ : ℝ → ℝ) : ℕ → ℕ → ℝ → ℝ
  | _, 0 => φ
  | k, n + 1 => tilt (l k) (d k) (run l d f (k + 1) n) (pull l d f φ (k + 1) n)

lemma run_succ (k n : ℕ) :
    run l d f k (n + 1) = back (l k) (d k) (run l d f (k + 1) n) := rfl

lemma pull_succ (k n : ℕ) :
    pull l d f φ k (n + 1) = tilt (l k) (d k) (run l d f (k + 1) n) (pull l d f φ (k + 1) n) := rfl

lemma run_add (m n : ℕ) : ∀ k, run l d f k (m + n) = run l d (run l d f (k + m) n) k m := by
  induction m with
  | zero => intro k; simp [run]
  | succ m ih =>
    intro k
    rw [show m + 1 + n = (m + n) + 1 by ring, run_succ, run_succ, ih,
      show k + 1 + m = k + (m + 1) by ring]

lemma pull_add (m n : ℕ) : ∀ k, pull l d f φ k (m + n) =
    pull l d (run l d f (k + m) n) (pull l d f φ (k + m) n) k m := by
  induction m with
  | zero => intro k; simp [pull]
  | succ m ih =>
    intro k
    rw [show m + 1 + n = (m + n) + 1 by ring, pull_succ, pull_succ, ih, run_add,
      show k + 1 + m = k + (m + 1) by ring]

lemma run_nice (hl : ∀ k, 0 ≤ l k) (hd : ∀ k, d k ≠ 0) (h : Nice f s) (n : ℕ) :
    ∀ k, Nice (run l d f k n) (pull l d f s k n) := by
  induction n with
  | zero => exact fun _ => h
  | succ n ih => exact fun k => (back_fine (hl k) (hd k) (ih (k + 1))).toNice

/-- Curvature after `n` steps. -/
def bend (l : ℕ → ℝ) (d : ℕ → ℝ≥0) (f s c : ℝ → ℝ) (k : ℕ) : ℕ → ℝ → ℝ
  | 0 => c
  | n + 1 => fun x => (d k : ℝ)⁻¹ * cov (l k) (d k) (run l d f (k + 1) n) (pull l d f s (k + 1) n)
      (fun y => y) x

lemma run_fine (hl : ∀ k, 0 ≤ l k) (hd : ∀ k, d k ≠ 0) (h : Nice f s) (k n : ℕ) :
    Fine (run l d f k (n + 1)) (pull l d f s k (n + 1)) (bend l d f s c k (n + 1)) :=
  back_fine (hl k) (hd k) (run_nice hl hd h n (k + 1))

lemma run_fine' (hl : ∀ k, 0 ≤ l k) (hd : ∀ k, d k ≠ 0) (h : Fine f s c) (k n : ℕ) :
    Fine (run l d f k n) (pull l d f s k n) (bend l d f s c k n) := by
  cases n with
  | zero => exact h
  | succ n => exact run_fine hl hd h.toNice k n

lemma pull_mild (hl : ∀ k, 0 ≤ l k) (hd : ∀ k, d k ≠ 0) (hf : Short f) {C : ℝ} (hm : Measurable φ)
    (h : ∀ x, |φ x| ≤ C) (n : ℕ) :
    ∀ k, Measurable (pull l d f φ k n) ∧ ∀ x, |pull l d f φ k n x| ≤ C := by
  induction n with
  | zero => exact fun _ => ⟨hm, h⟩
  | succ n ih =>
    intro k
    have h1 : Mild (pull l d f φ (k + 1) n) := .bdd (ih (k + 1)).1 (ih (k + 1)).2
    have h2 := run_short hl d hf n (k + 1)
    exact ⟨(tilt_cont (hd k) h2 h1).measurable, tilt_abs h2 h1 (ih (k + 1)).2⟩

lemma pull_mono (hl : ∀ k, 0 ≤ l k) (hd : ∀ k, d k ≠ 0) (hf : Short f) {C : ℝ}
    (hm : Measurable φ) (h : ∀ x, |φ x| ≤ C) (hm' : Measurable ψ) (h' : ∀ x, |ψ x| ≤ C)
    (hp : ∀ x, φ x ≤ ψ x) (n : ℕ) : ∀ k x, pull l d f φ k n x ≤ pull l d f ψ k n x := by
  induction n with
  | zero => exact fun _ => hp
  | succ n ih =>
    intro k x
    have a := pull_mild hl hd hf hm h n (k + 1)
    have b := pull_mild hl hd hf hm' h' n (k + 1)
    exact tilt_mono (run_short hl d hf n (k + 1)) (.bdd a.1 a.2) (.bdd b.1 b.2) (ih (k + 1)) x

/-- Squares grow along the motion. -/
lemma tilt_sq (hf : Short f) {l : ℝ} {d : ℝ≥0} (h : Mild φ) (x : ℝ) :
    tilt l d f φ x ^ 2 ≤ tilt l d f (fun y => φ y ^ 2) x := by
  set p := tilt l d f φ x with hp
  have a : 0 ≤ tilt l d f (fun y => (φ y - p) ^ 2) x := tilt_nonneg (fun y => sq_nonneg _) x
  have e : (fun y => (φ y - p) ^ 2) = fun y => φ y ^ 2 - (2 * p * φ y - p ^ 2) := by ext y; ring
  rw [e, tilt_sub hf h.sq (((Mild.const _).mul h).sub (Mild.const _)),
    tilt_sub hf ((Mild.const _).mul h) (Mild.const _), tilt_smul, tilt_const hf, ← hp] at a
  nlinarith

/-- **Curvature bound.** Slopes at most `L` over a time `τ` leave curvature of order
`L + τ ^ (-1/2)`, whatever happens later. -/
theorem bend_step (hl : ∀ k, 0 ≤ l k) (hd : ∀ k, d k ≠ 0) (h : Fine f s c) {L r : ℝ} (hr : 0 < r)
    (hL0 : 0 ≤ L) (n : ℕ) : ∀ k, (∀ i, k ≤ i → i < k + n → l i ≤ L) → ∀ x,
      (∑ i ∈ Finset.Ico k (k + n), (d i : ℝ)) *
          (bend l d f s c k n x + L * pull l d f s k n x ^ 2) +
        r / 2 * pull l d f s k n x ^ 2 ≤
      r / 2 + (∑ i ∈ Finset.Ico k (k + n), (d i : ℝ)) * (1 / (2 * r) + L) := by
  induction n with
  | zero =>
    intro k _ x
    have h1 := h.bdd x
    have h2 : s x ^ 2 ≤ 1 := by rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg _) h1
    simp only [add_zero, Finset.Ico_self, Finset.sum_empty, zero_mul, zero_add, pull]
    nlinarith
  | succ n ih =>
    intro k hL x
    have h1 := run_fine' hl hd h (k + 1) n
    have h2 := ih (k + 1) fun i a b => hL i (by omega) (by omega)
    have hs : ∑ i ∈ Finset.Ico k (k + (n + 1)), (d i : ℝ) =
        d k + ∑ i ∈ Finset.Ico (k + 1) (k + 1 + n), (d i : ℝ) := by
      rw [show k + 1 + n = k + (n + 1) by ring]
      exact Finset.sum_eq_sum_Ico_succ_bot (by omega) _
    set τ := ∑ i ∈ Finset.Ico (k + 1) (k + 1 + n), (d i : ℝ)
    have hτ : 0 ≤ τ := Finset.sum_nonneg fun i _ => (d i).2
    have hdk : (0 : ℝ) ≤ d k := (d k).2
    rw [hs]
    set F := run l d f (k + 1) n
    set S := pull l d f s (k + 1) n
    set C := bend l d f s c (k + 1) n
    have e1 : bend l d f s c k (n + 1) x = tilt (l k) (d k) F C x +
        l k * (tilt (l k) (d k) F (fun y => S y ^ 2) x - tilt (l k) (d k) F S x ^ 2) :=
      back_curv (hd k) h1 x
    have e2 : pull l d f s k (n + 1) x = tilt (l k) (d k) F S x := rfl
    rw [e1, e2]
    have a1 := curv_step (hl k) (hd k) h1 hr x
    have a2 := tilt_sq (l := l k) (d := d k) h1.short h1.mild x
    have m1 : Mild fun y => C y + L * S y ^ 2 := h1.mildc.add ((Mild.const _).mul h1.mild.sq)
    have a3 := tilt_mono (l := l k) (d := d k) h1.short
      (((Mild.const τ).mul m1).add ((Mild.const (r / 2)).mul h1.mild.sq))
      (Mild.const _) (fun y => h2 y) x
    rw [tilt_const h1.short, tilt_add h1.short ((Mild.const τ).mul m1)
      ((Mild.const (r / 2)).mul h1.mild.sq), tilt_smul, tilt_smul,
      tilt_add h1.short h1.mildc ((Mild.const _).mul h1.mild.sq), tilt_smul] at a3
    have a4 : tilt (l k) (d k) F (fun y => S y ^ 2) x ≤ 1 :=
      (le_abs_self _).trans (tilt_abs h1.short h1.mild.sq (fun y => by
        rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) (h1.bdd y)) x)
    have hLk := hL k le_rfl (by omega)
    set Q := tilt (l k) (d k) F (fun y => S y ^ 2) x
    set P := tilt (l k) (d k) F S x
    set D := tilt (l k) (d k) F C x
    have b1 : (d k + τ) * (D + l k * (Q - P ^ 2) + L * P ^ 2) ≤ (d k + τ) * (D + L * Q) := by
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      nlinarith [mul_nonneg (sub_nonneg.2 hLk) (sub_nonneg.2 a2)]
    have b2 : d k * (L * Q) ≤ d k * L := by
      refine mul_le_mul_of_nonneg_left ?_ hdk
      exact mul_le_of_le_one_right hL0 a4
    have e3 : (d k + τ) * (1 / (2 * r) + L) = d k / (2 * r) + d k * L + τ * (1 / (2 * r) + L) := by
      ring
    rw [e3]
    nlinarith

/-- Curvature bound in closed form. -/
theorem bend_le (hl : ∀ k, 0 ≤ l k) (hd : ∀ k, d k ≠ 0) (h : Fine f s c) {L : ℝ} (hL0 : 0 ≤ L)
    {k n : ℕ} (hL : ∀ i, k ≤ i → i < k + n → l i ≤ L) {τ : ℝ} (hτ : 0 < τ)
    (e : ∑ i ∈ Finset.Ico k (k + n), (d i : ℝ) = τ) (x : ℝ) :
    bend l d f s c k n x ≤ L + 1 / √τ := by
  have hr := Real.sqrt_pos.2 hτ
  have a := bend_step hl hd h hr hL0 n k hL x
  rw [e] at a
  have e1 : √τ * √τ = τ := Real.mul_self_sqrt hτ.le
  have b : 0 ≤ (τ * L + √τ / 2) * pull l d f s k n x ^ 2 := by positivity
  have c1 : τ * bend l d f s c k n x ≤ τ * (L + 1 / √τ) := by
    have e2 : τ * (L + 1 / √τ) = √τ / 2 + τ * (1 / (2 * √τ) + L) := by
      have : τ / √τ = √τ := by rw [div_eq_iff hr.ne', e1]
      have e3 : τ * (1 / √τ) = √τ := by rw [mul_one_div, this]
      have e4 : τ * (1 / (2 * √τ)) = √τ / 2 := by
        rw [show (1 : ℝ) / (2 * √τ) = 1 / √τ / 2 by field_simp, ← mul_div_assoc, e3]
      rw [mul_add, mul_add, e3, e4]; ring
    rw [e2]; nlinarith
  exact le_of_mul_le_mul_left c1 hτ

/-- One-sided bound for a perturbed end value. -/
theorem run_perturb (hl : ∀ k, 0 ≤ l k) (hd : ∀ k, d k ≠ 0) (hf : Short f) (hψ : Short ψ)
    (hb : ∀ x, |ψ x| ≤ 1) {ε : ℝ} (hε : 0 ≤ ε) (n : ℕ) : ∀ k,
      (∀ i, k ≤ i → i < k + n → l i * ε ≤ 1) → ∀ x,
      run l d (fun y => f y + ε * ψ y) k n x ≤ run l d f k n x + ε * pull l d f ψ k n x +
        ε ^ 2 * ∑ i ∈ Finset.Ico k (k + n), l i := by
  have hg : Short fun y => f y + ε * ψ y := by
    obtain ⟨L, h0, h⟩ := hf
    obtain ⟨L', h0', h'⟩ := hψ
    refine ⟨L + ε * L', by positivity, fun x y => ?_⟩
    have e : f x + ε * ψ x - (f y + ε * ψ y) = (f x - f y) + ε * (ψ x - ψ y) := by ring
    rw [e, add_mul, mul_assoc]
    refine (abs_add_le _ _).trans (add_le_add (h x y) ?_)
    rw [abs_mul, abs_of_nonneg hε]
    exact mul_le_mul_of_nonneg_left (h' x y) hε
  induction n with
  | zero => intro k _ x; simp [run, pull]
  | succ n ih =>
    intro k hk x
    have h1 := ih (k + 1) fun i a b => hk i (by omega) (by omega)
    have h2 := run_short hl d hf n (k + 1)
    have h3 := run_short hl d hg n (k + 1)
    have hP := pull_mild (φ := ψ) hl hd hf hψ.cont.measurable hb n (k + 1)
    have mP : Mild (pull l d f ψ (k + 1) n) := .bdd hP.1 hP.2
    have hs : ∑ i ∈ Finset.Ico k (k + (n + 1)), l i =
        l k + ∑ i ∈ Finset.Ico (k + 1) (k + 1 + n), l i := by
      rw [show k + 1 + n = k + (n + 1) by ring]
      exact Finset.sum_eq_sum_Ico_succ_bot (by omega) _
    rw [hs, run_succ, run_succ, pull_succ]
    set F := run l d f (k + 1) n
    set G := run l d (fun y => f y + ε * ψ y) (k + 1) n
    set P := pull l d f ψ (k + 1) n
    set σ := ∑ i ∈ Finset.Ico (k + 1) (k + 1 + n), l i
    have hlk := hk k le_rfl (by omega)
    unfold back
    split_ifs with h0
    · rw [h0]
      have a := heat_mono (d := d k) h3.mild
        ((h2.mild.add ((Mild.const ε).mul mP)).add (Mild.const (ε ^ 2 * σ))) h1 x
      rw [heat_add (h2.mild.add ((Mild.const ε).mul mP)) (Mild.const _),
        heat_add h2.mild ((Mild.const ε).mul mP), heat_smul, heat_const] at a
      have e : tilt 0 (d k) F P x = heat (d k) P x := by simp [tilt, heat_const]
      rw [e]; linarith
    · have hl' : 0 < l k := lt_of_le_of_ne (hl k) (Ne.symm h0)
      have hp := heat_exp_pos h2 (l k) (d k) x
      have mF := h2.exp (l k)
      have a : heat (d k) (fun y => Real.exp (l k * G y)) x ≤
          Real.exp (l k * (ε ^ 2 * σ)) * (heat (d k) (fun y => Real.exp (l k * F y)) x *
            Real.exp (l k * ε * tilt (l k) (d k) F P x + (l k * ε) ^ 2)) := by
        have b : ∀ y, Real.exp (l k * G y) ≤ Real.exp (l k * (ε ^ 2 * σ)) *
            ((1 + (l k * ε) ^ 2) * Real.exp (l k * F y) +
              l k * ε * (P y * Real.exp (l k * F y))) := fun y => by
          have c1 : l k * G y ≤ l k * (ε ^ 2 * σ) + (l k * F y + l k * ε * P y) := by
            have := mul_le_mul_of_nonneg_left (h1 y) (hl k)
            linarith
          have hu : |l k * ε * P y| ≤ l k * ε := by
            rw [abs_mul, abs_of_nonneg (mul_nonneg (hl k) hε)]
            exact mul_le_of_le_one_right (mul_nonneg (hl k) hε) (hP.2 y)
          have c2 : Real.exp (l k * ε * P y) ≤ 1 + l k * ε * P y + (l k * ε) ^ 2 := by
            have q := Real.abs_exp_sub_one_sub_id_le (x := l k * ε * P y) (hu.trans hlk)
            have q1 : (l k * ε * P y) ^ 2 ≤ (l k * ε) ^ 2 := by
              rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hu 2
            have := (abs_le.1 q).2
            linarith
          refine (Real.exp_le_exp.2 c1).trans ?_
          rw [Real.exp_add, Real.exp_add]
          refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
          calc _ ≤ Real.exp (l k * F y) * (1 + l k * ε * P y + (l k * ε) ^ 2) :=
                mul_le_mul_of_nonneg_left c2 (Real.exp_pos _).le
            _ = _ := by ring
        have m1 := ((Mild.const (1 + (l k * ε) ^ 2)).mul mF)
        have m2 := ((Mild.const (l k * ε)).mul (mP.mul mF))
        have c3 := heat_mono (d := d k) (h3.exp (l k)) ((Mild.const _).mul (m1.add m2)) b x
        rw [heat_smul, heat_add m1 m2, heat_smul, heat_smul] at c3
        refine c3.trans (mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le)
        have c4 : heat (d k) (fun y => P y * Real.exp (l k * F y)) x =
            tilt (l k) (d k) F P x * heat (d k) (fun y => Real.exp (l k * F y)) x := by
          rw [tilt, div_mul_cancel₀ _ hp.ne']
        rw [c4]
        have c5 := Real.add_one_le_exp (l k * ε * tilt (l k) (d k) F P x + (l k * ε) ^ 2)
        calc _ = heat (d k) (fun y => Real.exp (l k * F y)) x *
              (l k * ε * tilt (l k) (d k) F P x + (l k * ε) ^ 2 + 1) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_left c5 hp.le
      have b := Real.log_le_log (heat_exp_pos h3 (l k) (d k) x) a
      rw [Real.log_mul (Real.exp_pos _).ne' (by positivity), Real.log_mul hp.ne'
        (Real.exp_pos _).ne', Real.log_exp, Real.log_exp] at b
      have b' := mul_le_mul_of_nonneg_left b (inv_nonneg.2 (hl k))
      refine b'.trans (le_of_eq ?_)
      field_simp
      ring

/-- Averages of consecutive steps combine. -/
lemma heat_heat {a b : ℝ≥0} (h : Mild φ) (x : ℝ) : heat a (heat b φ) x = heat (a + b) φ x := by
  have hc : (gau a).conv (gau b) = gau (a + b) := by
    simpa using gaussianReal_conv_gaussianReal (m₁ := 0) (m₂ := 0) (v₁ := a) (v₂ := b)
  unfold heat
  rw [← hc, integral_conv]
  · refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    simp only [add_assoc]
  · rw [hc]; exact h.int_shift _ x

lemma exp_back {l : ℝ} (h0 : l ≠ 0) (hf : Short f) (d : ℝ≥0) (x : ℝ) :
    Real.exp (l * back l d f x) = heat d (fun y => Real.exp (l * f y)) x := by
  rw [back, if_neg h0, mul_inv_cancel_left₀ h0, Real.exp_log (heat_exp_pos hf l d x)]

lemma back_back (l : ℝ) (hf : Short f) (a b : ℝ≥0) :
    back l a (back l b f) = back l (a + b) f := by
  ext x
  rcases eq_or_ne l 0 with h0 | h0
  · subst h0
    have e : ∀ b f, back 0 b f = heat b f := fun b f => by ext y; simp [back]
    rw [e, e, e]
    exact heat_heat hf.mild x
  · rw [back, back, if_neg h0, if_neg h0]
    simp only [exp_back h0 hf]
    rw [heat_heat (hf.exp l)]

lemma back_zero (l : ℝ) (f : ℝ → ℝ) : back l 0 f = f := by
  ext x
  have : gau 0 = Measure.dirac 0 := gaussianReal_zero_var 0
  unfold back heat
  split_ifs with h0
  · rw [this]; simp
  · rw [this]; simp [h0]

/-- Equal consecutive steps combine to one step. -/
lemma run_merge (hf : Short f) {a : ℝ} {b : ℝ≥0} (n : ℕ) : ∀ k,
    (∀ i, k ≤ i → i < k + n → l i = a ∧ d i = b) →
    run l d f k n = back a (n * b) f := by
  induction n with
  | zero => intro k _; simp [run, back_zero]
  | succ n ih =>
    intro k hk
    rw [run_succ, ih (k + 1) fun i a b => hk i (by omega) (by omega), (hk k le_rfl (by omega)).1,
      (hk k le_rfl (by omega)).2, back_back _ hf]
    congr 1; push_cast; ring

/-- Splitting every step into `M` equal parts does not change the recursion. -/
theorem run_split (hl : ∀ k, 0 ≤ l k) (hf : Short f) {M : ℕ} (hM : 0 < M) (n : ℕ) : ∀ k,
    run (fun j => l (j / M)) (fun j => d (j / M) / M) f (k * M) (n * M) = run l d f k n := by
  have hl' : ∀ j, 0 ≤ l (j / M) := fun j => hl _
  induction n with
  | zero => intro k; simp [run]
  | succ n ih =>
    intro k
    rw [show (n + 1) * M = M + n * M by ring, run_add, show k * M + M = (k + 1) * M by ring, ih,
      run_succ, run_merge (run_short hl d hf n (k + 1)) (a := l k) (b := d k / M) M]
    · congr 1
      rw [mul_div_cancel₀]; exact_mod_cast hM.ne'
    · intro i a b
      have : i / M = k := by
        rw [Nat.div_eq_iff hM]; constructor
        · linarith
        · have : k * M + M = (k + 1) * M := by ring
          omega
      rw [this]; exact ⟨rfl, rfl⟩

end GaussianRounds

#print axioms GaussianRounds.bend_le
#print axioms GaussianRounds.run_perturb
#print axioms GaussianRounds.run_split
