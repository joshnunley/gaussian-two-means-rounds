import RoundArch

/-! Gaussian averages preserve the second and third order inequalities, by the maximum principle. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal Topology

noncomputable section

namespace GaussianRounds

/-- Functions `b n`, each the derivative in position of the previous one, that move in time as
derivatives of a solution of `u_t = u_xx / 2 + u u_x`. -/
structure Drift (b : ℕ → ℝ → ℝ → ℝ) : Prop where
  dx : ∀ n ≤ 5, ∀ t x, HasDerivAt (b n t) (b (n + 1) t x) x
  d1 : ∀ t, 0 < t → ∀ x, HasDerivAt (fun t => b 1 t x)
    (1 / 2 * b 3 t x + b 1 t x ^ 2 + b 0 t x * b 2 t x) t
  d2 : ∀ t, 0 < t → ∀ x, HasDerivAt (fun t => b 2 t x)
    (1 / 2 * b 4 t x + 3 * b 1 t x * b 2 t x + b 0 t x * b 3 t x) t
  d3 : ∀ t, 0 < t → ∀ x, HasDerivAt (fun t => b 3 t x) (1 / 2 * b 5 t x + 3 * b 2 t x ^ 2 +
    4 * b 1 t x * b 3 t x + b 0 t x * b 4 t x) t
  d4 : ∀ t, 0 < t → ∀ x, HasDerivAt (fun t => b 4 t x) (1 / 2 * b 6 t x +
    10 * b 2 t x * b 3 t x + 5 * b 1 t x * b 4 t x + b 0 t x * b 5 t x) t
  cont : ∀ n, Continuous fun q : ℝ × ℝ => b n q.1 q.2
  bdd : ∀ n, ∃ C, 0 ≤ C ∧ ∀ t x, |b n t x| ≤ C
  pos : ∀ t x, 0 < b 1 t x
  odd : ∀ t, b 2 t 0 = 0 ∧ b 4 t 0 = 0

variable {b : ℕ → ℝ → ℝ → ℝ} {T : ℝ}

lemma growth_exp (k L t : ℝ) : HasDerivAt (fun t => k * Real.exp (L * t)) (L * (k * Real.exp (L * t))) t := by
  have h1 : HasDerivAt (fun t : ℝ => L * t) L t := by
    have := (hasDerivAt_id t).const_mul L
    rwa [mul_one] at this
  refine (h1.exp.const_mul k).congr_deriv ?_
  ring

/-- A bound for the third derivative by the second one persists. -/
lemma drift_lean (h : Drift b) (σ : ℝ) {k : ℝ} (hk : 0 ≤ k)
    (h0 : ∀ x, σ * b 2 0 x ≤ k * b 1 0 x) :
    ∃ k', 0 ≤ k' ∧ ∀ t ∈ Icc 0 T, ∀ x, σ * b 2 t x ≤ k' * b 1 t x := by
  obtain ⟨C0, c0, hC0⟩ := h.bdd 0
  obtain ⟨C1, c1, hC1⟩ := h.bdd 1
  obtain ⟨C2, c2, hC2⟩ := h.bdd 2
  set L := 2 * C1
  have L0 : 0 ≤ L := by positivity
  set κ : ℝ → ℝ := fun t => k * Real.exp (L * t)
  have κ0 : ∀ t, 0 ≤ κ t := fun t => by positivity
  have dκ : ∀ t, HasDerivAt κ (L * κ t) t := growth_exp k L
  have cκ : Continuous κ := by fun_prop
  have key := top_principle (T := T) (B := C0) (K := 3 * C1) (A := |σ| * C2) isClosed_univ
    (f := fun t x => σ * b 2 t x - κ t * b 1 t x)
    (ft := fun t x => σ * (1 / 2 * b 4 t x + 3 * b 1 t x * b 2 t x + b 0 t x * b 3 t x) -
      (L * κ t * b 1 t x + κ t * (1 / 2 * b 3 t x + b 1 t x ^ 2 + b 0 t x * b 2 t x)))
    (fx := fun t x => σ * b 3 t x - κ t * b 2 t x) (fxx := fun t x => σ * b 4 t x - κ t * b 3 t x)
    (b := b 0) c0 (by positivity)
    ((((h.cont 2).const_mul σ).sub ((cκ.comp continuous_fst).mul (h.cont 1))).continuousOn)
    (fun x _ => by simpa [κ] using h0 x)
    (fun t _ x _ => by
      have h1 : σ * b 2 t x ≤ |σ| * C2 := (le_abs_self _).trans (by
        rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hC2 t x) (abs_nonneg _))
      have h2 := mul_nonneg (κ0 t) (h.pos t x).le
      linarith)
    (fun t ht x _ hf => ⟨univ_mem, ((h.d2 t ht.1 x).const_mul σ).sub ((dκ t).mul (h.d1 t ht.1 x)),
      fun y => ((h.dx 2 (by norm_num) t y).const_mul σ).sub ((h.dx 1 (by norm_num) t y).const_mul _),
      ((h.dx 3 (by norm_num) t x).const_mul σ).sub ((h.dx 2 (by norm_num) t x).const_mul _),
      hC0 t x, by
        have hb := h.pos t x
        have hb1 := (le_abs_self _).trans (hC1 t x)
        have a1 : 0 ≤ (C1 - b 1 t x) * (σ * b 2 t x - κ t * b 1 t x) :=
          mul_nonneg (by linarith) hf.le
        have a2 : 0 ≤ (C1 - b 1 t x) * (κ t * b 1 t x) :=
          mul_nonneg (by linarith) (mul_nonneg (κ0 t) hb.le)
        simp only [L]
        nlinarith⟩)
  refine ⟨k * Real.exp (L * T), by positivity, fun t ht x => ?_⟩
  have h1 := key t ht x (mem_univ x)
  have h2 : κ t ≤ k * Real.exp (L * T) :=
    mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left ht.2 L0)) hk
  have h3 := mul_le_mul_of_nonneg_right h2 (h.pos t x).le
  linarith

/-- A one sided bound for the fourth derivative by the second one persists. -/
lemma drift_dip (h : Drift b) {k k1 : ℝ} (hk : 0 ≤ k)
    (h1 : ∀ t ∈ Icc 0 T, ∀ x, |b 2 t x| ≤ k1 * b 1 t x) (h0 : ∀ x, b 3 0 x ≤ k * b 1 0 x) :
    ∃ k', 0 ≤ k' ∧ ∀ t ∈ Icc 0 T, ∀ x, b 3 t x ≤ k' * b 1 t x := by
  obtain ⟨C0, c0, hC0⟩ := h.bdd 0
  obtain ⟨C1, c1, hC1⟩ := h.bdd 1
  obtain ⟨C3, c3, hC3⟩ := h.bdd 3
  set L := 3 * C1 + 3 * k1 ^ 2 * C1
  have L0 : 0 ≤ L := by positivity
  set κ : ℝ → ℝ := fun t => (k + 1) * Real.exp (L * t)
  have κ0 : ∀ t, 0 ≤ κ t := fun t => by positivity
  have dκ : ∀ t, HasDerivAt κ (L * κ t) t := growth_exp (k + 1) L
  have cκ : Continuous κ := by fun_prop
  have κ1 : ∀ t, 0 ≤ t → 1 ≤ κ t := fun t ht => by
    have := Real.one_le_exp (mul_nonneg L0 ht)
    simp only [κ]; nlinarith
  have key := top_principle (T := T) (B := C0) (K := 4 * C1) (A := C3) isClosed_univ
    (f := fun t x => b 3 t x - κ t * b 1 t x)
    (ft := fun t x => (1 / 2 * b 5 t x + 3 * b 2 t x ^ 2 + 4 * b 1 t x * b 3 t x +
      b 0 t x * b 4 t x) -
      (L * κ t * b 1 t x + κ t * (1 / 2 * b 3 t x + b 1 t x ^ 2 + b 0 t x * b 2 t x)))
    (fx := fun t x => b 4 t x - κ t * b 2 t x) (fxx := fun t x => b 5 t x - κ t * b 3 t x)
    (b := b 0) c0 (by positivity)
    (((h.cont 3).sub ((cκ.comp continuous_fst).mul (h.cont 1))).continuousOn)
    (fun x _ => by
      have := h0 x
      have := h.pos 0 x
      simp only [κ, mul_zero, Real.exp_zero, mul_one]
      linarith)
    (fun t _ x _ => by
      have h1 := (le_abs_self _).trans (hC3 t x)
      have h2 := mul_nonneg (κ0 t) (h.pos t x).le
      linarith)
    (fun t ht x _ hf => ⟨univ_mem, (h.d3 t ht.1 x).sub ((dκ t).mul (h.d1 t ht.1 x)),
      fun y => (h.dx 3 (by norm_num) t y).sub ((h.dx 1 (by norm_num) t y).const_mul _),
      (h.dx 4 (by norm_num) t x).sub ((h.dx 2 (by norm_num) t x).const_mul _),
      hC0 t x, by
        have hb := h.pos t x
        have hb1 := (le_abs_self _).trans (hC1 t x)
        have a1 : 0 ≤ (C1 - b 1 t x) * (b 3 t x - κ t * b 1 t x) :=
          mul_nonneg (by linarith) hf.le
        have a2 : 0 ≤ (C1 - b 1 t x) * (κ t * b 1 t x) :=
          mul_nonneg (by linarith) (mul_nonneg (κ0 t) hb.le)
        have a3 : b 2 t x ^ 2 ≤ k1 ^ 2 * C1 * (κ t * b 1 t x) := by
          have e1 := h1 t ⟨ht.1.le, ht.2⟩ x
          have e2 : b 2 t x ^ 2 ≤ (k1 * b 1 t x) ^ 2 := by
            rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) e1 2
          have e3 : (k1 * b 1 t x) ^ 2 ≤ k1 ^ 2 * (C1 * b 1 t x) := by
            rw [mul_pow, sq (b 1 t x)]
            exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hb1 hb.le) (sq_nonneg _)
          have e4 : b 1 t x ≤ κ t * b 1 t x := le_mul_of_one_le_left hb.le (κ1 t ht.1.le)
          have e5 := mul_le_mul_of_nonneg_left e4 (by positivity : 0 ≤ k1 ^ 2 * C1)
          nlinarith
        simp only [L]
        nlinarith⟩)
  refine ⟨(k + 1) * Real.exp (L * T), by positivity, fun t ht x => ?_⟩
  have h1 := key t ht x (mem_univ x)
  have h2 : κ t ≤ (k + 1) * Real.exp (L * T) :=
    mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left ht.2 L0)) (by linarith)
  have h3 := mul_le_mul_of_nonneg_right h2 (h.pos t x).le
  linarith

section quotients
variable {B1 B2 B3 B4 B5 : ℝ → ℝ} {a1 a2 a3 a4 a5 s : ℝ}

lemma conv_d (h1 : HasDerivAt B1 a1 s) (h2 : HasDerivAt B2 a2 s) (h3 : HasDerivAt B3 a3 s)
    (n0 : B1 s ≠ 0) :
    HasDerivAt (fun s => 1 / 2 * B3 s - 1 / 2 * (B2 s ^ 2 / B1 s) + B1 s ^ 2)
      (1 / 2 * a3 - B2 s * a2 / B1 s + 1 / 2 * B2 s ^ 2 * a1 / B1 s ^ 2 + 2 * B1 s * a1) s := by
  have q := (h2.pow 2).div h1 n0
  refine (((h3.const_mul (1 / 2)).sub (q.const_mul (1 / 2))).add (h1.pow 2)).congr_deriv ?_
  simp; field_simp; ring

lemma conv_d2 (h1 : HasDerivAt B1 (B2 s) s) (h2 : HasDerivAt B2 (B3 s) s) (h3 : HasDerivAt B3 (B4 s) s)
    (h4 : HasDerivAt B4 a4 s) (n0 : B1 s ≠ 0) :
    HasDerivAt (fun s => 1 / 2 * B4 s - B2 s * B3 s / B1 s + 1 / 2 * B2 s ^ 2 * B2 s / B1 s ^ 2 +
      2 * B1 s * B2 s) (1 / 2 * a4 - (B3 s ^ 2 + B2 s * B4 s) / B1 s + B2 s ^ 2 * B3 s / B1 s ^ 2 +
        3 / 2 * B2 s ^ 2 * B3 s / B1 s ^ 2 - B2 s ^ 4 / B1 s ^ 3 + 2 * B2 s ^ 2 + 2 * B1 s * B3 s) s := by
  have q1 := (h2.mul h3).div h1 n0
  have q2 := (((h2.pow 2).const_mul (1 / 2)).mul h2).div (h1.pow 2) (pow_ne_zero 2 n0)
  refine ((((h4.const_mul (1 / 2)).sub q1).add q2).add ((h1.const_mul 2).mul h2)).congr_deriv ?_
  simp; field_simp; ring

lemma drop_d (h1 : HasDerivAt B1 a1 s) (h2 : HasDerivAt B2 a2 s) (h3 : HasDerivAt B3 a3 s)
    (h4 : HasDerivAt B4 a4 s) (n0 : B1 s ≠ 0) :
    HasDerivAt (fun s => -(1 / 2) * B4 s + 5 / 4 * (B2 s * B3 s / B1 s) -
      3 / 4 * (B2 s ^ 3 / B1 s ^ 2) - 3 / 2 * (B1 s * B2 s))
      (-(1 / 2) * a4 + 5 / 4 * ((a2 * B3 s + B2 s * a3) / B1 s - B2 s * B3 s * a1 / B1 s ^ 2) -
        3 / 4 * (3 * B2 s ^ 2 * a2 / B1 s ^ 2 - 2 * B2 s ^ 3 * a1 / B1 s ^ 3) -
        3 / 2 * (a1 * B2 s + B1 s * a2)) s := by
  have q1 := ((h2.mul h3).div h1 n0).const_mul (5 / 4)
  have q2 := ((h2.pow 3).div (h1.pow 2) (pow_ne_zero 2 n0)).const_mul (3 / 4)
  refine (((((h4.const_mul (-(1 / 2))).add q1).sub q2)).sub
    ((h1.mul h2).const_mul (3 / 2))).congr_deriv ?_
  simp; field_simp

lemma drop_d2 (h1 : HasDerivAt B1 (B2 s) s) (h2 : HasDerivAt B2 (B3 s) s)
    (h3 : HasDerivAt B3 (B4 s) s) (h4 : HasDerivAt B4 (B5 s) s) (h5 : HasDerivAt B5 a5 s)
    (n0 : B1 s ≠ 0) :
    HasDerivAt (fun s => -(1 / 2) * B5 s + 5 / 4 * ((B3 s * B3 s + B2 s * B4 s) / B1 s -
        B2 s * B3 s * B2 s / B1 s ^ 2) -
        3 / 4 * (3 * B2 s ^ 2 * B3 s / B1 s ^ 2 - 2 * B2 s ^ 3 * B2 s / B1 s ^ 3) -
        3 / 2 * (B2 s * B2 s + B1 s * B3 s))
      (-(1 / 2) * a5 + 5 / 4 * (3 * B3 s * B4 s / B1 s + B2 s * B5 s / B1 s -
        3 * B2 s * B3 s ^ 2 / B1 s ^ 2 - 2 * B2 s ^ 2 * B4 s / B1 s ^ 2 +
          2 * B2 s ^ 3 * B3 s / B1 s ^ 3) -
        3 / 4 * (6 * B2 s * B3 s ^ 2 / B1 s ^ 2 + 3 * B2 s ^ 2 * B4 s / B1 s ^ 2 -
          14 * B2 s ^ 3 * B3 s / B1 s ^ 3 + 6 * B2 s ^ 5 / B1 s ^ 4) -
        3 / 2 * (3 * B2 s * B3 s + B1 s * B4 s)) s := by
  have q1 := ((h3.mul h3).add (h2.mul h4)).div h1 n0
  have q2 := ((h2.mul h3).mul h2).div (h1.pow 2) (pow_ne_zero 2 n0)
  have q3 := (((h2.pow 2).const_mul 3).mul h3).div (h1.pow 2) (pow_ne_zero 2 n0)
  have q4 := (((h2.pow 3).const_mul 2).mul h2).div (h1.pow 3) (pow_ne_zero 3 n0)
  refine ((((h5.const_mul (-(1 / 2))).add ((q1.sub q2).const_mul (5 / 4))).sub
    ((q3.sub q4).const_mul (3 / 4))).sub
      (((h2.mul h2).add (h1.mul h3)).const_mul (3 / 2))).congr_deriv ?_
  simp; field_simp; ring

end quotients

/-- The value `- v'' U`, which has to stay nonpositive. -/
def sagf (b1 b2 b3 : ℝ) : ℝ := 1 / 2 * b3 - 1 / 2 * (b2 ^ 2 / b1) + b1 ^ 2

/-- The value `v'' (U' - z U)`, which has to stay nonpositive on the right. -/
def dropf (b1 b2 b3 b4 : ℝ) : ℝ :=
  -(1 / 2) * b4 + 5 / 4 * (b2 * b3 / b1) - 3 / 4 * (b2 ^ 3 / b1 ^ 2) - 3 / 2 * (b1 * b2)

lemma drift_conv (h : Drift b) {k : ℝ} (hk : 0 ≤ k)
    (h1 : ∀ t ∈ Icc 0 T, ∀ x, b 3 t x ≤ k * b 1 t x)
    (h0 : ∀ x, sagf (b 1 0 x) (b 2 0 x) (b 3 0 x) ≤ 0) :
    ∀ t ∈ Icc 0 T, ∀ x, sagf (b 1 t x) (b 2 t x) (b 3 t x) ≤ 0 := by
  obtain ⟨C0, c0, hC0⟩ := h.bdd 0
  obtain ⟨C1, c1, hC1⟩ := h.bdd 1
  obtain ⟨C3, c3, hC3⟩ := h.bdd 3
  have key := top_principle (T := T) (B := C0) (K := k + 2 * C1) (A := 1 / 2 * C3 + C1 ^ 2)
    isClosed_univ (f := fun t x => sagf (b 1 t x) (b 2 t x) (b 3 t x))
    (ft := fun t x => 1 / 2 * (1 / 2 * b 5 t x + 3 * b 2 t x ^ 2 + 4 * b 1 t x * b 3 t x +
      b 0 t x * b 4 t x) - b 2 t x * (1 / 2 * b 4 t x + 3 * b 1 t x * b 2 t x +
      b 0 t x * b 3 t x) / b 1 t x + 1 / 2 * b 2 t x ^ 2 * (1 / 2 * b 3 t x + b 1 t x ^ 2 +
      b 0 t x * b 2 t x) / b 1 t x ^ 2 + 2 * b 1 t x * (1 / 2 * b 3 t x + b 1 t x ^ 2 +
      b 0 t x * b 2 t x))
    (fx := fun t x => 1 / 2 * b 4 t x - b 2 t x * b 3 t x / b 1 t x +
      1 / 2 * b 2 t x ^ 2 * b 2 t x / b 1 t x ^ 2 + 2 * b 1 t x * b 2 t x)
    (fxx := fun t x => 1 / 2 * b 5 t x - (b 3 t x ^ 2 + b 2 t x * b 4 t x) / b 1 t x +
      b 2 t x ^ 2 * b 3 t x / b 1 t x ^ 2 + 3 / 2 * b 2 t x ^ 2 * b 3 t x / b 1 t x ^ 2 -
      b 2 t x ^ 4 / b 1 t x ^ 3 + 2 * b 2 t x ^ 2 + 2 * b 1 t x * b 3 t x)
    (b := b 0) c0 (by positivity) ?_ (fun x _ => h0 x) (fun t _ x _ => ?_)
    (fun t ht x _ hf => ⟨univ_mem, conv_d (h.d1 t ht.1 x) (h.d2 t ht.1 x) (h.d3 t ht.1 x)
        (h.pos t x).ne',
      fun y => conv_d (h.dx 1 (by norm_num) t y) (h.dx 2 (by norm_num) t y)
        (h.dx 3 (by norm_num) t y) (h.pos t y).ne',
      conv_d2 (h.dx 1 (by norm_num) t x) (h.dx 2 (by norm_num) t x) (h.dx 3 (by norm_num) t x)
        (h.dx 4 (by norm_num) t x) (h.pos t x).ne', hC0 t x, ?_⟩)
  · exact fun t ht x => key t ht x (mem_univ x)
  · refine Continuous.continuousOn ?_
    exact (((h.cont 3).const_mul _).sub ((((h.cont 2).pow 2).div (h.cont 1)
      fun q => (h.pos q.1 q.2).ne').const_mul _)).add ((h.cont 1).pow 2)
  · have hb := h.pos t x
    have a1 := (le_abs_self _).trans (hC1 t x)
    have a3 := (le_abs_self _).trans (hC3 t x)
    have a2 : 0 ≤ b 2 t x ^ 2 / b 1 t x := by positivity
    have a4 : b 1 t x ^ 2 ≤ C1 ^ 2 := pow_le_pow_left₀ hb.le a1 2
    simp only [sagf]; linarith
  · have hb := h.pos t x
    have hb1 := (le_abs_self _).trans (hC1 t x)
    have hb3 := h1 t ⟨ht.1.le, ht.2⟩ x
    set f := sagf (b 1 t x) (b 2 t x) (b 3 t x) with hfd
    have f1 : f ≤ (1 / 2 * k + C1) * b 1 t x := by
      have a2 : 0 ≤ b 2 t x ^ 2 / b 1 t x := by positivity
      have a4 : b 1 t x ^ 2 ≤ C1 * b 1 t x := by
        rw [sq]; exact mul_le_mul_of_nonneg_right hb1 hb.le
      simp only [hfd, sagf]; linarith
    have f2 : 2 * f ^ 2 / b 1 t x ≤ (k + 2 * C1) * f := by
      rw [div_le_iff₀ hb]
      nlinarith [mul_le_mul_of_nonneg_left f1 hf.le]
    refine le_of_eq_of_le ?_ (add_le_add_right f2 _)
    have hn := hb.ne'
    simp only [hfd, sagf]
    field_simp
    ring

/-- The third derivative is nonpositive on the right. -/
lemma right_neg {v1 v2 v3 : ℝ → ℝ} (d1 : ∀ x, HasDerivAt v1 (v2 x) x) (d2 : ∀ x, HasDerivAt v2 (v3 x) x)
    (pos : ∀ x, 0 < v1 x) (z : v2 0 = 0) (c : ∀ x, sagf (v1 x) (v2 x) (v3 x) ≤ 0) {x : ℝ}
    (hx : 0 ≤ x) : v2 x ≤ 0 := by
  have d : ∀ x, HasDerivAt (fun x => v2 x / v1 x) ((v3 x * v1 x - v2 x * v2 x) / v1 x ^ 2) x :=
    fun x => (d2 x).div (d1 x) (pos x).ne'
  have anti : Antitone fun x => v2 x / v1 x := by
    refine antitone_of_deriv_nonpos (fun x => (d x).differentiableAt) fun x => ?_
    rw [(d x).deriv]
    have p := pos x
    refine div_nonpos_of_nonpos_of_nonneg ?_ (by positivity)
    have h1 := c x
    have e : sagf (v1 x) (v2 x) (v3 x) * (2 * v1 x) =
        v3 x * v1 x - v2 x * v2 x + 2 * v1 x ^ 3 := by
      unfold sagf; field_simp
    have h2 := mul_nonpos_of_nonpos_of_nonneg h1 (by positivity : 0 ≤ 2 * v1 x)
    have h3 : 0 < v1 x ^ 3 := by positivity
    linarith
  have h1 := anti hx
  simp only [z, zero_div] at h1
  by_contra hc
  exact absurd h1 (not_le.2 (div_pos (not_le.1 hc) (pos x)))

lemma drift_drop (h : Drift b) {k : ℝ} (hk : 0 ≤ k)
    (h1 : ∀ t ∈ Icc 0 T, ∀ x, |b 2 t x| ≤ k * b 1 t x)
    (h2 : ∀ t ∈ Icc 0 T, ∀ x, sagf (b 1 t x) (b 2 t x) (b 3 t x) ≤ 0)
    (h0 : ∀ x, 0 ≤ x → dropf (b 1 0 x) (b 2 0 x) (b 3 0 x) (b 4 0 x) ≤ 0) :
    ∀ t ∈ Icc 0 T, ∀ x, 0 ≤ x → dropf (b 1 t x) (b 2 t x) (b 3 t x) (b 4 t x) ≤ 0 := by
  obtain ⟨C0, c0, hC0⟩ := h.bdd 0
  obtain ⟨C1, c1, hC1⟩ := h.bdd 1
  obtain ⟨C2, c2, hC2⟩ := h.bdd 2
  obtain ⟨C3, c3, hC3⟩ := h.bdd 3
  obtain ⟨C4, c4, hC4⟩ := h.bdd 4
  have rn : ∀ t ∈ Icc 0 T, ∀ x, 0 ≤ x → b 2 t x ≤ 0 := fun t ht x hx =>
    right_neg (h.dx 1 (by norm_num) t) (h.dx 2 (by norm_num) t) (h.pos t) (h.odd t).1 (h2 t ht) hx
  have key := top_principle (T := T) (B := C0) (K := 0)
    (A := 1 / 2 * C4 + 5 / 4 * (k * C3) + 3 / 4 * (k ^ 2 * C2) + 3 / 2 * (C1 * C2))
    (isClosed_Ici (a := (0 : ℝ)))
    (f := fun t x => dropf (b 1 t x) (b 2 t x) (b 3 t x) (b 4 t x))
    (ft := fun t x => -(1 / 2) * (1 / 2 * b 6 t x + 10 * b 2 t x * b 3 t x +
        5 * b 1 t x * b 4 t x + b 0 t x * b 5 t x) +
      5 / 4 * (((1 / 2 * b 4 t x + 3 * b 1 t x * b 2 t x + b 0 t x * b 3 t x) * b 3 t x +
        b 2 t x * (1 / 2 * b 5 t x + 3 * b 2 t x ^ 2 + 4 * b 1 t x * b 3 t x +
          b 0 t x * b 4 t x)) / b 1 t x -
        b 2 t x * b 3 t x * (1 / 2 * b 3 t x + b 1 t x ^ 2 + b 0 t x * b 2 t x) / b 1 t x ^ 2) -
      3 / 4 * (3 * b 2 t x ^ 2 * (1 / 2 * b 4 t x + 3 * b 1 t x * b 2 t x + b 0 t x * b 3 t x) /
          b 1 t x ^ 2 -
        2 * b 2 t x ^ 3 * (1 / 2 * b 3 t x + b 1 t x ^ 2 + b 0 t x * b 2 t x) / b 1 t x ^ 3) -
      3 / 2 * ((1 / 2 * b 3 t x + b 1 t x ^ 2 + b 0 t x * b 2 t x) * b 2 t x +
        b 1 t x * (1 / 2 * b 4 t x + 3 * b 1 t x * b 2 t x + b 0 t x * b 3 t x)))
    (fx := fun t x => -(1 / 2) * b 5 t x + 5 / 4 * ((b 3 t x * b 3 t x + b 2 t x * b 4 t x) /
        b 1 t x - b 2 t x * b 3 t x * b 2 t x / b 1 t x ^ 2) -
      3 / 4 * (3 * b 2 t x ^ 2 * b 3 t x / b 1 t x ^ 2 - 2 * b 2 t x ^ 3 * b 2 t x / b 1 t x ^ 3) -
      3 / 2 * (b 2 t x * b 2 t x + b 1 t x * b 3 t x))
    (fxx := fun t x => -(1 / 2) * b 6 t x + 5 / 4 * (3 * b 3 t x * b 4 t x / b 1 t x +
        b 2 t x * b 5 t x / b 1 t x - 3 * b 2 t x * b 3 t x ^ 2 / b 1 t x ^ 2 -
        2 * b 2 t x ^ 2 * b 4 t x / b 1 t x ^ 2 + 2 * b 2 t x ^ 3 * b 3 t x / b 1 t x ^ 3) -
      3 / 4 * (6 * b 2 t x * b 3 t x ^ 2 / b 1 t x ^ 2 + 3 * b 2 t x ^ 2 * b 4 t x / b 1 t x ^ 2 -
        14 * b 2 t x ^ 3 * b 3 t x / b 1 t x ^ 3 + 6 * b 2 t x ^ 5 / b 1 t x ^ 4) -
      3 / 2 * (3 * b 2 t x * b 3 t x + b 1 t x * b 4 t x))
    (b := b 0) c0 le_rfl ?_ (fun x hx => h0 x hx) (fun t ht x hx => ?_)
    (fun t ht x hx hf => ⟨?_, drop_d (h.d1 t ht.1 x) (h.d2 t ht.1 x) (h.d3 t ht.1 x) (h.d4 t ht.1 x)
        (h.pos t x).ne',
      fun y => drop_d (h.dx 1 (by norm_num) t y) (h.dx 2 (by norm_num) t y)
        (h.dx 3 (by norm_num) t y) (h.dx 4 (by norm_num) t y) (h.pos t y).ne',
      drop_d2 (h.dx 1 (by norm_num) t x) (h.dx 2 (by norm_num) t x) (h.dx 3 (by norm_num) t x)
        (h.dx 4 (by norm_num) t x) (h.dx 5 (by norm_num) t x) (h.pos t x).ne', hC0 t x, ?_⟩)
  · exact fun t ht x hx => key t ht x hx
  · refine Continuous.continuousOn ?_
    have ne : ∀ n, ∀ q : ℝ × ℝ, b 1 q.1 q.2 ^ n ≠ 0 := fun n q => pow_ne_zero n (h.pos q.1 q.2).ne'
    exact ((((h.cont 4).const_mul _).add ((((h.cont 2).mul (h.cont 3)).div (h.cont 1)
      fun q => (h.pos q.1 q.2).ne').const_mul _)).sub ((((h.cont 2).pow 3).div ((h.cont 1).pow 2)
        (ne 2)).const_mul _)).sub (((h.cont 1).mul (h.cont 2)).const_mul _)
  · have hb := h.pos t x
    have r : |b 2 t x / b 1 t x| ≤ k := by
      rw [abs_div, abs_of_pos hb, div_le_iff₀ hb]; exact h1 t ht x
    have e1 : b 2 t x * b 3 t x / b 1 t x ≤ k * C3 := by
      refine (le_abs_self _).trans ?_
      rw [mul_div_right_comm, abs_mul]
      exact mul_le_mul r (hC3 t x) (abs_nonneg _) hk
    have e2 : -(b 2 t x ^ 3 / b 1 t x ^ 2) ≤ k ^ 2 * C2 := by
      refine (neg_le_abs _).trans ?_
      have : b 2 t x ^ 3 / b 1 t x ^ 2 = (b 2 t x / b 1 t x) ^ 2 * b 2 t x := by
        have := hb.ne'
        field_simp
      rw [this, abs_mul, abs_pow]
      exact mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) r 2) (hC2 t x) (abs_nonneg _) (by positivity)
    have e3 : -(b 1 t x * b 2 t x) ≤ C1 * C2 := by
      refine (neg_le_abs _).trans ?_
      rw [abs_mul]
      exact mul_le_mul (hC1 t x) (hC2 t x) (abs_nonneg _) c1
    have e4 : -b 4 t x ≤ C4 := (neg_le_abs _).trans (hC4 t x)
    simp only [dropf]; linarith
  · have : x ≠ 0 := fun h3 => by
      rw [h3] at hf
      simp only [dropf, (h.odd t).1, (h.odd t).2] at hf
      norm_num at hf
    exact Ici_mem_nhds (lt_of_le_of_ne hx this.symm)
  · have hb := h.pos t x
    have tI : t ∈ Icc 0 T := ⟨ht.1.le, ht.2⟩
    have n2 := rn t tI x hx
    have cc := h2 t tI x
    set f := dropf (b 1 t x) (b 2 t x) (b 3 t x) (b 4 t x) with hfd
    set c := sagf (b 1 t x) (b 2 t x) (b 3 t x) with hcd
    have f2 : 5 * (c / b 1 t x) * f + 3 / 2 * b 2 t x * (c / b 1 t x) ^ 2 ≤ 0 := by
      have a1 : c / b 1 t x ≤ 0 := div_nonpos_of_nonpos_of_nonneg cc hb.le
      have a2 := mul_nonpos_of_nonpos_of_nonneg a1 hf.le
      have a3 := mul_nonpos_of_nonpos_of_nonneg n2 (sq_nonneg (c / b 1 t x))
      linarith
    rw [zero_mul]
    refine le_of_eq_of_le ?_ (add_le_add_right f2 _)
    have hn := hb.ne'
    simp only [hfd, hcd, sagf, dropf]
    field_simp
    ring

end GaussianRounds
