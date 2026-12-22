import RoundSoft
import RoundTop

/-! Derivatives of the logarithm of a Gaussian average, and third order inequalities that Gaussian
averages preserve. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal Topology

set_option linter.unusedSectionVars false

noncomputable section

namespace GaussianRounds

/-! `cq n a` is the derivative of order `n + 1` of the logarithm of a function, from the quotients
`a j` of the `j`th derivative by the function. `dq n a a'` is its derivative when the quotients have
derivatives `a'`. -/

def cq0 (a : ℕ → ℝ) : ℝ := a 1
def cq1 (a : ℕ → ℝ) : ℝ := a 2 - cq0 a * a 1
def cq2 (a : ℕ → ℝ) : ℝ := a 3 - cq0 a * a 2 - 2 * cq1 a * a 1
def cq3 (a : ℕ → ℝ) : ℝ := a 4 - cq0 a * a 3 - 3 * cq1 a * a 2 - 3 * cq2 a * a 1
def cq4 (a : ℕ → ℝ) : ℝ := a 5 - cq0 a * a 4 - 4 * cq1 a * a 3 - 6 * cq2 a * a 2 - 4 * cq3 a * a 1
def cq5 (a : ℕ → ℝ) : ℝ := a 6 - cq0 a * a 5 - 5 * cq1 a * a 4 - 10 * cq2 a * a 3 - 10 * cq3 a * a 2 -
  5 * cq4 a * a 1
def cq6 (a : ℕ → ℝ) : ℝ := a 7 - cq0 a * a 6 - 6 * cq1 a * a 5 - 15 * cq2 a * a 4 - 20 * cq3 a * a 3 -
  15 * cq4 a * a 2 - 6 * cq5 a * a 1

def dq0 (_a a' : ℕ → ℝ) : ℝ := a' 1
def dq1 (a a' : ℕ → ℝ) : ℝ := a' 2 -
  (dq0 a a' * a 1 + cq0 a * a' 1)
def dq2 (a a' : ℕ → ℝ) : ℝ := a' 3 -
  (dq0 a a' * a 2 + cq0 a * a' 2) -
  (2 * dq1 a a' * a 1 + 2 * cq1 a * a' 1)
def dq3 (a a' : ℕ → ℝ) : ℝ := a' 4 -
  (dq0 a a' * a 3 + cq0 a * a' 3) -
  (3 * dq1 a a' * a 2 + 3 * cq1 a * a' 2) -
  (3 * dq2 a a' * a 1 + 3 * cq2 a * a' 1)
def dq4 (a a' : ℕ → ℝ) : ℝ := a' 5 -
  (dq0 a a' * a 4 + cq0 a * a' 4) -
  (4 * dq1 a a' * a 3 + 4 * cq1 a * a' 3) -
  (6 * dq2 a a' * a 2 + 6 * cq2 a * a' 2) -
  (4 * dq3 a a' * a 1 + 4 * cq3 a * a' 1)
def dq5 (a a' : ℕ → ℝ) : ℝ := a' 6 -
  (dq0 a a' * a 5 + cq0 a * a' 5) -
  (5 * dq1 a a' * a 4 + 5 * cq1 a * a' 4) -
  (10 * dq2 a a' * a 3 + 10 * cq2 a * a' 3) -
  (10 * dq3 a a' * a 2 + 10 * cq3 a * a' 2) -
  (5 * dq4 a a' * a 1 + 5 * cq4 a * a' 1)

/-- Derivatives of the logarithm from the quotients `a j` of the `j`th derivative by the function.
The index starts with the first derivative. -/
def cu (a : ℕ → ℝ) : ℕ → ℝ
  | 0 => cq0 a
  | 1 => cq1 a
  | 2 => cq2 a
  | 3 => cq3 a
  | 4 => cq4 a
  | 5 => cq5 a
  | 6 => cq6 a
  | _ => 0

/-- Derivative of `cu` when the quotients have derivatives `a'`. -/
def dcu (a a' : ℕ → ℝ) : ℕ → ℝ
  | 0 => dq0 a a'
  | 1 => dq1 a a'
  | 2 => dq2 a a'
  | 3 => dq3 a a'
  | 4 => dq4 a a'
  | 5 => dq5 a a'
  | _ => 0

lemma dcu_space (a : ℕ → ℝ) : ∀ n ≤ 5, dcu a (fun j => a (j + 1) - a j * a 1) n = cu a (n + 1) := by
  intro n hn
  interval_cases n
  · change dq0 a (fun j => a (j + 1) - a j * a 1) = cq1 a; simp only [dq0, cq1, cq0]
  · change dq1 a (fun j => a (j + 1) - a j * a 1) = cq2 a; simp only [dq1, dq0, cq2, cq1, cq0]; ring
  · change dq2 a (fun j => a (j + 1) - a j * a 1) = cq3 a; simp only [dq2, dq1, dq0, cq3, cq2, cq1, cq0]; ring
  · change dq3 a (fun j => a (j + 1) - a j * a 1) = cq4 a; simp only [dq3, dq2, dq1, dq0, cq4, cq3, cq2, cq1, cq0]; ring
  · change dq4 a (fun j => a (j + 1) - a j * a 1) = cq5 a; simp only [dq4, dq3, dq2, dq1, dq0, cq5, cq4, cq3, cq2, cq1, cq0]; ring
  · change dq5 a (fun j => a (j + 1) - a j * a 1) = cq6 a
    simp only [dq5, dq4, dq3, dq2, dq1, dq0, cq6, cq5, cq4, cq3, cq2, cq1, cq0]; ring

lemma dcu_time (a : ℕ → ℝ) :
    let a' : ℕ → ℝ := fun j => 1 / 2 * (a (j + 2) - a j * a 2)
    dcu a a' 0 = 1 / 2 * cu a 2 + cu a 0 * cu a 1 ∧
    dcu a a' 1 = 1 / 2 * cu a 3 + cu a 1 ^ 2 + cu a 0 * cu a 2 ∧
    dcu a a' 2 = 1 / 2 * cu a 4 + 3 * cu a 1 * cu a 2 + cu a 0 * cu a 3 ∧
    dcu a a' 3 = 1 / 2 * cu a 5 + 3 * cu a 2 ^ 2 + 4 * cu a 1 * cu a 3 + cu a 0 * cu a 4 ∧
    dcu a a' 4 = 1 / 2 * cu a 6 + 10 * cu a 2 * cu a 3 + 5 * cu a 1 * cu a 4 + cu a 0 * cu a 5 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · change dq0 a (fun j => 1 / 2 * (a (j + 2) - a j * a 2)) =
      1 / 2 * cq2 a + cq0 a * cq1 a
    simp only [dq0, cq2, cq1, cq0]; ring
  · change dq1 a (fun j => 1 / 2 * (a (j + 2) - a j * a 2)) =
      1 / 2 * cq3 a + cq1 a ^ 2 + cq0 a * cq2 a
    simp only [dq1, dq0, cq3, cq2, cq1, cq0]; ring
  · change dq2 a (fun j => 1 / 2 * (a (j + 2) - a j * a 2)) =
      1 / 2 * cq4 a + 3 * cq1 a * cq2 a + cq0 a * cq3 a
    simp only [dq2, dq1, dq0, cq4, cq3, cq2, cq1, cq0]; ring
  · change dq3 a (fun j => 1 / 2 * (a (j + 2) - a j * a 2)) =
      1 / 2 * cq5 a + 3 * cq2 a ^ 2 + 4 * cq1 a * cq3 a + cq0 a * cq4 a
    simp only [dq3, dq2, dq1, dq0, cq5, cq4, cq3, cq2, cq1, cq0]; ring
  · change dq4 a (fun j => 1 / 2 * (a (j + 2) - a j * a 2)) =
      1 / 2 * cq6 a + 10 * cq2 a * cq3 a + 5 * cq1 a * cq4 a + cq0 a * cq5 a
    simp only [dq4, dq3, dq2, dq1, dq0, cq6, cq5, cq4, cq3, cq2, cq1, cq0]; ring

lemma cu_deriv {A : ℕ → ℝ → ℝ} {A' : ℕ → ℝ} {t : ℝ} (h : ∀ j, HasDerivAt (A j) (A' j) t) :
    ∀ n ≤ 5, HasDerivAt (fun s => cu (fun j => A j s) n) (dcu (fun j => A j t) A' n) t := by
  have h0 : HasDerivAt (fun s => cu (fun j => A j s) 0) (dcu (fun j => A j t) A' 0) t := h 1
  have h1 : HasDerivAt (fun s => cu (fun j => A j s) 1) (dcu (fun j => A j t) A' 1) t :=
    (h 2).sub (h0.mul (h 1))
  have h2 : HasDerivAt (fun s => cu (fun j => A j s) 2) (dcu (fun j => A j t) A' 2) t :=
    ((h 3).sub (h0.mul (h 2))).sub ((h1.const_mul 2).mul (h 1))
  have h3 : HasDerivAt (fun s => cu (fun j => A j s) 3) (dcu (fun j => A j t) A' 3) t :=
    (((h 4).sub (h0.mul (h 3))).sub ((h1.const_mul 3).mul (h 2))).sub ((h2.const_mul 3).mul (h 1))
  have h4 : HasDerivAt (fun s => cu (fun j => A j s) 4) (dcu (fun j => A j t) A' 4) t :=
    ((((h 5).sub (h0.mul (h 4))).sub ((h1.const_mul 4).mul (h 3))).sub
      ((h2.const_mul 6).mul (h 2))).sub ((h3.const_mul 4).mul (h 1))
  have h5 : HasDerivAt (fun s => cu (fun j => A j s) 5) (dcu (fun j => A j t) A' 5) t :=
    (((((h 6).sub (h0.mul (h 5))).sub ((h1.const_mul 5).mul (h 4))).sub
      ((h2.const_mul 10).mul (h 3))).sub ((h3.const_mul 10).mul (h 2))).sub
        ((h4.const_mul 5).mul (h 1))
  intro n hn
  interval_cases n <;> assumption

/-- Properties closed under differences, products and constants pass to `cu`. -/
lemma cu_closed {ι : Type*} {P : (ι → ℝ) → Prop}
    (hs : ∀ f g, P f → P g → P fun i => f i - g i) (hm : ∀ f g, P f → P g → P fun i => f i * g i)
    (hc : ∀ c, P fun _ => c) {A : ℕ → ι → ℝ} (h : ∀ j, P (A j)) :
    ∀ n, P fun i => cu (fun j => A j i) n := by
  have h0 : P fun i => cu (fun j => A j i) 0 := h 1
  have h1 : P fun i => cu (fun j => A j i) 1 := hs _ _ (h 2) (hm _ _ h0 (h 1))
  have h2 : P fun i => cu (fun j => A j i) 2 :=
    hs _ _ (hs _ _ (h 3) (hm _ _ h0 (h 2))) (hm _ _ (hm _ _ (hc 2) h1) (h 1))
  have h3 : P fun i => cu (fun j => A j i) 3 :=
    hs _ _ (hs _ _ (hs _ _ (h 4) (hm _ _ h0 (h 3))) (hm _ _ (hm _ _ (hc 3) h1) (h 2)))
      (hm _ _ (hm _ _ (hc 3) h2) (h 1))
  have h4 : P fun i => cu (fun j => A j i) 4 :=
    hs _ _ (hs _ _ (hs _ _ (hs _ _ (h 5) (hm _ _ h0 (h 4))) (hm _ _ (hm _ _ (hc 4) h1) (h 3)))
      (hm _ _ (hm _ _ (hc 6) h2) (h 2))) (hm _ _ (hm _ _ (hc 4) h3) (h 1))
  have h5 : P fun i => cu (fun j => A j i) 5 :=
    hs _ _ (hs _ _ (hs _ _ (hs _ _ (hs _ _ (h 6) (hm _ _ h0 (h 5)))
      (hm _ _ (hm _ _ (hc 5) h1) (h 4))) (hm _ _ (hm _ _ (hc 10) h2) (h 3)))
      (hm _ _ (hm _ _ (hc 10) h3) (h 2))) (hm _ _ (hm _ _ (hc 5) h4) (h 1))
  have h6 : P fun i => cu (fun j => A j i) 6 :=
    hs _ _ (hs _ _ (hs _ _ (hs _ _ (hs _ _ (hs _ _ (h 7) (hm _ _ h0 (h 6)))
      (hm _ _ (hm _ _ (hc 6) h1) (h 5))) (hm _ _ (hm _ _ (hc 15) h2) (h 4)))
      (hm _ _ (hm _ _ (hc 20) h3) (h 3))) (hm _ _ (hm _ _ (hc 15) h4) (h 2)))
      (hm _ _ (hm _ _ (hc 6) h5) (h 1))
  intro n
  match n with
  | 0 => exact h0
  | 1 => exact h1
  | 2 => exact h2
  | 3 => exact h3
  | 4 => exact h4
  | 5 => exact h5
  | 6 => exact h6
  | _ + 7 => exact hc 0

/-- Derivatives of the logarithm of `p 0`, where `p j` is the `j`th derivative of `p 0`. -/
def co (p : ℕ → ℝ → ℝ) (n : ℕ) (x : ℝ) : ℝ := cu (fun j => p j x / p 0 x) n

section
variable {p : ℕ → ℝ → ℝ}

lemma co_deriv (h : Jet p) (x : ℝ) : ∀ n ≤ 5, HasDerivAt (co p n) (co p (n + 1) x) x := by
  have hp := (h.pos x).ne'
  have d : ∀ j, HasDerivAt (fun x => p j x / p 0 x)
      (p (j + 1) x / p 0 x - p j x / p 0 x * (p 1 x / p 0 x)) x := fun j => by
    refine ((h.der j x).div (h.der 0 x) hp).congr_deriv ?_
    rw [zero_add]; field_simp
  intro n hn
  exact (cu_deriv d n hn).congr_deriv (dcu_space (fun j => p j x / p 0 x) n hn)

/-- The flow of the logarithmic derivatives. -/
def bow (p : ℕ → ℝ → ℝ) (n : ℕ) (t x : ℝ) : ℝ := co (fun j => heat t.toNNReal (p j)) n x

lemma bow_zero (n : ℕ) : bow p n 0 = co p n := by
  ext x; unfold bow; simp only [Real.toNNReal_zero, heat_none]

lemma bow_deriv (h : Jet p) {n : ℕ} (hn : n ≤ 5) (t x : ℝ) :
    HasDerivAt (bow p n t) (bow p (n + 1) t x) x := co_deriv (h.heat _) x n hn

lemma bow_time (h : Jet p) {t : ℝ} (ht : 0 < t) (x : ℝ) :
    HasDerivAt (fun t => bow p 1 t x)
      (1 / 2 * bow p 3 t x + bow p 1 t x ^ 2 + bow p 0 t x * bow p 2 t x) t ∧
    HasDerivAt (fun t => bow p 2 t x)
      (1 / 2 * bow p 4 t x + 3 * bow p 1 t x * bow p 2 t x + bow p 0 t x * bow p 3 t x) t ∧
    HasDerivAt (fun t => bow p 3 t x) (1 / 2 * bow p 5 t x + 3 * bow p 2 t x ^ 2 +
      4 * bow p 1 t x * bow p 3 t x + bow p 0 t x * bow p 4 t x) t ∧
    HasDerivAt (fun t => bow p 4 t x) (1 / 2 * bow p 6 t x + 10 * bow p 2 t x * bow p 3 t x +
      5 * bow p 1 t x * bow p 4 t x + bow p 0 t x * bow p 5 t x) t ∧
    HasDerivAt (fun t => bow p 0 t x) (1 / 2 * bow p 2 t x + bow p 0 t x * bow p 1 t x) t := by
  set P : ℕ → ℝ := fun j => heat t.toNNReal (p j) x
  have hp : P 0 ≠ 0 := (heat_pos h _ x).ne'
  have d : ∀ j, HasDerivAt (fun t => heat t.toNNReal (p j) x / heat t.toNNReal (p 0) x)
      (1 / 2 * (P (j + 2) / P 0 - P j / P 0 * (P 2 / P 0))) t := fun j => by
    refine ((heat_time (h.milds j) (h.milds (j + 1)) (h.milds (j + 2)) (h.der j) (h.der (j + 1))
      ht x).div (heat_time (h.milds 0) (h.milds 1) (h.milds 2) (h.der 0) (h.der 1) ht x)
        hp).congr_deriv ?_
    change (1 / 2 * P (j + 2) * P 0 - P j * (1 / 2 * P 2)) / P 0 ^ 2 = _
    field_simp
  obtain ⟨e0, e1, e2, e3, e4⟩ := dcu_time fun j => P j / P 0
  exact ⟨(cu_deriv d 1 (by norm_num)).congr_deriv e1, (cu_deriv d 2 (by norm_num)).congr_deriv e2,
    (cu_deriv d 3 (by norm_num)).congr_deriv e3, (cu_deriv d 4 (by norm_num)).congr_deriv e4,
    (cu_deriv d 0 (by norm_num)).congr_deriv e0⟩

lemma bow_cont (h : Jet p) (n : ℕ) : Continuous fun q : ℝ × ℝ => bow p n q.1 q.2 :=
  cu_closed (P := Continuous) (fun _ _ => Continuous.sub) (fun _ _ => Continuous.mul)
    (fun _ => continuous_const) (A := fun j (q : ℝ × ℝ) =>
      heat q.1.toNNReal (p j) q.2 / heat q.1.toNNReal (p 0) q.2)
    (fun j => (heat_joint (h.milds j) (h.cont j)).div (heat_joint (h.milds 0) (h.cont 0))
      fun _ => (heat_pos h _ _).ne') n

lemma bow_bdd (h : Jet p) (n : ℕ) : ∃ C, 0 ≤ C ∧ ∀ t x, |bow p n t x| ≤ C := by
  have := cu_closed (ι := ℝ × ℝ) (P := fun f => ∃ C, 0 ≤ C ∧ ∀ q, |f q| ≤ C)
    (fun f g ⟨C, c0, hC⟩ ⟨D, d0, hD⟩ => ⟨C + D, by positivity, fun q =>
      (abs_sub _ _).trans (add_le_add (hC q) (hD q))⟩)
    (fun f g ⟨C, c0, hC⟩ ⟨D, d0, hD⟩ => ⟨C * D, by positivity, fun q => by
      rw [abs_mul]; exact mul_le_mul (hC q) (hD q) (abs_nonneg _) c0⟩)
    (fun c => ⟨|c|, abs_nonneg _, fun _ => le_rfl⟩) (A := fun j (q : ℝ × ℝ) =>
      heat q.1.toNNReal (p j) q.2 / heat q.1.toNNReal (p 0) q.2) (fun j => by
        obtain ⟨C, c0, hC⟩ := h.bdd j
        refine ⟨C, c0, fun q => ?_⟩
        have hp := heat_pos h q.1.toNNReal q.2
        rw [abs_div, abs_of_pos hp, div_le_iff₀ hp]
        exact h.heat_bdd hC _ _) n
  obtain ⟨C, c0, hC⟩ := this
  exact ⟨C, c0, fun t x => hC (t, x)⟩

lemma co_par (h : Jet p) (x : ℝ) : co p 0 (-x) = -co p 0 x ∧ co p 1 (-x) = co p 1 x ∧
    co p 2 (-x) = -co p 2 x ∧ co p 3 (-x) = co p 3 x ∧ co p 4 (-x) = -co p 4 x := by
  have e : ∀ j, p j (-x) / p 0 (-x) = (-1) ^ j * (p j x / p 0 x) := fun j => by
    rw [h.par j, h.even]; ring
  unfold co
  simp only [e]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp only [cu, cq4, cq3, cq2, cq1, cq0] <;> ring

lemma heat_pos' {F : ℝ → ℝ} (m : Mild F) (h : ∀ x, 0 < F x) (d : ℝ≥0) (x : ℝ) : 0 < heat d F x := by
  have : ∫ z, Real.exp (Real.log (F (x + z))) ∂(gau d) = heat d F x :=
    integral_congr_ae (Eventually.of_forall fun z => Real.exp_log (h _))
  rw [← this]
  exact integral_exp_pos ((m.int_shift d x).congr (Eventually.of_forall fun z =>
    (Real.exp_log (h _)).symm))

/-- Strict convexity of the logarithm is preserved. -/
lemma co_heat_pos (h : Jet p) (h1 : ∀ x, 0 < co p 1 x) (d : ℝ≥0) (x : ℝ) :
    0 < co (fun j => heat d (p j)) 1 x := by
  set P : ℕ → ℝ := fun j => heat d (p j) x
  have hp : 0 < P 0 := heat_pos h d x
  set l := P 1 / P 0 with hl
  have m1 := (Mild.const (2 * l)).mul (h.milds 1)
  have m2 := (Mild.const (l ^ 2)).mul (h.milds 0)
  have k := heat_pos' (((h.milds 2).sub m1).add m2) (fun y => by
    have hy := h.pos y
    have e : p 2 y - 2 * l * p 1 y + l ^ 2 * p 0 y =
        p 0 y * (co p 1 y + (p 1 y / p 0 y - l) ^ 2) := by
      simp only [co, cu, cq1, cq0]; field_simp; ring
    rw [e]
    have := h1 y
    positivity) d x
  rw [heat_add ((h.milds 2).sub m1) m2, heat_sub (h.milds 2) m1, heat_smul, heat_smul] at k
  have e : co (fun j => heat d (p j)) 1 x = (P 2 - 2 * l * P 1 + l ^ 2 * P 0) / P 0 := by
    change P 2 / P 0 - P 1 / P 0 * (P 1 / P 0) = _
    rw [hl]; field_simp; ring
  rw [e]
  exact div_pos k hp

/-- The class of functions preserved by the backward recursion. With `v` the logarithm of `p 0`,
`z = - v''' / (2 v'')` and `U = z' - v''`, the last two fields say that `U ≥ 0`, and that
`U' ≤ z U` on the right half line. The other fields are bounds needed in the proofs. -/
structure Arch (p : ℕ → ℝ → ℝ) : Prop extends Jet p where
  up : ∀ x, 0 < co p 1 x
  lean : ∃ k, 0 ≤ k ∧ ∀ x, |co p 2 x| ≤ k * co p 1 x
  dip : ∃ k, 0 ≤ k ∧ ∀ x, co p 3 x ≤ k * co p 1 x
  conv : ∀ x, 0 ≤ co p 2 x ^ 2 - co p 1 x * co p 3 x - 2 * co p 1 x ^ 3
  drop : ∀ x, 0 ≤ x → -2 * co p 1 x ^ 2 * co p 4 x + 5 * co p 1 x * co p 2 x * co p 3 x -
    3 * co p 2 x ^ 3 - 6 * co p 1 x ^ 3 * co p 2 x ≤ 0

end

end GaussianRounds
