import RoundPressure

/-! Theorem 1 for the absolute score. No direction does better than the optimal price allows, and a
fixed number of matrix products reaches the optimal value to any fixed accuracy. -/

open MeasureTheory ProbabilityTheory Set Filter Matrix
open scoped NNReal Topology ENNReal

set_option linter.unusedSectionVars false

noncomputable section

namespace GaussianRounds

variable {R : ℝ → ℝ} {u : ℝ}

lemma total_nonneg (hR : Rate R) (u : ℝ) : 0 ≤ total u R :=
  le_trans (div_nonneg (hR.pos 0 ⟨le_rfl, one_pos⟩).le zero_le_two) (total_ge hR u).1

/-- **Upper bound for the absolute score.** With probability tending to one no direction has absolute
score above the total cost of any admissible reciprocal price, up to any fixed accuracy. -/
theorem score_upper (hP : PressureFormula) (hR : Rate R) (hu : 0 < u) {n d : ℕ → ℕ}
    (hg : Access.Growing n d u) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun k => Access.Exposure.gmat (Fin (n k)) (Fin (d k))
      (high (fun x => |x|) (n k) (d k) (total u R + ε))) atTop (𝓝 0) := by
  have a := test_upper hP lip_abs (fun x => abs_nonneg x) (abs_tested hR u (half_pos hε))
    (add_nonneg (total_nonneg hR u) (half_pos hε).le) hu hg (half_pos hε)
  simpa only [add_assoc, add_halves] using a

/-- **Theorem 1 for the absolute score**, from the pressure formula of the companion paper.
The optimal value is `best u`, the least total cost of a reciprocal price. The
largest absolute score of a direction converges to it in probability, and for every accuracy a
deterministic procedure with a fixed number of matrix products, one column each, a stable direction
and `O(n d)` operations attains it. -/
theorem absolute_score (hP : PressureFormula) (hu : 0 < u) {n d : ℕ → ℕ}
    (hg : Access.Growing n d u) (hd : ∀ k, 1 ≤ d k) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun k => Access.Exposure.gmat (Fin (n k)) (Fin (d k)) (high (fun x => |x|) (n k) (d k) (best u + ε)))
        atTop (𝓝 0) ∧
      ∃ (m : ℕ) (P : ∀ k, Access.Procedure Unit (n k) (d k) 1 1), Access.Stable m P ∧ Access.Quick m P ∧
        Tendsto (fun k => Access.Exposure.gmat (Fin (n k)) (Fin (d k))
          {X | absScore (X * (P k).output m () X) < best u - ε ∨
            ε < |(n k : ℝ)⁻¹ * ∑ i, (X * (P k).output m () X) i 0|}) atTop (𝓝 0) := by
  obtain ⟨R, hR, e⟩ := exists_best hu
  rw [← e]
  exact ⟨score_upper hP hR.1 hu hg hε,
    products_gain hR hu (fun t h0 h1 => contact_all hR hu h0 h1) hg hd hε⟩

end GaussianRounds

#print axioms GaussianRounds.absolute_score
