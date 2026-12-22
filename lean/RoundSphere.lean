import PursuitCostform
import AccessMicro

/-! A rotation invariant law on unit vectors, written as frames with one column. -/

open MeasureTheory ProbabilityTheory Set Matrix WithLp

noncomputable section

namespace GaussianRounds

instance (n r : ℕ) : BorelSpace (Matrix (Fin n) (Fin r) ℝ) :=
  inferInstanceAs (BorelSpace (Fin n → Fin r → ℝ))

variable {d : ℕ}

/-- A unit vector in the direction of `x`, as a matrix with one column. -/
def unit (x : EuclideanSpace ℝ (Fin d)) : Matrix (Fin d) (Fin 1) ℝ := fun i _ => x i / ‖x‖

lemma unit_meas : Measurable (unit (d := d)) := by
  refine measurable_pi_iff.2 fun i => measurable_pi_iff.2 fun _ => ?_
  exact (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.measurable.div measurable_norm

/-- The uniform law on unit vectors. -/
def sphere (d : ℕ) : Measure (Matrix (Fin d) (Fin 1) ℝ) :=
  (stdGaussian (EuclideanSpace ℝ (Fin d))).map unit

instance (d : ℕ) : IsProbabilityMeasure (sphere d) :=
  Measure.isProbabilityMeasure_map unit_meas.aemeasurable

lemma unit_frame {x : EuclideanSpace ℝ (Fin d)} (hx : x ≠ 0) : (unit x)ᵀ * unit x = 1 := by
  have h : ‖x‖ ≠ 0 := norm_ne_zero_iff.2 hx
  ext i j
  rw [Subsingleton.elim i j, one_apply_eq, mul_apply]
  simp only [transpose_apply, unit]
  have e : ∀ k, x k / ‖x‖ * (x k / ‖x‖) = x k ^ 2 / ‖x‖ ^ 2 := fun k => by ring
  simp only [e]
  rw [← Finset.sum_div, ← EuclideanSpace.real_norm_sq_eq, div_self (pow_ne_zero 2 h)]

/-- The isometry of an orthogonal matrix. -/
def turn {Q : Matrix (Fin d) (Fin d) ℝ} (h : Qᵀ * Q = 1) :
    EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d) :=
  LinearIsometryEquiv.ofSurjective
    { toLinearMap := Matrix.toEuclideanLin Q
      norm_map' := fun x => by
        have e : ‖Matrix.toEuclideanLin Q x‖ ^ 2 = ‖x‖ ^ 2 := by
          have a : ∀ y : EuclideanSpace ℝ (Fin d), ‖y‖ ^ 2 = y.ofLp ⬝ᵥ y.ofLp := fun y => by
            rw [EuclideanSpace.real_norm_sq_eq]; simp [dotProduct, sq]
          rw [a, a]
          change (Q *ᵥ x.ofLp) ⬝ᵥ (Q *ᵥ x.ofLp) = _
          rw [dotProduct_mulVec, ← mulVec_transpose, mulVec_mulVec, h, one_mulVec]
        exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 e }
    fun y => ⟨Matrix.toEuclideanLin Qᵀ y, by
      have h' : Q * Qᵀ = 1 := mul_eq_one_comm.1 h
      change toLp 2 (Q *ᵥ (Qᵀ *ᵥ y.ofLp)) = y
      rw [mulVec_mulVec, h', one_mulVec]⟩

lemma turn_apply {Q : Matrix (Fin d) (Fin d) ℝ} (h : Qᵀ * Q = 1) (x : EuclideanSpace ℝ (Fin d)) :
    (turn h x).ofLp = Q *ᵥ x.ofLp := rfl

lemma turn_unit {Q : Matrix (Fin d) (Fin d) ℝ} (h : Qᵀ * Q = 1) (x : EuclideanSpace ℝ (Fin d)) :
    Q * unit x = unit (turn h x) := by
  ext i j
  rw [mul_apply]
  simp only [unit]
  rw [(turn h).norm_map]
  change _ = (Q *ᵥ x.ofLp) i / ‖x‖
  rw [mulVec, dotProduct, Finset.sum_div]
  exact Finset.sum_congr rfl fun k _ => by ring

theorem sphere_invariant (hd : 1 ≤ d) : Projection.Rotation.Invariant (sphere d) where
  frame := by
    have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
    have m : MeasurableSet {U : Matrix (Fin d) (Fin 1) ℝ | Uᵀ * U = 1} :=
      (isClosed_eq (by fun_prop) continuous_const).measurableSet
    refine (ae_map_iff unit_meas.aemeasurable m).2 ?_
    have z : ∀ᵐ x ∂(stdGaussian (EuclideanSpace ℝ (Fin d))), x ≠ 0 := by
      have e : (stdGaussian (EuclideanSpace ℝ (Fin d))).map (fun x => x ⟨0, hd⟩) = gaussianReal 0 1 := by
        rw [← map_pi_eq_stdGaussian, Measure.map_map (by fun_prop) (by fun_prop)]
        exact (measurePreserving_eval (fun _ : Fin d => gaussianReal 0 1) ⟨0, hd⟩).map_eq
      have a : ∀ᵐ y ∂(gaussianReal 0 1), y ≠ 0 := by
        have : NullSingletonClass (gaussianReal 0 1) := nullSingletonClass_gaussianReal one_ne_zero
        exact (measure_singleton (0 : ℝ)).le.antisymm bot_le |> fun h => compl_mem_ae_iff.2 h
      rw [← e] at a
      filter_upwards [ae_of_ae_map (by fun_prop) a] with x hx h
      exact hx (by rw [h]; rfl)
    filter_upwards [z] with x hx
    exact unit_frame hx
  left Q hQ := by
    have c : Continuous fun U : Matrix (Fin d) (Fin 1) ℝ => Q * U := by fun_prop
    refine ⟨c.measurable, ?_⟩
    rw [sphere, Measure.map_map c.measurable unit_meas]
    have e : (fun U : Matrix (Fin d) (Fin 1) ℝ => Q * U) ∘ unit = unit ∘ turn hQ :=
      funext fun x => turn_unit hQ x
    rw [e, ← Measure.map_map unit_meas (turn hQ).continuous.measurable, stdGaussian_map]

end GaussianRounds

#print axioms GaussianRounds.sphere_invariant
