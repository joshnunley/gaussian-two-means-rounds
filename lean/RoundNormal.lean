import PursuitRowSteady
import RoundSphere

/-! The log normalizer of a bounded potential in a random direction is close to its mean, because one
row changes it by a bounded amount. -/

open MeasureTheory ProbabilityTheory Set Filter Matrix WithLp
open Projection.Gibbs
open scoped Topology ENNReal

noncomputable section

namespace GaussianRounds

variable {n d : ℕ}

/-- The log normalizer of a potential of the projections. -/
def logsum (f : ℝ → ℝ) (X : Fin n → Fin d → ℝ) : ℝ :=
  Real.log (∫ U, Real.exp (∑ i, f ((of X * U) i 0)) ∂(sphere d))

variable {f : ℝ → ℝ} {b : ℝ}

lemma sum_bdd (hb : ∀ x, |f x| ≤ b) (g : Fin n → ℝ) : |∑ i, f (g i)| ≤ n * b := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun i _ => hb _).trans ?_)
  simp

lemma exp_int (hf : Continuous f) (hb : ∀ x, |f x| ≤ b) (X : Fin n → Fin d → ℝ) :
    Integrable (fun U : Matrix (Fin d) (Fin 1) ℝ => Real.exp (∑ i, f ((of X * U) i 0))) (sphere d) := by
  refine Integrable.of_bound (C := Real.exp (n * b)) (by fun_prop) (Eventually.of_forall fun U => ?_)
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  exact Real.exp_le_exp.2 ((le_abs_self _).trans (sum_bdd hb _))

lemma logsum_meas (hf : Continuous f) : Measurable (logsum f (n := n) (d := d)) := by
  have c : Continuous fun p : (Fin n → Fin d → ℝ) × Matrix (Fin d) (Fin 1) ℝ =>
      Real.exp (∑ i, f ((of p.1 * p.2) i 0)) := by
    have : ∀ i, Continuous fun p : (Fin n → Fin d → ℝ) × Matrix (Fin d) (Fin 1) ℝ =>
        (of p.1 * p.2) i 0 := fun i => by simp only [mul_apply, of_apply]; fun_prop
    fun_prop
  exact (c.measurable.stronglyMeasurable.integral_prod_right (ν := sphere d)).measurable.log

/-- One row changes the log normalizer by at most twice the bound of the potential. -/
lemma logsum_steady (hf : Continuous f) (hb : ∀ x, |f x| ≤ b) :
    Steady (2 * b) (logsum f (n := n) (d := d)) := by
  have one : ∀ (X : Fin n → Fin d → ℝ) (i : Fin n) (y : Fin d → ℝ),
      logsum f (Function.update X i y) ≤ logsum f X + 2 * b := fun X i y => by
    have pt : ∀ U : Matrix (Fin d) (Fin 1) ℝ, ∑ j, f ((of (Function.update X i y) * U) j 0) ≤
        ∑ j, f ((of X * U) j 0) + 2 * b := fun U => by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
        ← Finset.add_sum_erase (a := i) _ (fun j => f ((of X * U) j 0)) (Finset.mem_univ i)]
      have e : ∑ j ∈ Finset.univ.erase i, f ((of (Function.update X i y) * U) j 0) =
          ∑ j ∈ Finset.univ.erase i, f ((of X * U) j 0) :=
        Finset.sum_congr rfl fun j hj => by
          simp only [mul_apply, of_apply, Function.update_of_ne (Finset.ne_of_mem_erase hj)]
      rw [e]
      have a := (abs_le.1 (hb ((of (Function.update X i y) * U) i 0))).2
      have c := (abs_le.1 (hb ((of X * U) i 0))).1
      linarith
    have m := integral_mono (exp_int hf hb (Function.update X i y))
      ((exp_int hf hb X).mul_const (Real.exp (2 * b))) fun U => by
        rw [← Real.exp_add]; exact Real.exp_le_exp.2 (pt U)
    rw [integral_mul_const] at m
    have p := integral_exp_pos (exp_int hf hb (Function.update X i y))
    have q := integral_exp_pos (exp_int hf hb X)
    have := Real.log_le_log p m
    rwa [Real.log_mul q.ne' (Real.exp_pos _).ne', Real.log_exp] at this
  intro X i y
  have a := one X i y
  have c := one (Function.update X i y) i (X i)
  rw [Function.update_idem, Function.update_eq_self] at c
  rw [abs_le]; constructor <;> linarith

/-- The log normalizer is close to its mean. -/
lemma logsum_near (hf : Continuous f) (hb : ∀ x, |f x| ≤ b) (hn : 0 < n) {δ : ℝ} (hδ : 0 < δ) :
    Projection.Law.gaussMatrix n d {X | ∫ X', logsum f X' ∂(Projection.Law.gaussMatrix n d) + n * δ ≤
      logsum f X} ≤ ENNReal.ofReal (3 * (2 * b + 1) / δ * (√n)⁻¹) := by
  set P := Projection.Law.gaussMatrix n d
  set e := ∫ X', logsum f X' ∂P
  have n0 : (0 : ℝ) < n := by exact_mod_cast hn
  have s0 : 0 < √(n : ℝ) := Real.sqrt_pos.2 n0
  have b0 : 0 ≤ b := (abs_nonneg _).trans (hb 0)
  have st := logsum_steady (n := n) (d := d) hf hb
  have m := logsum_meas (n := n) (d := d) hf
  have mom := st.moment (μ := Measure.pi fun _ : Fin d => gaussianReal 0 1) m
  have bd : ∀ X, |logsum f X - e| ≤ 2 * (|logsum f (0 : Fin n → Fin d → ℝ)| + n * (2 * b)) := fun X => by
    have a : ∀ X, |logsum f X| ≤ |logsum f (0 : Fin n → Fin d → ℝ)| + n * (2 * b) := fun X => by
      have := st.bdd X 0
      have := abs_sub_abs_le_abs_sub (logsum f X) (logsum f (0 : Fin n → Fin d → ℝ))
      linarith
    have c : |e| ≤ |logsum f (0 : Fin n → Fin d → ℝ)| + n * (2 * b) := by
      have := norm_integral_le_of_norm_le_const (μ := P) (f := logsum f)
        (Eventually.of_forall fun X => a X)
      simpa using this
    exact (abs_sub _ _).trans (by linarith [a X])
  obtain ⟨i, size⟩ := size_of_moment (P := P) (X := fun X => logsum f X - e) (K := √n * (2 * b + 1))
    (by positivity) (m.sub_const e).aestronglyMeasurable (fun t => by
      refine Integrable.of_bound ((m.sub_const e).const_mul t).exp.aestronglyMeasurable
        (Real.exp (|t| * (2 * (|logsum f (0 : Fin n → Fin d → ℝ)| + n * (2 * b)))))
        (Eventually.of_forall fun X => ?_)
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      refine Real.exp_le_exp.2 ((le_abs_self _).trans ?_)
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (bd X) (abs_nonneg _)) fun t => (mom t).trans
        (Real.exp_le_exp.2 (by
          have e : (√n * (2 * b + 1)) ^ 2 = n * (2 * b + 1) ^ 2 := by rw [mul_pow, Real.sq_sqrt n0.le]
          rw [e]
          have : (2 * b) ^ 2 ≤ (2 * b + 1) ^ 2 := by nlinarith
          have := mul_le_mul_of_nonneg_left this (by positivity : 0 ≤ n * t ^ 2 / 2)
          linarith))
  have mk := mul_meas_ge_le_integral_of_nonneg (μ := P) (f := fun X => |logsum f X - e|)
    (Eventually.of_forall fun _ => abs_nonneg _) i.abs (n * δ)
  have sub : P {X | e + n * δ ≤ logsum f X} ≤ P {X | n * δ ≤ |logsum f X - e|} :=
    measure_mono fun X hX => by
      rw [mem_ofPred_eq] at hX ⊢
      exact le_trans (by linarith) (le_abs_self _)
  refine sub.trans ?_
  rw [← ofReal_measureReal (measure_ne_top _ _)]
  refine ENNReal.ofReal_le_ofReal ?_
  have k : n * δ * P.real {X | n * δ ≤ |logsum f X - e|} ≤ 3 * (√n * (2 * b + 1)) := mk.trans size
  rw [mul_comm, ← le_div_iff₀ (by positivity)] at k
  refine k.trans (le_of_eq ?_)
  have q : (n : ℝ) = √n * √n := (Real.mul_self_sqrt n0.le).symm
  rw [div_mul_eq_mul_div, div_eq_div_iff (by positivity) (by positivity)]
  field_simp
  nlinarith

end GaussianRounds

#print axioms GaussianRounds.logsum_near
