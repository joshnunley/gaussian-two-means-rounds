import RoundEuler
import RoundTrail
import Mathlib.Probability.BrownianMotion.Basic

/-! The time-stepped path driven by a Brownian motion has the law of the feedback path. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal Topology

noncomputable section

namespace GaussianRounds

variable {l : ℕ → ℝ} {p : ℕ → ℝ → ℝ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {B : ℝ≥0 → Ω → ℝ}

/-- A path indexed by nonnegative reals, as a function on the line. -/
def along (B : ℝ≥0 → Ω → ℝ) (ω : Ω) (t : ℝ) : ℝ := B t.toNNReal ω

/-- Time `k / N` as a nonnegative real. -/
def tick (N k : ℕ) : ℝ≥0 := (node N k).toNNReal

lemma tick_mono (N : ℕ) : Monotone (tick N) := fun _ _ h => Real.toNNReal_le_toNNReal (node_mono N h)

lemma tick_coe (N k : ℕ) : (tick N k : ℝ) = node N k := Real.coe_toNNReal _ (node_mem N k).1

omit [MeasurableSpace Ω] in
lemma jumps_along (N k : ℕ) (ω : Ω) : jumps (along B ω) N k = B (tick N (k + 1)) ω - B (tick N k) ω :=
  rfl

/-- The path after `k` steps as a function of the driving path up to time `k / N`. -/
def past (l : ℕ → ℝ) (p : ℕ → ℝ → ℝ) (N k : ℕ) (w : Iic (tick N k) → ℝ) : ℝ :=
  trace l (mesh N) p (fun j => (if h : tick N (j + 1) ≤ tick N k then w ⟨_, h⟩ else 0) -
    if h : tick N j ≤ tick N k then w ⟨_, h⟩ else 0) k

lemma trace_meas {A : Type*} [MeasurableSpace A] (hp : ∀ k, Measurable (p k)) {z : ℕ → A → ℝ}
    (hz : ∀ j, Measurable (z j)) (d : ℕ → ℝ≥0) (k : ℕ) :
    Measurable fun w => trace l d p (fun j => z j w) k := by
  induction k with
  | zero => exact measurable_const
  | succ k ih =>
    have := (hp k).comp ih
    exact (ih.add (this.const_mul (l k * d k))).add (hz k)

lemma past_meas (hp : ∀ k, Measurable (p k)) (N k : ℕ) : Measurable (past l p N k) := by
  have q : ∀ j, Measurable fun w : Iic (tick N k) → ℝ =>
      if h : tick N j ≤ tick N k then w ⟨_, h⟩ else 0 := fun j => by
    by_cases h : tick N j ≤ tick N k
    · simp only [h, dif_pos]; exact measurable_pi_apply _
    · simp only [h, dif_neg, not_false_eq_true]; exact measurable_const
  exact trace_meas hp (fun j => (q (j + 1)).sub (q j)) _ k

lemma trace_congr {d : ℕ → ℝ≥0} {z z' : ℕ → ℝ} {k : ℕ} (h : ∀ j < k, z j = z' j) :
    trace l d p z k = trace l d p z' k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [trace, trace, ih fun j hj => h j (by omega), h k (by omega)]

omit [MeasurableSpace Ω] in
lemma past_eq (N k : ℕ) (ω : Ω) : past l p N k (fun t => B t ω) =
    trace l (mesh N) p (jumps (along B ω) N) k := by
  refine trace_congr fun j hj => ?_
  rw [dif_pos (tick_mono N (by omega)), dif_pos (tick_mono N (by omega)), jumps_along]

/-- **Law of the time-stepped path.** -/
theorem trace_law (hB : IsPreBrownianReal B P) (hp : ∀ k, Measurable (p k)) {N : ℕ} (hN : 0 < N) :
    ∀ k ≤ N, AEMeasurable (fun ω => trace l (mesh N) p (jumps (along B ω) N) k) P ∧
      P.map (fun ω => trace l (mesh N) p (jumps (along B ω) N) k) = trail l (mesh N) p k := by
  have pr : IsProbabilityMeasure P := hB.isGaussianProcess.isProbabilityMeasure
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  intro k
  induction k with
  | zero =>
    intro _
    refine ⟨aemeasurable_const, ?_⟩
    simp only [trace, trail]
    rw [Measure.map_const, measure_univ, one_smul]
  | succ k ih =>
    intro hk
    obtain ⟨mT, eT⟩ := ih (by omega)
    set T : Ω → ℝ := fun ω => trace l (mesh N) p (jumps (along B ω) N) k
    set Z : Ω → ℝ := fun ω => jumps (along B ω) N k
    have eZ : Z = B (tick N (k + 1)) - B (tick N k) := rfl
    have lZ := hB.hasLaw_sub (tick N (k + 1)) (tick N k)
    rw [← eZ] at lZ
    have dist : nndist (tick N (k + 1)).1 (tick N k).1 = mesh N k := by
      rw [← NNReal.coe_inj, coe_nndist, mesh_coe, Real.dist_eq]
      change |((tick N (k + 1) : ℝ≥0) : ℝ) - ((tick N k : ℝ≥0) : ℝ)| = _
      rw [tick_coe, tick_coe, node_of_le hk, node_of_le (by omega), ← sub_div, Nat.cast_succ,
        add_sub_cancel_left, abs_of_pos (by positivity)]
    rw [dist] at lZ
    have ind : IndepFun T Z P := by
      have a := (hB.indepFun_shift (tick N k)).symm
      have b := a.comp (past_meas (l := l) hp N k)
        (measurable_pi_apply (tick N (k + 1) - tick N k))
      have e1 : past l p N k ∘ (fun ω (t : Iic (tick N k)) => B t ω) = T :=
        funext fun ω => past_eq N k ω
      have e2 : (Function.eval (tick N (k + 1) - tick N k)) ∘
          (fun ω t => B (tick N k + t) ω - B (tick N k) ω) = Z := funext fun ω => by
        simp only [Function.comp_apply, Function.eval, Z, jumps_along]
        rw [add_tsub_cancel_of_le (tick_mono N k.le_succ)]
      rw [e1] at b
      rw [← e2]
      exact b
    have mZ := lZ.aemeasurable
    have pair := (indepFun_iff_map_prod_eq_prod_map_map mT mZ).1 ind
    have F : Measurable fun q : ℝ × ℝ => q.1 + l k * mesh N k * p k q.1 + q.2 := by
      have := hp k; fun_prop
    have e : (fun ω => trace l (mesh N) p (jumps (along B ω) N) (k + 1)) =
        (fun q : ℝ × ℝ => q.1 + l k * mesh N k * p k q.1 + q.2) ∘ fun ω => (T ω, Z ω) := rfl
    refine ⟨e ▸ F.comp_aemeasurable (mT.prodMk mZ), ?_⟩
    rw [e, ← AEMeasurable.map_map_of_aemeasurable F.aemeasurable (mT.prodMk mZ), pair, eT, lZ.map_eq,
      trail]

end GaussianRounds

#print axioms GaussianRounds.trace_law
