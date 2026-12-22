import PursuitUpperBound
import RoundNormal

/-! The mean log normalizer of a smooth bounded potential in a random direction is at most its limit
bound for every step path. This is the upper bound of the companion paper on projection pursuit, for
one projection without marks. -/

open MeasureTheory ProbabilityTheory Set Filter Matrix WithLp
open Projection.Gibbs
open scoped Topology ENNReal

noncomputable section

namespace GaussianRounds

section states
variable {d : ℕ}

/-- A fixed state. -/
def still (hd : 0 < d) : St d (Fin 1) :=
  ⟨fun a _ => if a = ⟨0, hd⟩ then 1 else 0, by
    ext i j
    rw [Subsingleton.elim i j, one_apply_eq, mul_apply]
    simp⟩

/-- The state of a matrix with one unit column. Other matrices go to a fixed state. -/
def state (hd : 0 < d) (U : Matrix (Fin d) (Fin 1) ℝ) : St d (Fin 1) :=
  open Classical in if h : (of (of.symm U))ᵀ * of (of.symm U) = 1 then ⟨of.symm U, h⟩ else still hd

lemma state_fr (hd : 0 < d) {U : Matrix (Fin d) (Fin 1) ℝ} (h : Uᵀ * U = 1) :
    Projection.Gibbs.fr (state hd U) = U := by
  have e : state hd U = ⟨of.symm U, h⟩ := dif_pos h
  rw [e]; rfl

lemma state_meas (hd : 0 < d) : Measurable (state hd) := by
  classical
  have m : MeasurableSet {U : Matrix (Fin d) (Fin 1) ℝ | (of (of.symm U))ᵀ * of (of.symm U) = 1} :=
    (isClosed_eq (f := fun U : Matrix (Fin d) (Fin 1) ℝ => Uᵀ * U) (by fun_prop)
      continuous_const).measurableSet
  refine Measurable.dite (s := {U : Matrix (Fin d) (Fin 1) ℝ | (of (of.symm U))ᵀ * of (of.symm U) = 1})
    (f := fun U => (⟨of.symm U.1, U.2⟩ : St d (Fin 1))) (g := fun _ => still hd) ?_ measurable_const m
  exact Measurable.subtype_mk (f := fun U : {U : Matrix (Fin d) (Fin 1) ℝ |
    (of (of.symm U))ᵀ * of (of.symm U) = 1} => (U.1 : Fin d → Fin 1 → ℝ)) measurable_subtype_coe

/-- The uniform law on states. -/
def statelaw (hd : 0 < d) : Measure (St d (Fin 1)) := (sphere d).map (state hd)

instance (hd : 0 < d) : IsProbabilityMeasure (statelaw hd) :=
  Measure.isProbabilityMeasure_map (state_meas hd).aemeasurable

lemma fr_meas' : Measurable fun u : St d (Fin 1) => Projection.Gibbs.fr u :=
  measurable_subtype_coe

lemma statelaw_fr (hd : 0 < d) : (statelaw hd).map Projection.Gibbs.fr = sphere d := by
  rw [statelaw, Measure.map_map fr_meas' (state_meas hd)]
  have e : (Projection.Gibbs.fr ∘ state hd) =ᵐ[sphere d] id :=
    (sphere_invariant hd).frame.mono fun U hU => state_fr hd hU
  rw [Measure.map_congr e, Measure.map_id]

end states

/-- Four functions, each the derivative of the one before, with a common bound. -/
structure Smooth3 (f f1 f2 f3 : ℝ → ℝ) (C : ℝ) : Prop where
  pos : 0 ≤ C
  d1 : ∀ x, HasDerivAt f (f1 x) x
  d2 : ∀ x, HasDerivAt f1 (f2 x) x
  d3 : ∀ x, HasDerivAt f2 (f3 x) x
  cont : Continuous f3
  b0 : ∀ x, |f x| ≤ C
  b1 : ∀ x, |f1 x| ≤ C
  b2 : ∀ x, |f2 x| ≤ C
  b3 : ∀ x, |f3 x| ≤ C

section pot
variable {f f1 f2 f3 : ℝ → ℝ} {C : ℝ} (h : Smooth3 f f1 f2 f3 C)

lemma line_deriv {g g' : ℝ → ℝ} (h : ∀ x, HasDerivAt g (g' x) x) (x : Fin 1 → ℝ) :
    HasFDerivAt (fun x : Fin 1 → ℝ => g (x 0))
      (∑ a : Fin 1, g' (x 0) • (ContinuousLinearMap.proj a : (Fin 1 → ℝ) →L[ℝ] ℝ)) x := by
  rw [Fin.sum_univ_one]
  exact (h (x 0)).comp_hasFDerivAt x (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 => ℝ) 0).hasFDerivAt

lemma line_meas {g : ℝ → ℝ} (h : Continuous g) :
    Measurable (Function.uncurry fun (_ : Unit) (x : Fin 1 → ℝ) => g (x 0)) :=
  h.measurable.comp ((measurable_pi_apply 0).comp measurable_snd)

lemma cont_of {g g' : ℝ → ℝ} (h : ∀ x, HasDerivAt g (g' x) x) : Continuous g :=
  continuous_iff_continuousAt.2 fun x => (h x).continuousAt

/-- The potential of the companion paper. -/
def potent : Pot Unit (Fin 1) where
  f _ x := f (x 0)
  f1 _ _ x := f1 (x 0)
  f2 _ _ _ x := f2 (x 0)
  f_meas := line_meas (cont_of h.d1)
  f1_meas _ := line_meas (cont_of h.d2)
  f2_meas _ _ := line_meas (cont_of h.d3)
  der1 _ x := line_deriv h.d1 x
  der2 _ _ x := line_deriv h.d2 x
  b := C
  b0 := h.pos
  f_le _ _ := h.b0 _
  L := C
  L0 := h.pos
  f1_le _ _ _ := h.b1 _
  f2_le _ _ _ _ := h.b2 _

/-- Its third derivatives. -/
def potent_sharp : Sharp (potent h) where
  f3 _ _ _ _ x := f3 (x 0)
  f3_meas _ _ _ := line_meas h.cont
  der3 _ _ _ x := line_deriv h.d3 x
  K := C
  K0 := h.pos
  f3_le _ _ _ _ _ := h.b3 _

lemma quench_eq {n d : ℕ} (hd : 0 < d) :
    quench (potent h) (Measure.dirac ()) (statelaw hd) (Finset.univ : Finset (Fin n)) =
      ∫ X, logsum f X ∂(Projection.Law.gaussMatrix n d) := by
  have hf : Continuous f := cont_of h.d1
  have inner : ∀ z : (Fin n → Unit) × (Fin n × Fin d → ℝ),
      Real.log (∫ u, Real.exp (rowpot (potent h) Finset.univ z.1 z.2 u) ∂(statelaw hd)) =
        logsum f (Function.curry z.2) := fun z => by
    rw [logsum, ← statelaw_fr hd, integral_map fr_meas'.aemeasurable (by fun_prop)]
    congr 1
    refine integral_congr_ae (Eventually.of_forall fun u => ?_)
    simp only [rowpot, potent, mul_apply, of_apply, Function.curry]
    congr 1
    exact Finset.sum_congr rfl fun i _ => congrArg f (Finset.sum_congr rfl fun a _ => mul_comm _ _)
  unfold quench
  simp only [inner]
  have cm : Measurable fun g : Fin n × Fin d → ℝ => Function.curry g :=
    (MeasurableEquiv.curry (Fin n) (Fin d) ℝ).measurable
  have m := logsum_meas (n := n) (d := d) hf
  have e1 : ((Measure.pi fun _ : Fin n => Measure.dirac ()).prod
      (Projection.Gibbs.gauss (Fin n × Fin d))).map Prod.snd = Projection.Gibbs.gauss (Fin n × Fin d) :=
    measurePreserving_snd.map_eq
  have e2 : (Projection.Gibbs.gauss (Fin n × Fin d)).map (fun g => Function.curry g) =
      Projection.Law.gaussMatrix n d := by
    exact (rows_law (r := Fin d) (Fin n)).map_eq
  have e3 := integral_map (μ := (Measure.pi fun _ : Fin n => Measure.dirac ()).prod
    (Projection.Gibbs.gauss (Fin n × Fin d))) (φ := Prod.snd) measurable_snd.aemeasurable
    (m.comp cm).aestronglyMeasurable
  rw [e1] at e3
  rw [← e2, integral_map cm.aemeasurable m.aestronglyMeasurable]
  exact e3.symm

include h in
/-- **The mean log normalizer** is at most the bound of any step path in the limit. -/
theorem quench_upper {n d : ℕ → ℕ} (hn : ∀ k, 0 < n k) (hd : ∀ k, 0 < d k) (hl : Tendsto d atTop atTop)
    {α : ℝ} (hr : Tendsto (fun k => (n k : ℝ) / d k) atTop (𝓝 α)) (p : Projection.Law.Path 1) {ε : ℝ}
    (hε : 0 < ε) : ∀ᶠ k in atTop, (∫ X, logsum f X ∂(Projection.Law.gaussMatrix (n k) (d k))) / d k ≤
      p.A + α * Projection.Law.chain p.steps (fun v => f (v 0)) 0 + ε := by
  obtain ⟨K, hK⟩ := hr.bddAbove_range
  let z : Sizes :=
    { d := d, M := n, d_pos := hd, M_pos := hn, K := K, grow := hl
      M_le := fun k => by
        have a : (n k : ℝ) / d k ≤ K := hK ⟨k, rfl⟩
        have b : (0 : ℝ) < d k := by exact_mod_cast hd k
        rwa [div_le_iff₀ b] at a }
  have a := pressure_upper z (fun _ => Finset.univ) (α := α) (by
    simpa only [Finset.card_univ, Fintype.card_fin] using hr) (potent h) (potent_sharp h)
    (Measure.dirac ()) (fun k => statelaw (hd k)) (fun k => by
      rw [statelaw_fr]; exact sphere_invariant (hd k)) p hε
  filter_upwards [a] with k hk
  have e : quench (potent h) (Measure.dirac ()) (statelaw (hd k)) (Finset.univ : Finset (Fin (n k))) =
      _ := quench_eq h (hd k)
  rw [← e]
  refine hk.trans (le_of_eq ?_)
  rw [Pot.price, integral_dirac]
  rfl

end pot

end GaussianRounds

#print axioms GaussianRounds.quench_upper
