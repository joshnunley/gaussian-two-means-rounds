import RoundLinear
import RoundRound

/-! The prediction problem of any schedule inside the problem of a fine uniform grid. Each time is
rounded up to the grid, and each increment is the sum of the fine increments of its interval, rescaled to
the right variance. -/

open MeasureTheory ProbabilityTheory Set Filter Matrix
open scoped NNReal Topology ENNReal

noncomputable section

namespace GaussianRounds

/-- Independence survives a further independent coordinate. -/
lemma indep_prod {A B C : Type*} [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace C]
    {ν : Measure A} {μ : Measure B} [IsProbabilityMeasure ν] [IsProbabilityMeasure μ] {X : B → C}
    {Y : B → ℝ} (hX : Measurable X) (hY : Measurable Y) (h : IndepFun Y X μ) :
    IndepFun (fun p : A × B => Y p.2) (fun p => (p.1, X p.2)) (ν.prod μ) := by
  have p1 := Measure.isProbabilityMeasure_map (μ := μ) hX.aemeasurable
  have p2 := Measure.isProbabilityMeasure_map (μ := μ) hY.aemeasurable
  have h1 := (indepFun_iff_map_prod_eq_prod_map_map hY.aemeasurable hX.aemeasurable).1 h
  refine (indepFun_iff_map_prod_eq_prod_map_map (by fun_prop) (by fun_prop)).2 ?_
  have m1 : MeasurePreserving (fun b => (Y b, X b)) μ ((μ.map Y).prod (μ.map X)) :=
    ⟨hY.prodMk hX, h1⟩
  have m2 := (MeasurePreserving.id ν).prod m1
  have m3 : MeasurePreserving (fun q : A × ℝ × C => (q.2.1, (q.1, q.2.2)))
      (ν.prod ((μ.map Y).prod (μ.map X))) ((μ.map Y).prod (ν.prod (μ.map X))) := by
    have a1 : MeasurePreserving (MeasurableEquiv.prodAssoc (α := A) (β := ℝ) (γ := C)).symm
        (ν.prod ((μ.map Y).prod (μ.map X))) ((ν.prod (μ.map Y)).prod (μ.map X)) :=
      MeasurePreserving.symm _ ⟨MeasurableEquiv.prodAssoc.measurable, Measure.prodAssoc_prod⟩
    have a2 := (Measure.measurePreserving_swap (μ := ν) (ν := μ.map Y)).prod
      (MeasurePreserving.id (μ.map X))
    have a3 : MeasurePreserving (MeasurableEquiv.prodAssoc (α := ℝ) (β := A) (γ := C))
        (((μ.map Y).prod ν).prod (μ.map X)) ((μ.map Y).prod (ν.prod (μ.map X))) :=
      ⟨MeasurableEquiv.prodAssoc.measurable, Measure.prodAssoc_prod⟩
    exact a3.comp (a2.comp a1)
  have m4 := (m3.comp m2).map_eq
  have e1 : (ν.prod μ).map (fun p : A × B => Y p.2) = μ.map Y :=
    ((hY.measurePreserving μ).comp measurePreserving_snd).map_eq
  have e2 : (ν.prod μ).map (fun p : A × B => (p.1, X p.2)) = ν.prod (μ.map X) := by
    have := ((MeasurePreserving.id ν).prod (hX.measurePreserving μ)).map_eq
    exact this
  rw [e1, e2]
  exact m4

/-- The information of the prediction problem contains its seed and its first increments. -/
lemma seed_meas (n k : ℕ) : Measurable[Access.before 1 n k] fun p : Access.Input 1 n => p.1 := by
  have h : Measurable fun q : unitInterval × ({i : Fin n // i.1 < k} → Fin 1 → ℝ) => q.1 :=
    measurable_fst
  exact h.comp (comap_measurable _)

lemma inc_meas {n k : ℕ} (i : Fin n) (hi : i.1 < k) :
    Measurable[Access.before 1 n k] fun p : Access.Input 1 n => p.2 i := by
  have h : Measurable fun q : unitInterval × ({i : Fin n // i.1 < k} → Fin 1 → ℝ) => q.2 ⟨i, hi⟩ := by
    fun_prop
  exact h.comp (comap_measurable _)

lemma before_all (n : ℕ) : (inferInstance : MeasurableSpace (Access.Input 1 n)) ≤
    Access.before 1 n n := by
  have s : Measurable[Access.before 1 n n] fun p : Access.Input 1 n => p.2 :=
    @measurable_pi_lambda _ _ _ (Access.before 1 n n) _ _ fun i => inc_meas i i.2
  have m : Measurable[Access.before 1 n n] fun p : Access.Input 1 n => (p.1, p.2) :=
    (seed_meas n n).prodMk s
  have := m.comap_le
  rwa [show (fun p : Access.Input 1 n => (p.1, p.2)) = id from rfl, MeasurableSpace.comap_id] at this

/-- **The walk of the prediction problem, with its seed.** -/
def seeded (n : ℕ) : Walk (Access.inputs n (even n)) n (mesh n) where
  G := Access.before 1 n
  mono := Access.before_mono 1 n
  le := Access.before_le 1 n
  g := (fed n).g
  gm k hk := ((fed n).gm k hk).mono (fed_le n (k + 1)) le_rfl
  gl := (fed n).gl
  gi k hk := by
    set ν := Measure.pi fun j : Fin n => Access.gauss (even n (j + 1) - even n j)
    have hind : iIndepFun (fun (i : Fin n) (ω : Fin n → Fin 1 → ℝ) => ω i) ν :=
      iIndepFun_pi (X := fun _ x => x) fun _ => aemeasurable_id
    have h := hind.indepFun_finset {(⟨k, hk⟩ : Fin n)} (Finset.univ.filter fun i => i.1 < k)
      (by
        rw [Finset.disjoint_singleton_left, Finset.mem_filter]
        exact fun h => lt_irrefl k h.2) fun i => measurable_pi_apply i
    have a : IndepFun (fun ω : Fin n → Fin 1 → ℝ => ω ⟨k, hk⟩ 0)
        (fun ω => fun i : {i : Fin n // i.1 < k} => ω i) ν := by
      have h' := h.comp (φ := fun x : ({(⟨k, hk⟩ : Fin n)} : Finset (Fin n)) → Fin 1 → ℝ =>
          x ⟨⟨k, hk⟩, Finset.mem_singleton_self _⟩ 0)
        (ψ := fun x : (Finset.univ.filter fun i : Fin n => i.1 < k) → Fin 1 → ℝ =>
          fun i : {i : Fin n // i.1 < k} => x ⟨i.1, Finset.mem_filter.2 ⟨Finset.mem_univ _, i.2⟩⟩)
        (by fun_prop) (by fun_prop)
      exact h'
    have b := indep_prod (ν := (volume : Measure unitInterval)) (by fun_prop) (by fun_prop) a
    have e : (fed n).g k = fun p : Access.Input 1 n => p.2 ⟨k, hk⟩ 0 := by
      funext p
      change (canon n (mesh n)).g k (nums n p) = _
      simp only [canon, nums, hk, dif_pos]
    rw [e]
    exact b

lemma seeded_pos {n k : ℕ} (hk : k ≤ n) (p : Access.Input 1 n) :
    (seeded n).pos k p = ∑ i : Fin n, (if i.1 < k then 1 else 0) * p.2 i 0 := by
  have g : ∀ i, (seeded n).g i p = if h : i < n then p.2 ⟨i, h⟩ 0 else 0 := fun i => rfl
  rw [Finset.sum_fin_eq_sum_range, Walk.pos]
  rw [← Finset.sum_subset (Finset.range_mono hk) fun i hi hi' => by
    rw [dif_pos (Finset.mem_range.1 hi), if_neg (fun h => hi' (Finset.mem_range.2 h)), zero_mul]]
  refine Finset.sum_congr rfl fun i hi => ?_
  have := Finset.mem_range.1 hi
  rw [g, dif_pos (this.trans_le hk), dif_pos (this.trans_le hk), if_pos this, one_mul]

/-- The law of one increment of any schedule in rank one. -/
lemma gauss_lift {A : Matrix (Fin 1) (Fin 1) ℝ} (hA : A.PosSemidef) :
    MeasurePreserving (fun (x : ℝ) (_ : Fin 1) => x) (gau (A 0 0).toNNReal) (Access.gauss A) := by
  have m : Measurable fun (x : ℝ) (_ : Fin 1) => x := by fun_prop
  have a0 : 0 ≤ A 0 0 := hA.diag_nonneg
  refine ⟨m, ?_⟩
  have := Measure.isProbabilityMeasure_map (μ := gau (A 0 0).toNNReal) m.aemeasurable
  refine Access.Exposure.ext_vec fun t => ?_
  rw [Access.char_gauss hA, integral_map m.aemeasurable
    (Access.Exposure.continuous_vec_char t).aestronglyMeasurable]
  have h := charFun_gaussianReal (μ := 0) (v := (A 0 0).toNNReal) (t 0)
  rw [charFun_apply_real] at h
  have e : ∀ x : ℝ, Complex.exp (((fun _ : Fin 1 => x) ⬝ᵥ t : ℝ) * Complex.I) =
      Complex.exp ((t 0 : ℂ) * x * Complex.I) := fun x => by
    congr 1
    simp [dotProduct]; ring
  simp_rw [e]
  unfold gau
  rw [h]
  congr 1
  have q : t ⬝ᵥ A *ᵥ t = A 0 0 * t 0 ^ 2 := by simp [dotProduct, Matrix.mulVec]; ring
  rw [q]
  have c : (((A 0 0).toNNReal : ℝ) : ℂ) = (A 0 0 : ℂ) := by rw [Real.coe_toNNReal _ a0]
  push_cast
  rw [c]; ring

end GaussianRounds
