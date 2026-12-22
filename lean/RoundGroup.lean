import RoundFloor

/-! Grouping and rescaling the steps of a walk. A sign for the new walk is a sign for the old one, and
its score at the old speed is at most the value. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal Topology Interval ENNReal

set_option linter.unusedSectionVars false

noncomputable section

namespace GaussianRounds

namespace Walk
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} {N : ℕ} {d : ℕ → ℝ≥0}
  {W : Walk μ N d} [IsProbabilityMeasure μ]

/-- The walk is independent of what is known at the start. -/
theorem pos_free {ζ : Ω → ℝ} (hm : Measurable[W.G 0] ζ) (hζ : ∀ ω, |ζ ω| ≤ 1) {k : ℕ} (hk : k ≤ N) :
    ∀ {φ : ℝ → ℝ}, Measurable φ → (∀ x, 0 ≤ φ x) → (∀ x, φ x ≤ 1) →
      ∫ ω, ζ ω * φ (W.pos k ω) ∂μ = (∫ ω, ζ ω ∂μ) * heat (∑ i ∈ Finset.range k, d i) φ 0 := by
  have mζ : Measurable ζ := hm.mono (W.le 0) le_rfl
  induction k with
  | zero =>
    intro φ hφ h0 h1
    have : heat 0 φ 0 = φ 0 := by simp [heat, gau, gaussianReal_zero_var]
    simp only [pos, Finset.range_zero, Finset.sum_empty, this]
    rw [integral_mul_const]
  | succ k ih =>
    intro φ hφ h0 h1
    have hk' : k < N := by omega
    have bφ : ∀ x, |φ x| ≤ 1 := fun x => by rw [abs_of_nonneg (h0 x)]; exact h1 x
    have hX : Measurable[W.G k] fun ω => (ζ ω, W.pos k ω) :=
      (hm.mono (W.mono k.zero_le) le_rfl).prodMk (pos_meas hk'.le)
    have mk : Measurable (W.pos k) := (pos_meas (W := W) hk'.le).mono (W.le k) le_rfl
    have i1 : Integrable (fun ω => ζ ω * φ (W.pos k ω + W.g k ω)) μ :=
      mul_int mζ hζ (Integrable.of_bound (hφ.comp (mk.add (g_meas hk'))).aestronglyMeasurable 1
        (Eventually.of_forall fun ω => bφ _))
    have a := (fresh (W.le k) hX (g_meas hk') (W.gi k hk') (W.gl k hk')
      (Ψ := fun q : (ℝ × ℝ) × ℝ => q.1.1 * φ (q.1.2 + q.2)) (by fun_prop) i1).1
    have e1 : ∫ ω, ζ ω * φ (W.pos (k + 1) ω) ∂μ = ∫ ω, ζ ω * φ (W.pos k ω + W.g k ω) ∂μ :=
      integral_congr_ae (Eventually.of_forall fun ω => by simp only [pos, Finset.sum_range_succ])
    have e2 : ∀ ω, ∫ z, ζ ω * φ (W.pos k ω + z) ∂(gau (d k)) = ζ ω * heat (d k) φ (W.pos k ω) :=
      fun ω => integral_const_mul _ _
    have u := heat_unit (d k) hφ h0 h1
    rw [e1, show ∫ ω, ζ ω * φ (W.pos k ω + W.g k ω) ∂μ = _ from a]
    simp only [e2]
    rw [ih (by omega) (heat_borel (d k) hφ) (fun x => (u x).1) (fun x => (u x).2),
      heat_heat (Mild.bdd hφ bφ), Finset.sum_range_succ]

lemma pos_hit {ζ : Ω → ℝ} (hm : Measurable[W.G 0] ζ) (hζ : ∀ ω, |ζ ω| ≤ 1) {k : ℕ} (hk : k ≤ N)
    {s : Set ℝ} (hs : MeasurableSet s) :
    ∫ ω, ζ ω * s.indicator (fun _ => (1 : ℝ)) (W.pos k ω) ∂μ =
      (∫ ω, ζ ω ∂μ) * (gau (∑ i ∈ Finset.range k, d i)).real s := by
  rw [pos_free hm hζ hk (measurable_const.indicator hs)
    (fun x => indicator_nonneg (fun _ _ => zero_le_one) x)
    (fun x => indicator_le_self' (fun _ _ => zero_le_one) x)]
  congr 1
  unfold heat
  simp only [zero_add]
  exact integral_indicator_one hs

/-- Law of the walk. -/
theorem pos_law {k : ℕ} (hk : k ≤ N) : μ.map (W.pos k) = gau (∑ i ∈ Finset.range k, d i) := by
  have mk : Measurable (W.pos k) := (pos_meas (W := W) hk).mono (W.le k) le_rfl
  ext s hs
  have a := pos_hit (W := W) (ζ := fun _ => 1) measurable_const (fun _ => by simp) hk hs
  simp only [one_mul, integral_const, probReal_univ, one_smul] at a
  have b : ∫ ω, s.indicator (fun _ => (1 : ℝ)) (W.pos k ω) ∂μ = μ.real (W.pos k ⁻¹' s) :=
    integral_indicator_one (mk hs)
  rw [b] at a
  rw [Measure.map_apply mk hs]
  exact (measureReal_eq_measureReal_iff (measure_ne_top _ _) (measure_ne_top _ _)).1 a

theorem pos_indep {k : ℕ} (hk : k ≤ N) :
    Indep (MeasurableSpace.comap (W.pos k) inferInstance) (W.G 0) μ := by
  have mk : Measurable (W.pos k) := (pos_meas (W := W) hk).mono (W.le k) le_rfl
  rw [Indep_iff]
  rintro _ t ⟨s, hs, rfl⟩ ht
  have ht' : MeasurableSet t := W.le 0 _ ht
  have mt : Measurable[W.G 0] (t.indicator fun _ => (1 : ℝ)) :=
    (@measurable_const _ _ _ (W.G 0) _).indicator ht
  have a := pos_hit (W := W) mt (fun ω => by
    rw [abs_of_nonneg (indicator_nonneg (fun _ _ => zero_le_one) ω)]
    exact indicator_le_self' (fun _ _ => zero_le_one) ω) hk hs
  have b : ∀ ω, t.indicator (fun _ => (1 : ℝ)) ω * s.indicator (fun _ => (1 : ℝ)) (W.pos k ω) =
      (W.pos k ⁻¹' s ∩ t).indicator (fun _ => (1 : ℝ)) ω := fun ω => by
    by_cases h1 : ω ∈ t <;> by_cases h2 : W.pos k ω ∈ s <;> simp [indicator, h1, h2]
  simp only [b] at a
  have c1 : ∫ ω, (W.pos k ⁻¹' s ∩ t).indicator (fun _ => (1 : ℝ)) ω ∂μ = μ.real (W.pos k ⁻¹' s ∩ t) :=
    integral_indicator_one ((mk hs).inter ht')
  have c2 : ∫ ω, t.indicator (fun _ => (1 : ℝ)) ω ∂μ = μ.real t := integral_indicator_one ht'
  have l := pos_law (W := W) hk
  rw [c1, c2, ← l, map_measureReal_apply mk hs, mul_comm] at a
  rw [measureReal_def, measureReal_def, measureReal_def, ← ENNReal.toReal_mul] at a
  exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _)
    (ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _))).1 a

/-- Total of the steps from `e j` to `e (j + 1)`. -/
def clump (W : Walk μ N d) (e : ℕ → ℕ) (j : ℕ) : Ω → ℝ := (W.drop (e j)).pos (e (j + 1) - e j)

/-- Group the steps between the times `e j` and rescale the totals by `a j`. -/
def group (W : Walk μ N d) {n : ℕ} (e : ℕ → ℕ) (he : Monotone e) (hN : e n ≤ N) (a : ℕ → ℝ)
    (d' : ℕ → ℝ≥0) (hd : ∀ j < n, a j ^ 2 * ∑ i ∈ Finset.range (e (j + 1) - e j), (d (e j + i) : ℝ) = d' j) :
    Walk μ n d' where
  G j := W.G (e j)
  mono _ _ h := W.mono (he h)
  le j := W.le _
  g j ω := a j * W.clump e j ω
  gm j hj := by
    have h1 : e j ≤ e (j + 1) := he j.le_succ
    have h2 : e (j + 1) ≤ e n := he hj
    have := (pos_meas (W := W.drop (e j)) (k := e (j + 1) - e j) (by omega))
    have e1 : (W.drop (e j)).G (e (j + 1) - e j) = W.G (e (j + 1)) := by
      change W.G (e j + (e (j + 1) - e j)) = _
      rw [Nat.add_sub_cancel' h1]
    rw [e1] at this
    exact this.const_mul (a j)
  gl j hj := by
    have h1 : e j ≤ e (j + 1) := he j.le_succ
    have h2 : e (j + 1) ≤ e n := he hj
    have h3 : e (j + 1) - e j ≤ N - e j := by omega
    have m := (pos_meas (W := W.drop (e j)) h3).mono ((W.drop (e j)).le _) le_rfl
    have l := pos_law (W := W.drop (e j)) h3
    have c : μ.map (fun ω => a j * W.clump e j ω) = (μ.map (W.clump e j)).map (fun x => a j * x) :=
      (Measure.map_map (measurable_const_mul (a j)) m).symm
    rw [c, show μ.map (W.clump e j) = _ from l, gau, gaussianReal_map_const_mul, mul_zero]
    congr 1
    rw [← NNReal.coe_inj, ← hd j hj, NNReal.coe_mul, NNReal.coe_sum]
    rfl
  gi j hj := by
    have h1 : e j ≤ e (j + 1) := he j.le_succ
    have h2 : e (j + 1) ≤ e n := he hj
    have h := pos_indep (W := W.drop (e j)) (k := e (j + 1) - e j) (by omega)
    refine indep_of_indep_of_le_left h ?_
    have : Measurable[MeasurableSpace.comap (W.clump e j) inferInstance] fun ω => a j * W.clump e j ω :=
      (comap_measurable (W.clump e j)).const_mul (a j)
    exact this.comap_le

section group
variable {n : ℕ} {e : ℕ → ℕ} {he : Monotone e} {hN : e n ≤ N} {a : ℕ → ℝ} {d' : ℕ → ℝ≥0}
  {hd : ∀ j < n, a j ^ 2 * ∑ i ∈ Finset.range (e (j + 1) - e j), (d (e j + i) : ℝ) = d' j} {S : Ω → ℝ}

lemma group_sign (hS : (W.group e he hN a d' hd).Sign S) : W.Sign S :=
  ⟨hS.meas.mono (W.mono hN) le_rfl, hS.val⟩

lemma group_Gam (j : ℕ) : (W.group e he hN a d' hd).Gam S j = W.Gam S (e j) := rfl

include he in
lemma clump_eq (j : ℕ) (ω : Ω) : W.pos (e (j + 1)) ω = W.pos (e j) ω + W.clump e j ω := by
  have h1 : e j ≤ e (j + 1) := he j.le_succ
  have a := Finset.sum_range_add (fun i => W.g i ω) (e j) (e (j + 1) - e j)
  rw [Nat.add_sub_cancel' h1] at a
  exact a

/-- The old walk at the new steps. -/
lemma group_pos (h0 : e 0 = 0) {b : ℕ → ℝ} (hb : ∀ j, b j * a j = 1) (j : ℕ) (ω : Ω) :
    W.pos (e j) ω = ∑ i ∈ Finset.range j, b i * (W.group e he hN a d' hd).g i ω := by
  induction j with
  | zero => rw [h0]; simp [pos]
  | succ j ih =>
    rw [clump_eq (he := he), ih, Finset.sum_range_succ]
    congr 1
    change _ = b j * (a j * W.clump e j ω)
    rw [← mul_assoc, hb, one_mul]

/-- The load of a sign at the old times. -/
theorem group_load (h0 : e 0 = 0) (hn : e n = N) {R F : ℝ → ℝ}
    (hR : ∀ i j, i ≤ j → j ≤ N → R (node N j) ≤ R (node N i))
    (hF : ∀ j ≤ n, F (node n j) = R (node N (e j))) (n0 : 0 < n) (N0 : 0 < N)
    (hS : (W.group e he hN a d' hd).Sign S) :
    (W.group e he hN a d' hd).load F S ≤ W.load R S := by
  have hS' := group_sign hS
  have key : ∀ m ≤ n, ∑ j ∈ Finset.range m, (R (node N (e j)) - R (node N (e (j + 1)))) * W.Gam S (e j) ≤
      ∑ i ∈ Finset.range (e m), (R (node N i) - R (node N (i + 1))) * W.Gam S i := by
    intro m
    induction m with
    | zero => intro _; simp [h0]
    | succ m ih =>
      intro hm
      have h1 : e m ≤ e (m + 1) := he m.le_succ
      have h2 : e (m + 1) ≤ e n := he hm
      rw [Finset.sum_range_succ, ← Finset.sum_range_add_sum_Ico _ h1]
      refine add_le_add (ih (by omega)) ?_
      have t := Finset.sum_Ico_sub (fun i => R (node N i)) h1
      have t' : R (node N (e m)) - R (node N (e (m + 1))) =
          ∑ i ∈ Finset.Ico (e m) (e (m + 1)), (R (node N i) - R (node N (i + 1))) := by
        rw [← neg_inj, neg_sub, ← t, ← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun i _ => by ring
      rw [t', Finset.sum_mul]
      refine Finset.sum_le_sum fun i hi => ?_
      obtain ⟨i1, i2⟩ := Finset.mem_Ico.1 hi
      exact mul_le_mul_of_nonneg_left (Gam_mono hS' i1)
        (sub_nonneg.2 (hR i (i + 1) i.le_succ (by omega)))
  have k := key n le_rfl
  unfold load
  have l1 : F 1 = R 1 := by
    have := hF n le_rfl
    rwa [node_end n0, hn, node_end N0] at this
  rw [l1]
  refine add_le_add ?_ le_rfl
  rw [hn] at k
  refine le_trans (le_of_eq (Finset.sum_congr rfl fun j hj => ?_)) k
  have hj' := Finset.mem_range.1 hj
  rw [hF j (by omega), hF (j + 1) (by omega), group_Gam]

end group

end Walk

/-- Nearly optimal signs exist on some fine refinement of any grid, for every walk on it. -/
lemma ready {β : ℝ → ℝ} (h : Cone β) {e : ℝ} (he : 0 < e) {K : ℕ} (hK : 0 < K) (M0 : ℕ) :
    ∃ M ≥ M0, 0 < M ∧ ∀ {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
      (W : Walk μ (K * M) (mesh (K * M))), ∃ S, W.Sign S ∧ value β - W.score β S ≤ e := by
  obtain ⟨N, hN, M1, hM1⟩ := near_value h he
  refine ⟨N * (M0 + M1 + 1), by nlinarith, Nat.mul_pos hN (by omega), fun {Ω} _ {μ} _ => ?_⟩
  have a := @hM1 (K * (M0 + M1 + 1)) (by nlinarith) (Nat.mul_pos hK (by omega)) Ω _ μ _
  have e1 : N * (K * (M0 + M1 + 1)) = K * (N * (M0 + M1 + 1)) := by ring
  rw [e1] at a
  intro W
  obtain ⟨S, hS, h1⟩ := a W
  exact ⟨S, hS, by linarith⟩

end GaussianRounds

#print axioms GaussianRounds.Walk.pos_law
#print axioms GaussianRounds.Walk.group_load
#print axioms GaussianRounds.ready
