import RoundSettle
import RoundUneven

/-! The law of a feedback path, and tests that add a small multiple of a bounded function to the
absolute value. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal Topology Interval ENNReal

set_option linter.unusedSectionVars false

noncomputable section

namespace GaussianRounds

/-- Law of the path under the feedback `p` after `k` steps. -/
def trail (l : ℕ → ℝ) (d : ℕ → ℝ≥0) (p : ℕ → ℝ → ℝ) : ℕ → Measure ℝ
  | 0 => Measure.dirac 0
  | k + 1 => ((trail l d p k).prod (gau (d k))).map fun q => q.1 + l k * d k * p k q.1 + q.2

/-- Move away from zero by `c`. -/
def push (c x : ℝ) : ℝ := x + c * sgn x

lemma push_meas (c : ℝ) : Measurable (push c) :=
  measurable_id.add (nice_abs.mono.measurable.const_mul c)

variable {l : ℕ → ℝ} {d : ℕ → ℝ≥0} {p : ℕ → ℝ → ℝ}

lemma trail_prob (hp : ∀ k, Measurable (p k)) (k : ℕ) : IsProbabilityMeasure (trail l d p k) := by
  induction k with
  | zero => unfold trail; infer_instance
  | succ k ih =>
    have := hp k
    unfold trail
    exact Measure.isProbabilityMeasure_map (by fun_prop)

namespace Walk
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} {N : ℕ} {W : Walk μ N d}
  [IsProbabilityMeasure μ]

/-- The law of the feedback path does not depend on the walk. -/
theorem feed_map (hp : ∀ k, Measurable (p k)) {k : ℕ} (hk : k ≤ N) :
    μ.map (W.feed l p k) = trail l d p k := by
  induction k with
  | zero => simp only [feed, trail]; exact (Measure.map_const _ _).trans (by simp)
  | succ k ih =>
    have hm := feed_meas (W := W) (l := l) hp (by omega : k ≤ N)
    have hm' := hm.mono (W.le k) le_rfl
    have hg := g_meas (W := W) (by omega : k < N)
    have h1 : IndepFun (W.feed l p k) (W.g k) μ := by
      rw [IndepFun_iff_Indep]
      exact indep_of_indep_of_le_left (W.gi k (by omega)).symm hm.comap_le
    have h2 := (indepFun_iff_map_prod_eq_prod_map_map hm'.aemeasurable hg.aemeasurable).mp h1
    have := hp k
    rw [trail, ← ih (by omega), ← W.gl k (by omega), ← h2,
      Measure.map_map (by fun_prop) (hm'.prodMk hg)]
    rfl

/-- Averages over the end of a feedback path. -/
lemma feed_int (hp : ∀ k, Measurable (p k)) {F : ℝ → ℝ} (hF : Measurable F) :
    ∫ ω, F (W.feed l p N ω) ∂μ = ∫ x, F x ∂(trail l d p N) := by
  rw [← feed_map (W := W) hp le_rfl,
    integral_map ((feed_meas hp le_rfl).mono (W.le N) le_rfl).aemeasurable hF.aestronglyMeasurable]

end Walk

variable {R : ℝ → ℝ} {u : ℝ}

/-- The absolute value plus `δ ψ`. -/
def tilted (δ : ℝ) (ψ : ℝ → ℝ) (x : ℝ) : ℝ := |x| + δ * ψ x

lemma tilted_lip {δ : ℝ} (hδ : 0 ≤ δ) {ψ : ℝ → ℝ} (h : Lip 1 ψ) : Lip (1 + δ) (tilted δ ψ) := by
  intro x y
  have a := lip_abs x y
  have b := h x y
  have e : tilted δ ψ x - tilted δ ψ y = (|x| - |y|) + δ * (ψ x - ψ y) := by unfold tilted; ring
  rw [e]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_of_nonneg hδ, add_mul]
  simp only at a
  refine add_le_add a ?_
  rw [one_mul] at b
  exact mul_le_mul_of_nonneg_left b hδ

/-- The budget of the interpolated price is close to that of the price. -/
lemma chord_budget (hR : Rate R) (r1 : 0 < R 1) (u : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ K0 : ℕ, ∀ K ≥ K0, 0 < K → level R K + u ^ 2 / 2 * ∫ t in (0 : ℝ)..1, 1 / chord R K t ≤
      total u R + δ := by
  set δ' := R 1 ^ 2 * δ / (u ^ 2 / 2 + 1) with hδ'
  have δ0 : 0 < δ' := by positivity
  obtain ⟨K0, hK0⟩ := le_chord hR.toCone δ0
  refine ⟨K0, fun K hK hK1 => ?_⟩
  have a1 := level_le_value hR.toCone hK1
  have low : ∀ t ∈ Icc (0 : ℝ) 1, R 1 ≤ R t := fun t ht =>
    hR.anti ht (right_mem_Icc.2 zero_le_one) ht.2
  have lo' : ∀ t ∈ Icc (0 : ℝ) 1, R 1 ≤ chord R K t := fun t ht =>
    (low _ (node_mem _ _)).trans (chord_le hR.toCone hK1 ht).2
  have pt : ∀ t ∈ Icc (0 : ℝ) 1, 1 / chord R K t ≤ 1 / R t + δ' / R 1 ^ 2 := fun t ht => by
    have b1 := low t ht
    have b2 := lo' t ht
    have b3 := hK0 K hK hK1 t ht
    have p1 := r1.trans_le b1
    have p2 := r1.trans_le b2
    have e : 1 / chord R K t = 1 / R t + (R t - chord R K t) / (R t * chord R K t) := by
      field_simp; ring
    rw [e]
    refine add_le_add le_rfl ?_
    refine div_le_div₀ δ0.le (by linarith) (by positivity) ?_
    rw [pow_two]
    exact mul_le_mul b1 b2 r1.le p1.le
  have a2 : ∫ t in (0 : ℝ)..1, 1 / chord R K t ≤ (∫ t in (0 : ℝ)..1, 1 / R t) + δ' / R 1 ^ 2 := by
    have i2 : IntervalIntegrable (fun t => 1 / R t + δ' / R 1 ^ 2) volume 0 1 :=
      hR.inv.add intervalIntegrable_const
    by_cases hc : IntervalIntegrable (fun t => 1 / chord R K t) volume 0 1
    · refine (intervalIntegral.integral_mono_on zero_le_one hc i2 pt).trans (le_of_eq ?_)
      rw [intervalIntegral.integral_add hR.inv intervalIntegrable_const]; simp
    · rw [intervalIntegral.integral_undef hc]
      have := inv_ge hR
      have p := hR.pos 0 ⟨le_rfl, one_pos⟩
      have : 0 ≤ δ' / R 1 ^ 2 := by positivity
      have : (0 : ℝ) ≤ 1 / R 0 := by positivity
      linarith
  have a3 := mul_le_mul_of_nonneg_left a2 (by positivity : 0 ≤ u ^ 2 / 2)
  have a4 : u ^ 2 / 2 * (δ' / R 1 ^ 2) ≤ δ := by
    have : u ^ 2 / 2 * (δ' / R 1 ^ 2) = δ * ((u ^ 2 / 2) / (u ^ 2 / 2 + 1)) := by
      rw [hδ']; field_simp
    rw [this]
    refine mul_le_of_le_one_right hδ.le ((div_le_one (by positivity)).2 (by linarith))
  unfold total
  linarith

/-- **Tests near the absolute value.** For small `δ`, the test `|x| + δ ψ x` gains at most
`δ (∫ ψ + 3 η)` over the optimal value, where the average is over one law `κ` pushed away from zero.
The law is that of a feedback path on a fine grid. It does not depend on `ψ`. -/
theorem tilt_tested (hR : Rate R) (r1 : 0 < R 1) (u : ℝ) {η : ℝ} (hη : 0 < η) (K₁ : ℕ) :
    ∃ δ > 0, ∃ K ≥ K₁, 2 ≤ K ∧ ∃ M > 0, ∃ p : ℕ → ℝ → ℝ, (∀ k, Monotone (p k)) ∧
      (∀ k x, |p k x| ≤ 1) ∧ Guided R K M η p ∧ ∀ ψ : ℝ → ℝ, Lip 1 ψ → (∀ x, 0 ≤ ψ x) → (∀ x, ψ x ≤ 1) →
        Tested u (tilted δ ψ) (total u R + δ * ((∫ x, ψ (push (R 1) x)
          ∂(trail (fun j => slope R K (j / M)) (mesh (K * M)) p (K * M))) + 3 * η)) := by
  have hC := hR.toCone
  obtain ⟨δ, δ0, hs⟩ := settle hC r1 hη
  obtain ⟨K0, hK0⟩ := chord_budget hR r1 u (mul_pos δ0 hη)
  set K := max K₁ (max K0 2) with hKd
  have hK2 : 2 ≤ K := (le_max_right _ _).trans (le_max_right _ _)
  have hK : 0 < K := by omega
  have hb := hK0 K ((le_max_left _ _).trans (le_max_right _ _)) hK
  obtain ⟨M0, hM0⟩ := hs K hK2
  obtain ⟨M1, hM1⟩ := exists_nat_gt (R 0 / (δ * η))
  set M := max M0 (max M1 1)
  have hM : 0 < M := by have : 1 ≤ M := (le_max_right _ _).trans (le_max_right _ _); omega
  obtain ⟨p, hp, hpb, gd, key⟩ := hM0 M (le_max_left _ _) hM
  refine ⟨δ, δ0, K, le_max_left _ _, hK2, M, hM, p, hp, hpb, gd, fun ψ hψ ψ0 ψ1 => ?_⟩
  refine ⟨R, K, hC, r1, hK, M, hM, fun {Ω} _ {μ} _ W D hDm hD => ?_⟩
  have hN : 0 < K * M := Nat.mul_pos hK hM
  obtain ⟨c1, c2, c3, c4, c5, c6⟩ := chord_grid hC r1 hK hM
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  have hst : R 0 / M ≤ δ * η := by
    rw [div_le_comm₀ hM' (by positivity)]
    exact hM1.le.trans (by exact_mod_cast (le_max_left _ _).trans (le_max_right _ _))
  have mp := fun k => (hp k).measurable
  set κ := trail (fun j => slope R K (j / M)) (mesh (K * M)) p (K * M)
  have pκ : IsProbabilityMeasure κ := trail_prob mp _
  set Z : Ω → ℝ := fun ω => W.pos (K * M) ω + D ω with hZ
  have mZ : MemLp Z 2 μ := (Walk.pos_memLp le_rfl).add hD
  have iZ : Integrable (fun ω => |Z ω|) μ := (mZ.integrable (by norm_num)).abs
  have ψb : ∀ x, |ψ x| ≤ 1 := fun x => by rw [abs_of_nonneg (ψ0 x)]; exact ψ1 x
  have cψ : Continuous ψ := hψ.short.cont
  have iψ : Integrable (fun ω => ψ (Z ω)) μ :=
    Integrable.of_bound (cψ.comp_aestronglyMeasurable mZ.1) 1 (Eventually.of_forall fun ω => ψb _)
  have e1 : ∫ ω, tilted δ ψ (W.pos (K * M) ω + D ω) ∂μ = ∫ ω, |Z ω| ∂μ + δ * ∫ ω, ψ (Z ω) ∂μ := by
    unfold tilted
    rw [integral_add iZ (iψ.const_mul _), integral_const_mul]
  have k0 : 0 ≤ ∫ x, ψ (push (R 1) x) ∂κ := integral_nonneg fun x => ψ0 _
  have b1 : ∫ ω, ψ (Z ω) ∂μ ≤ 1 := by
    have := integral_mono iψ (integrable_const (1 : ℝ)) fun ω => ψ1 (Z ω)
    simpa using this
  rw [e1]
  set C := W.cost (fun j => 1 / chord R K (node (K * M) j)) D
  by_cases hv : level R K + C / 2 - δ ≤ ∫ ω, |Z ω| ∂μ
  · have d1 := key W D hDm hD hv
    -- the absolute moment is at most the level
    obtain ⟨hS, s1⟩ := Walk.abs_slack (W := W) (β := chord R K) (δ := R 0 / M) hN hD hDm c1 c2
      (by rw [← c3]; have := c1 0; positivity) (fun j _ => by linarith [(abs_le.1 (c5 j)).2]) rfl
    have s2 := score_chord_le_level hC hK hM W hS
    have q3 : 0 ≤ 1 / chord R K (node (K * M) 0) * (∫ ω, (D ω - W.answer
        (fun j => chord R K (node (K * M) j)) (fun ω => sgn (W.pos (K * M) ω + D ω)) ω) ^ 2 ∂μ) :=
      mul_nonneg (one_div_pos.2 (c1 0)).le (integral_nonneg fun ω => sq_nonneg _)
    -- the average of the test
    set Y := W.feed (fun j => slope R K (j / M)) p (K * M)
    have mY : Measurable Y := (Walk.feed_meas mp le_rfl).mono (W.le _) le_rfl
    have mY' : AEStronglyMeasurable (fun ω => ψ (push (R 1) (Y ω))) μ :=
      (cψ.measurable.comp ((push_meas _).comp mY)).aestronglyMeasurable
    have iY : Integrable (fun ω => ψ (push (R 1) (Y ω))) μ :=
      Integrable.of_bound mY' 1 (Eventually.of_forall fun ω => ψb _)
    have e2 : ∫ ω, ψ (push (R 1) (Y ω)) ∂μ = ∫ x, ψ (push (R 1) x) ∂κ :=
      Walk.feed_int (F := fun x => ψ (push (R 1) x)) mp (cψ.measurable.comp (push_meas _))
    have hw := Walk.feed_control (W := W) (l := fun j => slope R K (j / M)) mp hpb
    have iY1 : Integrable Y μ := by
      have := Walk.path_int (l := fun j => slope R K (j / M)) (y := 0) hw le_rfl
      refine this.congr (Eventually.of_forall fun ω => Walk.feed_path _ ω)
    have iY2 : Integrable (fun ω => Y ω + R 1 * sgn (Y ω)) μ :=
      iY1.add ((Integrable.of_bound (nice_abs.mono.measurable.comp mY).aestronglyMeasurable 1
        (Eventually.of_forall fun ω => nice_abs.bdd _)).const_mul _)
    have d2 : ∫ ω, ψ (Z ω) ∂μ ≤ ∫ x, ψ (push (R 1) x) ∂κ + η := by
      rw [← e2]
      have d3 : ∫ ω, ψ (Z ω) ∂μ ≤ ∫ ω, (ψ (push (R 1) (Y ω)) +
          |Z ω - (Y ω + R 1 * sgn (Y ω))|) ∂μ := by
        refine integral_mono iψ (iY.add ((mZ.integrable (by norm_num)).sub iY2).abs) fun ω => ?_
        have := (le_abs_self _).trans (hψ (Z ω) (push (R 1) (Y ω)))
        rw [one_mul] at this
        change ψ (Z ω) ≤ ψ (push (R 1) (Y ω)) + |Z ω - push (R 1) (Y ω)|
        linarith
      have i3 : Integrable (fun ω => |Z ω - (Y ω + R 1 * sgn (Y ω))|) μ :=
        ((mZ.integrable (by norm_num)).sub iY2).abs
      rw [integral_add iY i3] at d3
      linarith
    have d4 := mul_le_mul_of_nonneg_left d2 δ0.le
    have p0 : 0 < δ * η := by positivity
    change ∫ ω, |Z ω| ∂μ + _ ≤ _ at s1
    linarith
  · have d4 := mul_le_mul_of_nonneg_left b1 δ0.le
    have p0 : 0 < δ * η := by positivity
    have p1 : 0 ≤ δ * ∫ x, ψ (push (R 1) x) ∂κ := by positivity
    linarith [not_le.1 hv]

end GaussianRounds

#print axioms GaussianRounds.tilt_tested
