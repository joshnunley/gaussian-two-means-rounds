import RoundHeat
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real

/-! Independent Gaussian increments with predictable controls, and the bound for the reward of a
control by the backward recursion of logarithmic averages. -/

open MeasureTheory ProbabilityTheory Set
open scoped NNReal

noncomputable section

namespace GaussianRounds

section fresh
variable {Ω A : Type*} {G : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] [MeasurableSpace A]
  {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- Fresh noise may be averaged first. -/
theorem fresh (hG : G ≤ mΩ) {X : Ω → A} (hX : Measurable[G] X) {g : Ω → ℝ} (hg : Measurable g)
    (hi : Indep (MeasurableSpace.comap g inferInstance) G μ) {γ : Measure ℝ}
    [IsProbabilityMeasure γ] (hl : μ.map g = γ) {Ψ : A × ℝ → ℝ} (hΨ : Measurable Ψ)
    (h : Integrable (fun ω => Ψ (X ω, g ω)) μ) :
    ∫ ω, Ψ (X ω, g ω) ∂μ = ∫ ω, ∫ x, Ψ (X ω, x) ∂γ ∂μ ∧
      Integrable (fun ω => ∫ x, Ψ (X ω, x) ∂γ) μ := by
  have hX' : Measurable X := hX.mono hG le_rfl
  have : IsProbabilityMeasure (μ.map X) := Measure.isProbabilityMeasure_map hX'.aemeasurable
  have hp : μ.map (fun ω => (X ω, g ω)) = (μ.map X).prod γ := by
    rw [← hl]
    have h1 : IndepFun X g μ := by
      rw [IndepFun_iff_Indep]
      exact indep_of_indep_of_le_left hi.symm hX.comap_le
    exact (indepFun_iff_map_prod_eq_prod_map_map hX'.aemeasurable hg.aemeasurable).mp h1
  have h2 : Integrable Ψ ((μ.map X).prod γ) := by
    rw [← hp]
    exact (integrable_map_measure hΨ.aestronglyMeasurable (hX'.prodMk hg).aemeasurable).2 h
  have h3 : ∫ p, Ψ p ∂(μ.map fun ω => (X ω, g ω)) = ∫ ω, Ψ (X ω, g ω) ∂μ :=
    integral_map (hX'.prodMk hg).aemeasurable hΨ.aestronglyMeasurable
  have h4 : ∫ z, ∫ x, Ψ (z, x) ∂γ ∂(μ.map X) = ∫ ω, ∫ x, Ψ (X ω, x) ∂γ ∂μ :=
    integral_map (f := fun z => ∫ x, Ψ (z, x) ∂γ) hX'.aemeasurable
      (hΨ.stronglyMeasurable.integral_prod_right' (ν := γ)).aestronglyMeasurable
  refine ⟨?_, ?_⟩
  · rw [← h3, ← h4, hp]; exact integral_prod _ h2
  · have h5 := h2.integral_prod_left
    exact (integrable_map_measure h5.aestronglyMeasurable hX'.aemeasurable).1 h5
end fresh

/-- Independent centered Gaussian increments `g k` of variance `d k`, with the information `G k`
available before increment `k`. -/
structure Walk {Ω : Type*} [mΩ : MeasurableSpace Ω] (μ : Measure Ω) (N : ℕ) (d : ℕ → ℝ≥0) where
  G : ℕ → MeasurableSpace Ω
  mono : Monotone G
  le : ∀ k, G k ≤ mΩ
  g : ℕ → Ω → ℝ
  gm : ∀ k < N, Measurable[G (k + 1)] (g k)
  gl : ∀ k < N, μ.map (g k) = gau (d k)
  gi : ∀ k < N, Indep (MeasurableSpace.comap (g k) inferInstance) (G k) μ

/-- Backward recursion over the steps `k, …, k + c - 1`. -/
def run (l : ℕ → ℝ) (d : ℕ → ℝ≥0) (f : ℝ → ℝ) : ℕ → ℕ → ℝ → ℝ
  | _, 0 => f
  | k, c + 1 => back (l k) (d k) (run l d f (k + 1) c)

lemma run_short {l : ℕ → ℝ} (hl : ∀ k, 0 ≤ l k) (d : ℕ → ℝ≥0) {f : ℝ → ℝ} (h : Short f) (c : ℕ) :
    ∀ k, Short (run l d f k c) := by
  induction c with
  | zero => exact fun _ => h
  | succ c ih => exact fun k => back_short (hl k) _ (ih _)

lemma run_even {l : ℕ → ℝ} {d : ℕ → ℝ≥0} {f : ℝ → ℝ} (h : ∀ x, f (-x) = f x) (c : ℕ) :
    ∀ k x, run l d f k c (-x) = run l d f k c x := by
  induction c with
  | zero => exact fun _ => h
  | succ c ih => exact fun k => back_even (ih _)

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} {N : ℕ} {d : ℕ → ℝ≥0}

namespace Walk
variable (W : Walk μ N d)

/-- Controls known before each increment, with a uniform bound. -/
structure Control (w : ℕ → Ω → ℝ) : Prop where
  meas : ∀ k < N, Measurable[W.G k] (w k)
  bdd : ∃ C, ∀ k < N, ∀ ω, |w k ω| ≤ C

/-- The controlled path from `y`. -/
def path (l : ℕ → ℝ) (y : ℝ) (w : ℕ → Ω → ℝ) : ℕ → Ω → ℝ
  | 0 => fun _ => y
  | k + 1 => fun ω => path l y w k ω + l k * d k * w k ω + W.g k ω

variable {W} {l : ℕ → ℝ} {y : ℝ} {w w' : ℕ → Ω → ℝ}

lemma path_succ (k : ℕ) (ω : Ω) :
    W.path l y w (k + 1) ω = W.path l y w k ω + l k * d k * w k ω + W.g k ω := rfl

lemma g_meas {k : ℕ} (hk : k < N) : Measurable (W.g k) := (W.gm k hk).mono (W.le _) le_rfl

lemma path_meas (hw : W.Control w) {k : ℕ} (hk : k ≤ N) : Measurable[W.G k] (W.path l y w k) := by
  induction k with
  | zero => exact measurable_const
  | succ k ih =>
    have h1 := (ih (by omega)).mono (W.mono k.le_succ) le_rfl
    have h2 := (hw.meas k (by omega)).mono (W.mono k.le_succ) le_rfl
    exact (h1.add (h2.const_mul _)).add (W.gm k (by omega))

variable [IsProbabilityMeasure μ]

omit [IsProbabilityMeasure μ] in
lemma g_memLp {k : ℕ} (hk : k < N) : MemLp (W.g k) 2 μ := by
  have h1 : MemLp (id : ℝ → ℝ) 2 (μ.map (W.g k)) := by
    rw [W.gl k hk]; exact memLp_id_gaussianReal' 2 (by norm_num)
  exact (memLp_map_measure_iff aestronglyMeasurable_id (g_meas hk).aemeasurable).1 h1

omit [IsProbabilityMeasure μ] in
lemma g_sq {k : ℕ} (hk : k < N) : ∫ ω, W.g k ω ^ 2 ∂μ = d k := by
  have h1 : ∫ x, x ^ 2 ∂(μ.map (W.g k)) = ∫ ω, W.g k ω ^ 2 ∂μ :=
    integral_map (g_meas hk).aemeasurable (by fun_prop)
  rw [← h1, W.gl k hk]
  have h2 := variance_fun_id_gaussianReal (μ := 0) (v := d k)
  rw [variance_eq_integral measurable_id'.aemeasurable] at h2
  simpa [integral_id_gaussianReal] using h2

lemma control_memLp (hw : W.Control w) {k : ℕ} (hk : k < N) : MemLp (w k) 2 μ := by
  obtain ⟨C, hC⟩ := hw.bdd
  exact MemLp.of_bound ((hw.meas k hk).mono (W.le k) le_rfl).aestronglyMeasurable C
    (Filter.Eventually.of_forall fun ω => hC k hk ω)

lemma path_memLp (hw : W.Control w) {k : ℕ} (hk : k ≤ N) : MemLp (W.path l y w k) 2 μ := by
  induction k with
  | zero => exact memLp_const y
  | succ k ih =>
    exact ((ih (by omega)).add ((control_memLp hw (by omega)).const_mul _)).add
      (g_memLp (by omega))

lemma short_int {F : ℝ → ℝ} (hF : Short F) {Z : Ω → ℝ} (hZ : MemLp Z 2 μ) :
    Integrable (fun ω => F (Z ω)) μ := by
  have hc := hF.cont
  obtain ⟨L, _, h⟩ := hF
  have h1 : Integrable (fun ω => |F 0| + L * |Z ω|) μ :=
    (integrable_const _).add ((hZ.integrable (by norm_num)).abs.const_mul L)
  exact h1.mono' (hc.comp_aestronglyMeasurable hZ.1)
    (Filter.Eventually.of_forall fun ω => h.growth _)

omit [IsProbabilityMeasure μ] in
lemma mul_int {ζ F : Ω → ℝ} (hm : Measurable ζ) (h1 : ∀ ω, |ζ ω| ≤ 1) (hF : Integrable F μ) :
    Integrable (fun ω => ζ ω * F ω) μ :=
  hF.bdd_mul hm.aestronglyMeasurable (Filter.Eventually.of_forall h1)

/-- One step against the logarithmic average, weighted by an earlier event. -/
theorem step_le (hw : W.Control w) (hl : ∀ k, 0 ≤ l k) {k : ℕ} (hk : k < N) {F : ℝ → ℝ}
    (hF : Short F) {ζ : Ω → ℝ} (hζ : Measurable[W.G k] ζ) (h0 : ∀ ω, 0 ≤ ζ ω) (h1 : ∀ ω, ζ ω ≤ 1) :
    ∫ ω, ζ ω * F (W.path l y w (k + 1) ω) ∂μ - l k * d k / 2 * ∫ ω, ζ ω * w k ω ^ 2 ∂μ ≤
      ∫ ω, ζ ω * back (l k) (d k) F (W.path l y w k ω) ∂μ := by
  have hζ' := hζ.mono (W.le k) le_rfl
  have hb : ∀ ω, |ζ ω| ≤ 1 := fun ω => by rw [abs_of_nonneg (h0 ω)]; exact h1 ω
  have hX : Measurable[W.G k] fun ω => (ζ ω, W.path l y w k ω, w k ω) :=
    hζ.prodMk ((path_meas hw hk.le).prodMk (hw.meas k hk))
  have i1 := mul_int hζ' hb (short_int (μ := μ) hF (path_memLp (l := l) (y := y) hw hk))
  have hc := hF.cont.measurable
  obtain ⟨e1, i2⟩ := fresh (W.le k) hX (g_meas hk) (W.gi k hk) (W.gl k hk)
    (Ψ := fun p : (ℝ × ℝ × ℝ) × ℝ => p.1.1 * F (p.1.2.1 + l k * d k * p.1.2.2 + p.2))
    (by fun_prop) i1
  have e2 : ∀ ω, ∫ x, ζ ω * F (W.path l y w k ω + l k * d k * w k ω + x) ∂(gau (d k)) =
      ζ ω * heat (d k) F (W.path l y w k ω + l k * d k * w k ω) := fun ω => by
    rw [integral_const_mul]; rfl
  simp only [e2] at e1 i2
  have i3 : Integrable (fun ω => ζ ω * w k ω ^ 2) μ :=
    mul_int hζ' hb (control_memLp hw hk).integrable_sq
  have i4 : Integrable (fun ω => ζ ω * back (l k) (d k) F (W.path l y w k ω)) μ :=
    mul_int hζ' hb (short_int (back_short (hl k) _ hF) (path_memLp hw hk.le))
  have e3 : ∫ ω, ζ ω * F (W.path l y w (k + 1) ω) ∂μ =
    ∫ ω, ζ ω * heat (d k) F (W.path l y w k ω + l k * d k * w k ω) ∂μ := e1
  rw [e3, ← integral_const_mul, ← integral_sub i2 (i3.const_mul _)]
  refine integral_mono (i2.sub (i3.const_mul _)) i4 fun ω => ?_
  have := mul_le_mul_of_nonneg_left (steer_le hF (hl k) (d k) (W.path l y w k ω) (w k ω)) (h0 ω)
  simp only
  nlinarith

/-- **Verification.** The reward collected after step `k` is at most the recursion. -/
theorem verify (hw : W.Control w) (hl : ∀ k, 0 ≤ l k) {f : ℝ → ℝ} (hf : Short f) (c : ℕ) :
    ∀ k, k + c ≤ N → ∀ {ζ : Ω → ℝ}, Measurable[W.G k] ζ → (∀ ω, 0 ≤ ζ ω) → (∀ ω, ζ ω ≤ 1) →
    ∫ ω, ζ ω * f (W.path l y w (k + c) ω) ∂μ -
      ∑ i ∈ Finset.Ico k (k + c), l i * d i / 2 * ∫ ω, ζ ω * w i ω ^ 2 ∂μ ≤
      ∫ ω, ζ ω * run l d f k c (W.path l y w k ω) ∂μ := by
  induction c with
  | zero => intro k _ ζ _ _ _; simp [run]
  | succ c ih =>
    intro k hk ζ hζ h0 h1
    have a1 := ih (k + 1) (by omega) (hζ.mono (W.mono k.le_succ) le_rfl) h0 h1
    have a2 := step_le (l := l) (y := y) hw hl (by omega : k < N) (run_short hl d hf c (k + 1))
      hζ h0 h1
    have e : k + 1 + c = k + (c + 1) := by ring
    rw [e] at a1
    rw [← Finset.sum_Ioo_add_eq_sum_Ico (by omega : k < k + (c + 1)),
      show Finset.Ioo k (k + (c + 1)) = Finset.Ico (k + 1) (k + (c + 1)) from rfl]
    rw [show run l d f k (c + 1) = back (l k) (d k) (run l d f (k + 1) c) from rfl]
    linarith

/-- The reward of a control over all steps. -/
def reward (W : Walk μ N d) (l : ℕ → ℝ) (f : ℝ → ℝ) (y : ℝ) (w : ℕ → Ω → ℝ) : ℝ :=
  ∫ ω, f (W.path l y w N ω) ∂μ - ∑ i ∈ Finset.range N, l i * d i / 2 * ∫ ω, w i ω ^ 2 ∂μ

theorem reward_le (hw : W.Control w) (hl : ∀ k, 0 ≤ l k) {f : ℝ → ℝ} (hf : Short f) :
    W.reward l f y w ≤ run l d f 0 N y := by
  have := verify (l := l) (y := y) hw hl hf N 0 (by omega) (ζ := fun _ => 1) measurable_const
    (by simp) (by simp)
  simp only [one_mul, zero_add] at this
  rw [reward, Finset.range_eq_Ico]
  refine this.trans (le_of_eq ?_)
  simp [path]

omit [IsProbabilityMeasure μ] in
lemma g_mean {k : ℕ} (hk : k < N) : ∫ ω, W.g k ω ∂μ = 0 := by
  have h1 : ∫ x, x ∂(μ.map (W.g k)) = ∫ ω, W.g k ω ∂μ :=
    integral_map (g_meas hk).aemeasurable (by fun_prop)
  rw [← h1, W.gl k hk, integral_id_gaussianReal]

/-- Mean of a controlled path. -/
lemma path_mean (hw : W.Control w) {k : ℕ} (hk : k ≤ N) :
    ∫ ω, W.path l y w k ω ∂μ = y + ∑ i ∈ Finset.range k, l i * d i * ∫ ω, w i ω ∂μ := by
  induction k with
  | zero => simp [path]
  | succ k ih =>
    have i1 := (path_memLp (l := l) (y := y) hw (by omega : k ≤ N)).integrable (by norm_num)
    have i2 := ((control_memLp hw (by omega : k < N)).integrable (by norm_num)).const_mul
      (l k * d k)
    have i3 := (g_memLp (W := W) (by omega : k < N)).integrable (by norm_num)
    have e : ∫ ω, W.path l y w (k + 1) ω ∂μ =
        ∫ ω, W.path l y w k ω + l k * d k * w k ω ∂μ + ∫ ω, W.g k ω ∂μ :=
      integral_add (i1.add i2) i3
    rw [e, integral_add i1 i2, ih (by omega), g_mean (by omega),
      integral_const_mul, Finset.sum_range_succ]
    ring

omit [IsProbabilityMeasure μ] in
/-- A shift of the start by a common control. -/
lemma path_shift (t : ℝ) (k : ℕ) (ω : Ω) :
    W.path l (y + t * ∑ i ∈ Finset.range k, l i * d i) (fun i ω => w i ω - t) k ω =
      W.path l y w k ω := by
  have key : ∀ (j : ℕ) (x : ℝ), W.path l x (fun i ω => w i ω - t) j ω =
      W.path l y w j ω + (x - y) - t * ∑ i ∈ Finset.range j, l i * d i := by
    intro j x
    induction j with
    | zero => simp [path]
    | succ j ih => rw [path_succ, path_succ, ih, Finset.sum_range_succ]; ring
  rw [key]; ring

/-- The mean of a controlled path is bounded by the recursion from another start. -/
theorem tilt_le (hw : W.Control w) (hl : ∀ k, 0 ≤ l k) {f : ℝ → ℝ} (hf : Short f) (t : ℝ) :
    W.reward l f 0 w + t * ∫ ω, W.path l 0 w N ω ∂μ ≤
      run l d f 0 N (t * ∑ i ∈ Finset.range N, l i * d i) +
        t ^ 2 / 2 * ∑ i ∈ Finset.range N, l i * d i := by
  have hw' : W.Control fun i ω => w i ω - t := by
    obtain ⟨C, hC⟩ := hw.bdd
    refine ⟨fun k hk => (hw.meas k hk).sub_const t, C + |t|, fun k hk ω => ?_⟩
    exact (abs_sub _ _).trans (add_le_add (hC k hk ω) le_rfl)
  have h1 := reward_le (l := l) (y := 0 + t * ∑ i ∈ Finset.range N, l i * d i) hw' hl hf
  rw [reward] at h1
  simp only [path_shift] at h1
  have e : ∀ i ∈ Finset.range N, l i * d i / 2 * ∫ ω, (w i ω - t) ^ 2 ∂μ =
      l i * d i / 2 * ∫ ω, w i ω ^ 2 ∂μ - t * (l i * d i * ∫ ω, w i ω ∂μ) +
        t ^ 2 / 2 * (l i * d i) := by
    intro i hi
    have hi' := Finset.mem_range.1 hi
    have i1 := (control_memLp hw hi').integrable_sq
    have i2 := (control_memLp hw hi').integrable (by norm_num)
    have : ∀ ω, (w i ω - t) ^ 2 = w i ω ^ 2 - 2 * t * w i ω + t ^ 2 := fun ω => by ring
    simp only [this]
    have i3 := i1.sub (i2.const_mul (2 * t))
    simp only [Pi.sub_def] at i3
    rw [integral_add i3 (integrable_const _), integral_sub i1 (i2.const_mul _),
      integral_const_mul]
    simp; ring
  rw [Finset.sum_congr rfl e, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    ← Finset.mul_sum] at h1
  rw [path_mean hw le_rfl, reward]
  rw [zero_add] at h1 ⊢
  linarith

end Walk

end GaussianRounds

#print axioms GaussianRounds.Walk.verify
#print axioms GaussianRounds.Walk.tilt_le
