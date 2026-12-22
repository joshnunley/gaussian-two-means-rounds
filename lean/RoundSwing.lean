import RoundAhead
import RoundPattern
import Mathlib.Order.Filter.Ultrafilter.Basic
import Mathlib.Topology.Compactness.Compact

/-! From the smoothed absolute value to the absolute value. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal Topology

noncomputable section

namespace GaussianRounds

/-- Gaussian averages of sequences that converge away from the origin. -/
lemma heat_lim {g : ℕ → ℝ → ℝ} {h : ℝ → ℝ} {A c : ℝ} (m : ∀ j, Measurable (g j))
    (b : ∀ j y, |g j y| ≤ A * Real.exp (c * |y|)) (hc : 0 ≤ c)
    (lim : ∀ y, y ≠ 0 → Tendsto (fun j => g j y) atTop (𝓝 (h y))) {d : ℝ≥0} (hd : d ≠ 0) (x : ℝ) :
    Tendsto (fun j => heat d (g j) x) atTop (𝓝 (heat d h x)) := by
  have A0 := Mild.nonneg (b 0)
  refine tendsto_integral_of_dominated_convergence
    (fun z => A * Real.exp (c * |x|) * Real.exp (c * |z|))
    (fun j => ((m j).comp (measurable_const_add x)).aestronglyMeasurable)
    ((int_exp_abs d c).const_mul _) (fun j => Eventually.of_forall fun z => ?_) ?_
  · refine (b j (x + z)).trans ?_
    rw [mul_assoc, ← Real.exp_add, ← mul_add]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2
      (mul_le_mul_of_nonneg_left (abs_add_le _ _) hc)) A0
  · have : NullSingletonClass (gau d) := nullSingletonClass_gaussianReal hd
    filter_upwards [Measure.ae_ne (gau d) (-x)] with z hz
    exact lim _ fun e => hz (by linarith)

/-- Sequences of functions with Lipschitz constant one that converge. -/
structure Near (f : ℕ → ℝ → ℝ) (g : ℝ → ℝ) : Prop where
  lip : ∀ j, Lip 1 (f j)
  lip' : Lip 1 g
  lim : ∀ y, Tendsto (fun j => f j y) atTop (𝓝 (g y))

/-- Bounded sequences that converge away from the origin. -/
structure Nigh (φ : ℕ → ℝ → ℝ) (ψ : ℝ → ℝ) : Prop where
  mea : ∀ j, Measurable (φ j)
  bdd : ∀ j y, |φ j y| ≤ 1
  lim : ∀ y, y ≠ 0 → Tendsto (fun j => φ j y) atTop (𝓝 (ψ y))

variable {f φ : ℕ → ℝ → ℝ} {g ψ : ℝ → ℝ} {l : ℝ} {d : ℝ≥0}

lemma Near.bound (h : Near f g) : ∃ B, 0 ≤ B ∧ ∀ j y, |f j y| ≤ B + |y| := by
  obtain ⟨B, hB⟩ := (Metric.isBounded_range_of_tendsto _ (h.lim 0)).exists_norm_le
  refine ⟨B, (norm_nonneg _).trans (hB _ (mem_range_self 0)), fun j y => ?_⟩
  have h1 := h.lip j y 0
  have h2 : |f j 0| ≤ B := hB _ (mem_range_self j)
  rw [sub_zero, one_mul] at h1
  have := abs_add_le (f j y - f j 0) (f j 0)
  rw [sub_add_cancel] at this
  linarith

lemma Near.exp_bound (h : Near f g) (hl : 0 ≤ l) : ∃ A, 0 ≤ A ∧ ∀ j y,
    |Real.exp (l * f j y)| ≤ A * Real.exp (l * |y|) := by
  obtain ⟨B, _, hB⟩ := h.bound
  refine ⟨Real.exp (l * B), (Real.exp_pos _).le, fun j y => ?_⟩
  rw [abs_of_pos (Real.exp_pos _), ← Real.exp_add, ← mul_add]
  exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left ((le_abs_self _).trans (hB j y)) hl)

lemma Near.exp_lim (h : Near f g) (hl : 0 ≤ l) (hd : d ≠ 0) (x : ℝ) :
    Tendsto (fun j => heat d (fun y => Real.exp (l * f j y)) x) atTop
      (𝓝 (heat d (fun y => Real.exp (l * g y)) x)) := by
  obtain ⟨A, _, hA⟩ := h.exp_bound hl
  exact heat_lim (fun j => ((h.lip j).short.cont.measurable.const_mul l).exp) hA hl
    (fun y _ => ((h.lim y).const_mul l).rexp) hd x

lemma Near.back (h : Near f g) (hl : 0 ≤ l) (hd : d ≠ 0) :
    Near (fun j => back l d (f j)) (back l d g) := by
  refine ⟨fun j => back_lip hl d (h.lip j), back_lip hl d h.lip', fun y => ?_⟩
  unfold GaussianRounds.back
  split_ifs with h0
  · obtain ⟨B, hB0, hB⟩ := h.bound
    refine heat_lim (A := B + 1) (c := 1) (fun j => (h.lip j).short.cont.measurable) (fun j y => ?_)
      zero_le_one (fun y _ => h.lim y) hd y
    refine (hB j y).trans ?_
    have := Real.add_one_le_exp |y|
    have := abs_nonneg y
    rw [one_mul]
    nlinarith
  · exact ((h.exp_lim hl hd y).log (heat_exp_pos h.lip'.short l d y).ne').const_mul _

lemma Nigh.tilt (k : Nigh φ ψ) (h : Near f g) (hl : 0 ≤ l) (hd : d ≠ 0) :
    Nigh (fun j => tilt l d (f j) (φ j)) (tilt l d g ψ) ∧
      ∀ y, Tendsto (fun j => tilt l d (f j) (φ j) y) atTop (𝓝 (tilt l d g ψ y)) := by
  obtain ⟨A, hA0, hA⟩ := h.exp_bound hl
  have lim : ∀ y, Tendsto (fun j => GaussianRounds.tilt l d (f j) (φ j) y) atTop
      (𝓝 (GaussianRounds.tilt l d g ψ y)) := fun y => by
    refine Tendsto.div ?_ (h.exp_lim hl hd y) (heat_exp_pos h.lip'.short l d y).ne'
    refine heat_lim (A := A) (c := l) (fun j => (k.mea j).mul
      ((h.lip j).short.cont.measurable.const_mul l).exp) (fun j y => ?_) hl
      (fun y hy => (k.lim y hy).mul ((h.lim y).const_mul l).rexp) hd y
    change |φ j y * Real.exp (l * f j y)| ≤ _
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (k.bdd j y)).trans (hA j y)
  have fl : ∀ j, Flat (φ j) := fun j => ⟨k.mea j, 1, k.bdd j⟩
  exact ⟨⟨fun j => ((fl j).tilt (h.lip j).short hd).1, fun j => tilt_abs (h.lip j).short
    (fl j).mild (k.bdd j), fun y _ => lim y⟩, lim⟩

lemma Near.runs {l : ℕ → ℝ} {d : ℕ → ℝ≥0} (hl : ∀ i, 0 ≤ l i) (hd : ∀ i, d i ≠ 0) (h : Near f g)
    (n : ℕ) : ∀ k, Near (fun j => run l d (f j) k n) (run l d g k n) := by
  induction n with
  | zero => exact fun _ => h
  | succ n ih => exact fun k => (ih (k + 1)).back (hl k) (hd k)

lemma Nigh.pulls {l : ℕ → ℝ} {d : ℕ → ℝ≥0} (hl : ∀ i, 0 ≤ l i) (hd : ∀ i, d i ≠ 0) (h : Near f g)
    (k : Nigh φ ψ) (n : ℕ) : ∀ i, Nigh (fun j => pull l d (f j) (φ j) i n) (pull l d g ψ i n) := by
  induction n with
  | zero => exact fun _ => k
  | succ n ih => exact fun i => ((ih (i + 1)).tilt (h.runs hl hd n (i + 1)) (hl i) (hd i)).1

/-- Convergence of the mean square slope inside a step. -/
lemma inner_lim {l : ℕ → ℝ} {d : ℕ → ℝ≥0} {m : ℝ} {D s : ℝ≥0} (hl : ∀ i, 0 ≤ l i)
    (hd : ∀ i, d i ≠ 0) (hm : 0 ≤ m) (h : Near f g) (k : Nigh φ ψ) (hs : s ≠ 0) (hs' : s < D)
    (n : ℕ) : Tendsto (fun j => inner l d n m D (f j) (φ j) s) atTop (𝓝 (inner l d n m D g ψ s)) := by
  have hD : D - s ≠ 0 := (tsub_pos_of_lt hs').ne'
  have D0 : D ≠ 0 := (pos_iff_ne_zero.2 hs |>.trans hs').ne'
  have k1 := (k.tilt h hm hD).1
  have k2 : Nigh (fun j x => tilt m (D - s) (f j) (φ j) x ^ 2) (fun x => tilt m (D - s) g ψ x ^ 2) :=
    ⟨fun j => (k1.mea j).pow_const 2, fun j y => by
      rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) (k1.bdd j y), fun y hy => (k1.lim y hy).pow 2⟩
  obtain ⟨k3, k4⟩ := k2.tilt (h.back hm hD) hm hs
  unfold inner
  cases n with
  | zero => exact k4 0
  | succ n =>
    have h' := h.back (l := m) (d := D) hm D0
    exact ((k3.pulls hl hd h' n 1).tilt (h'.runs hl hd n 1) (hl 0) (hd 0)).2 0

lemma near_sabs {r : ℕ → ℝ} (h0 : ∀ j, 0 < r j) (hr : Tendsto r atTop atTop) :
    Near (fun j => sabs (r j)) fun x => |x| := by
  refine ⟨fun j => sabs_lip (h0 j), lip_abs, fun y => ?_⟩
  have lim : Tendsto (fun j => |y| + (r j)⁻¹ * Real.log 2) atTop (𝓝 |y|) := by
    simpa using ((tendsto_inv_atTop_zero.comp hr).mul_const (Real.log 2)).const_add |y|
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds lim
    (fun j => (sabs_near (h0 j) y).1) fun j => (sabs_near (h0 j) y).2

lemma th_near {r x : ℝ} (hr : 0 < r) (hx : 0 < x) : |th r x - 1| ≤ 2 * (r * x)⁻¹ := by
  have y0 : 0 < r * x := by positivity
  have c := Real.cosh_pos (r * x)
  have e : th r x - 1 = -(Real.exp (-(r * x)) / Real.cosh (r * x)) := by
    unfold th
    rw [← Real.cosh_sub_sinh]; field_simp; ring
  rw [e, abs_neg, abs_of_pos (by positivity), div_le_iff₀ c]
  have h1 : Real.exp (-(r * x)) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  have h2 : r * x ≤ 2 * Real.cosh (r * x) := by
    rw [Real.cosh_eq]
    have := Real.add_one_le_exp (r * x)
    have := Real.exp_pos (-(r * x))
    linarith
  refine h1.trans ?_
  have h3 := mul_le_mul_of_nonneg_left h2 (inv_pos.2 y0).le
  rw [inv_mul_cancel₀ y0.ne'] at h3
  linarith

lemma nigh_th {r : ℕ → ℝ} (h0 : ∀ j, 0 < r j) (hr : Tendsto r atTop atTop) :
    Nigh (fun j => th (r j)) sgn := by
  have key : ∀ y, 0 < y → Tendsto (fun j => th (r j) y) atTop (𝓝 1) := fun y hy => by
    refine tendsto_iff_norm_sub_tendsto_zero.2 ?_
    have lim : Tendsto (fun j => 2 * (r j * y)⁻¹) atTop (𝓝 0) := by
      simpa using (tendsto_inv_atTop_zero.comp (hr.atTop_mul_const hy)).const_mul 2
    exact squeeze_zero (fun _ => norm_nonneg _) (fun j => th_near (h0 j) hy) lim
  refine ⟨fun j => (continuous_iff_continuousAt.2 fun x =>
    (th_deriv (r j) x).continuousAt).measurable, fun j y => (th_abs (r j) y).le, fun y hy => ?_⟩
  rcases lt_or_gt_of_ne hy with h | h
  · have := (key (-y) (by linarith)).neg
    simp only [th_neg, neg_neg] at this
    rwa [sgn, if_neg (by linarith)]
  · rw [sgn, if_pos h.le]
    exact key y h

/-- **Shape inside a step of constant slope.** Take finitely many constant slopes that are
nonnegative and nondecreasing in time, and one step of slope `m > 0` and length `D`, with `k` steps
before it and `n` steps after it. The mean square slope of the optimal motion from zero minus the
integral of `u ^ 2 / R ^ 2`, where `R` is positive with slope `-m`, increases, then decreases, then
increases. This is the consequence of inequality (8) of the paper that the proofs use. -/
theorem swing {l l' : ℕ → ℝ} {d d' : ℕ → ℝ≥0} {k n : ℕ} {m u : ℝ} {D : ℝ≥0} {q ρ : ℝ → ℝ}
    (hl : ∀ i, 0 ≤ l i) (hl' : ∀ i, 0 ≤ l' i) (mono : ∀ i j, i ≤ j → j < k → l i ≤ l j)
    (mono' : ∀ i j, i ≤ j → j < n → l' i ≤ l' j) (lm : ∀ i < k, l i ≤ m) (ml : ∀ i < n, m ≤ l' i)
    (hd : ∀ i, d i ≠ 0) (hd' : ∀ i, d' i ≠ 0) (hm : 0 < m) (hD : D ≠ 0) (hu : 0 < u)
    (hρ : ∀ s ∈ Ioo (0 : ℝ) D, HasDerivAt ρ (-m) s) (ρ0 : ∀ s ∈ Ioo (0 : ℝ) D, 0 < ρ s)
    (hq : ∀ s ∈ Ioo (0 : ℝ) D, HasDerivAt q (u ^ 2 / ρ s ^ 2) s) : ∃ s1 s2 : ℝ, 0 ≤ s1 ∧ s1 ≤ s2 ∧
      s2 ≤ D ∧ MonotoneOn (fun s => inner l d k m D (run l' d' (fun x => |x|) 0 n)
        (pull l' d' (fun x => |x|) sgn 0 n) s.toNNReal - q s) (Ioo 0 s1) ∧
      AntitoneOn (fun s => inner l d k m D (run l' d' (fun x => |x|) 0 n)
        (pull l' d' (fun x => |x|) sgn 0 n) s.toNNReal - q s) (Ioo s1 s2) ∧
      MonotoneOn (fun s => inner l d k m D (run l' d' (fun x => |x|) 0 n)
        (pull l' d' (fun x => |x|) sgn 0 n) s.toNNReal - q s) (Ioo s2 D) := by
  set r : ℕ → ℝ := fun j => m + ∑ i ∈ Finset.range n, l' i + j
  have S0 : 0 ≤ ∑ i ∈ Finset.range n, l' i := Finset.sum_nonneg fun i _ => hl' i
  have rm : ∀ j, m ≤ r j := fun j => by
    have : (0 : ℝ) ≤ j := j.cast_nonneg
    simp only [r]; linarith
  have rl : ∀ j, ∀ i < n, l' i ≤ r j := fun j i hi => by
    have h1 := Finset.single_le_sum (fun i _ => hl' i) (Finset.mem_range.2 hi)
    have : (0 : ℝ) ≤ j := j.cast_nonneg
    simp only [r]; linarith
  have rt : Tendsto r atTop atTop := tendsto_atTop_add_const_left _ _ tendsto_natCast_atTop_atTop
  have r0 : ∀ j, 0 < r j := fun j => hm.trans_le (rm j)
  have D0 : (0 : ℝ) < D := NNReal.coe_pos.2 (pos_iff_ne_zero.2 hD)
  have near := (near_sabs r0 rt).runs hl' hd' n 0
  have nigh := (nigh_th r0 rt).pulls hl' hd' (near_sabs r0 rt) n 0
  set G : ℝ → ℝ := fun s => inner l d k m D (run l' d' (fun x => |x|) 0 n)
    (pull l' d' (fun x => |x|) sgn 0 n) s.toNNReal
  set E : ℕ → ℝ → ℝ := fun j s => inner l d k m D (run l' d' (sabs (r j)) 0 n)
    (pull l' d' (sabs (r j)) (th (r j)) 0 n) s.toNNReal
  set 𝓤 : Filter ℕ := (hyperfilter ℕ : Filter ℕ)
  have le : 𝓤 ≤ atTop := Nat.hyperfilter_le_atTop
  have lim : ∀ s ∈ Ioo (0 : ℝ) D, Tendsto (fun j => E j s - q s) 𝓤 (𝓝 (G s - q s)) := fun s hs =>
    ((inner_lim hl hd hm.le near nigh (Real.toNNReal_pos.2 hs.1).ne'
      ((Real.toNNReal_lt_iff_lt_coe hs.1.le).2 hs.2) k).sub_const _).mono_left le
  have pick : ∀ j, ∃ s1 s2 : ℝ, 0 ≤ s1 ∧ s1 ≤ s2 ∧ s2 ≤ D ∧
      MonotoneOn (fun s => E j s - q s) (Ioo 0 s1) ∧ AntitoneOn (fun s => E j s - q s) (Ioo s1 s2) ∧
        MonotoneOn (fun s => E j s - q s) (Ioo s2 D) := fun j => by
    obtain ⟨M, M1, M2, hM⟩ := smooth_curved (k := k) (D := D) hl hl' mono mono' lm ml hd hd' hm (rm j)
      (rl j)
    exact pattern D0 hm hu (fun s hs => (hM s hs).1) (fun s hs => (hM s hs).2.1)
      (fun s hs => (hM s hs).2.2.1) (fun s hs => (hM s hs).2.2.2.1) (fun s hs => (hM s hs).2.2.2.2)
      hρ ρ0 hq
  choose σ1 σ2 g1 g12 g2 p1 p2 p3 using pick
  have ul : ∀ σ : ℕ → ℝ, (∀ i, σ i ∈ Icc (0 : ℝ) D) → ∃ x ∈ Icc (0 : ℝ) D, Tendsto σ 𝓤 (𝓝 x) :=
    fun σ hσ => by
      obtain ⟨x, hx, hl⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := D)).ultrafilter_le_nhds
        ((hyperfilter ℕ).map σ) (by
          rw [le_principal_iff]
          change Icc (0 : ℝ) D ∈ Filter.map σ (hyperfilter ℕ : Filter ℕ)
          exact mem_map.2 (Eventually.of_forall hσ))
      exact ⟨x, hx, hl⟩
  obtain ⟨s1, m1, l1⟩ := ul σ1 fun i => ⟨g1 i, (g12 i).trans (g2 i)⟩
  obtain ⟨s2, m2, l2⟩ := ul σ2 fun i => ⟨(g1 i).trans (g12 i), g2 i⟩
  refine ⟨s1, s2, m1.1, le_of_tendsto_of_tendsto l1 l2 (Eventually.of_forall g12), m2.2,
    fun x hx y hy hxy => ?_, fun x hx y hy hxy => ?_, fun x hx y hy hxy => ?_⟩
  · refine le_of_tendsto_of_tendsto (lim x ⟨hx.1, hx.2.trans_le m1.2⟩)
      (lim y ⟨hy.1, hy.2.trans_le m1.2⟩) ?_
    filter_upwards [l1.eventually (lt_mem_nhds hy.2)] with j hj
    exact p1 j ⟨hx.1, hxy.trans_lt hj⟩ ⟨hy.1, hj⟩ hxy
  · have x0 := m1.1.trans_lt hx.1
    have yD := hy.2.trans_le m2.2
    refine le_of_tendsto_of_tendsto (lim y ⟨x0.trans_le hxy, yD⟩) (lim x ⟨x0, hxy.trans_lt yD⟩) ?_
    filter_upwards [l1.eventually (gt_mem_nhds hx.1), l2.eventually (lt_mem_nhds hy.2)] with j h1 h2
    exact p2 j ⟨h1, hxy.trans_lt h2⟩ ⟨h1.trans_le hxy, h2⟩ hxy
  · have x0 := m2.1.trans_lt hx.1
    refine le_of_tendsto_of_tendsto (lim x ⟨x0, hx.2⟩) (lim y ⟨x0.trans_le hxy, hy.2⟩) ?_
    filter_upwards [l2.eventually (gt_mem_nhds hx.1)] with j h1
    exact p3 j ⟨h1, hx.2⟩ ⟨h1.trans_le hxy, hy.2⟩ hxy

end GaussianRounds

#print axioms GaussianRounds.swing
