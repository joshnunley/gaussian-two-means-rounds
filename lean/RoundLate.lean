import RoundGroup
import RoundGather

/-! The last steps of the walk contribute almost nothing to the score of a nearly optimal sign: the
sign is decided before, except near zero, where the walk seldom is. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal Topology Interval ENNReal

set_option linter.unusedSectionVars false

noncomputable section

namespace GaussianRounds

/-- Fourth moment of the standard Gaussian law. -/
def kurt : ℝ := ∫ z, z ^ 4 ∂(gau 1)

lemma kurt_nonneg : 0 ≤ kurt := integral_nonneg fun z => by positivity

namespace Walk
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} {N : ℕ} {d : ℕ → ℝ≥0}
  {W : Walk μ N d} [IsProbabilityMeasure μ] {S S' Y : Ω → ℝ}

omit [IsProbabilityMeasure μ] in
lemma pos_drop {j : ℕ} (hj : j ≤ N) (ω : Ω) : W.pos N ω - W.pos j ω = (W.drop j).pos (N - j) ω := by
  have a := Finset.sum_range_add (fun i => W.g i ω) j (N - j)
  rw [Nat.add_sub_cancel' hj] at a
  simp only [pos, drop]
  linarith

/-- The later steps have mean zero given the earlier ones. -/
lemma pos_zero {ζ : Ω → ℝ} (hm : Measurable[W.G 0] ζ) (hζ : ∀ ω, |ζ ω| ≤ 1) {k : ℕ} (hk : k ≤ N) :
    ∫ ω, ζ ω * W.pos k ω ∂μ = 0 := by
  have mζ : Measurable ζ := hm.mono (W.le 0) le_rfl
  induction k with
  | zero => simp [pos]
  | succ k ih =>
    have hk' : k < N := by omega
    have i1 := mul_int mζ hζ ((pos_memLp (W := W) hk'.le).integrable (by norm_num))
    have i2 := mul_int mζ hζ ((g_memLp (W := W) hk').integrable (by norm_num))
    have z : ∫ ω, ζ ω * W.g k ω ∂μ = 0 := by
      have a := (fresh (W.le k) (hm.mono (W.mono k.zero_le) le_rfl) (g_meas hk') (W.gi k hk')
        (W.gl k hk') (Ψ := fun q : ℝ × ℝ => q.1 * q.2) (by fun_prop) i2).1
      rw [a]
      have : ∀ ω, ∫ x, ζ ω * x ∂(gau (d k)) = 0 := fun ω => by
        rw [integral_const_mul]; simp [gau]
      simp only [this, integral_zero]
    have e : ∀ ω, ζ ω * W.pos (k + 1) ω = ζ ω * W.pos k ω + ζ ω * W.g k ω := fun ω => by
      simp only [pos, Finset.sum_range_succ]; ring
    simp only [e]
    rw [integral_add i1 i2, ih (by omega), z, add_zero]

/-- Fourth moment of the walk. -/
lemma pos_four {k : ℕ} (hk : k ≤ N) : Integrable (fun ω => W.pos k ω ^ 4) μ ∧
    ∫ ω, W.pos k ω ^ 4 ∂μ = (∑ i ∈ Finset.range k, (d i : ℝ)) ^ 2 * kurt := by
  have mk : Measurable (W.pos k) := (pos_meas (W := W) hk).mono (W.le k) le_rfl
  have l := pos_law (W := W) hk
  set v := ∑ i ∈ Finset.range k, d i
  have m4 : Mild fun x : ℝ => x ^ 4 := by
    have := (Mild.id.sq).sq
    simpa only [← pow_mul] using this
  have i := m4.int v
  rw [← l] at i
  refine ⟨(integrable_map_measure (by fun_prop) mk.aemeasurable).1 i, ?_⟩
  have a : ∫ x, x ^ 4 ∂(μ.map (W.pos k)) = ∫ ω, W.pos k ω ^ 4 ∂μ :=
    integral_map mk.aemeasurable (by fun_prop)
  have b := heat_scale v (F := fun x => x ^ 4) (by fun_prop) 0
  unfold heat at b
  simp only [zero_add] at b
  rw [← a, l, b]
  have e : ∀ z : ℝ, (√(v : ℝ) * z) ^ 4 = (∑ i ∈ Finset.range k, (d i : ℝ)) ^ 2 * z ^ 4 := fun z => by
    have : √(v : ℝ) ^ 2 = ∑ i ∈ Finset.range k, (d i : ℝ) := by
      rw [Real.sq_sqrt (NNReal.coe_nonneg v)]; simp only [v]; push_cast; rfl
    rw [mul_pow, show √(v : ℝ) ^ 4 = (√(v : ℝ) ^ 2) ^ 2 by ring, this]
  simp only [e]
  rw [integral_const_mul]; rfl

/-- Error of the prediction. -/
lemma pred_err (hS : W.Sign S) (j : ℕ) : ∫ ω, (S ω - W.pred S j ω) ^ 2 ∂μ = 1 - W.Gam S j ∧
    Integrable (fun ω => (S ω - W.pred S j ω) ^ 2) μ := by
  have a := pred_test hS (pred_meas (W := W) S j) (pred_le S j)
  have i1 := pred_sq_i (W := W) S j
  have i2 := (pred_int (W := W) S j hS.int).const_mul 2
  have e : ∀ ω, (S ω - W.pred S j ω) ^ 2 = 1 - 2 * (W.pred S j ω * S ω) + W.pred S j ω ^ 2 := fun ω => by
    have := hS.sq ω; ring_nf; rw [this]; ring
  have i3 : Integrable (fun ω => 1 - 2 * (W.pred S j ω * S ω)) μ := (integrable_const _).sub i2
  refine ⟨?_, (i3.add i1).congr (Eventually.of_forall fun ω => (e ω).symm)⟩
  simp only [e]
  rw [integral_add i3 i1, integral_sub (integrable_const _) i2, integral_const_mul, a]
  have q : ∫ ω, W.pred S j ω * W.pred S j ω ∂μ = W.Gam S j := by simp only [Gam, pow_two]
  have q' : ∫ ω, W.pred S j ω ^ 2 ∂μ = W.Gam S j := rfl
  rw [q, q']; simp; ring

/-- Predictions have the least error. -/
lemma pred_best (hS : W.Sign S) {j : ℕ} {ζ : Ω → ℝ} (hm : Measurable[W.G j] ζ) (hζ : ∀ ω, |ζ ω| ≤ 1) :
    1 - W.Gam S j ≤ ∫ ω, (S ω - ζ ω) ^ 2 ∂μ := by
  have mζ := hm.mono (W.le j) le_rfl
  have a := pred_test hS hm hζ
  have i1 := (mul_int mζ hζ hS.int).const_mul 2
  have iζ : Integrable ζ μ := Integrable.of_bound mζ.aestronglyMeasurable 1 (Eventually.of_forall hζ)
  have i2 : Integrable (fun ω => ζ ω ^ 2) μ :=
    (mul_int mζ hζ iζ).congr (Eventually.of_forall fun ω => (pow_two _).symm)
  have i3 := mul_int mζ hζ (pred_i (W := W) S j)
  have i4 : Integrable (fun ω => 1 - 2 * (ζ ω * S ω)) μ := (integrable_const _).sub i1
  have e : ∀ ω, (S ω - ζ ω) ^ 2 = 1 - 2 * (ζ ω * S ω) + ζ ω ^ 2 := fun ω => by
    have := hS.sq ω; ring_nf; rw [this]; ring
  simp only [e]
  rw [integral_add i4 i2, integral_sub (integrable_const _) i1, integral_const_mul, a]
  have b : 0 ≤ ∫ ω, (ζ ω - W.pred S j ω) ^ 2 ∂μ := integral_nonneg fun ω => sq_nonneg _
  have e2 : ∀ ω, (ζ ω - W.pred S j ω) ^ 2 = ζ ω ^ 2 - 2 * (ζ ω * W.pred S j ω) + W.pred S j ω ^ 2 :=
    fun ω => by ring
  have i5 : Integrable (fun ω => ζ ω ^ 2 - 2 * (ζ ω * W.pred S j ω)) μ := i2.sub (i3.const_mul 2)
  simp only [e2] at b
  rw [integral_add i5 (pred_sq_i S j), integral_sub i2 (i3.const_mul 2), integral_const_mul] at b
  have q' : ∫ ω, W.pred S j ω ^ 2 ∂μ = W.Gam S j := rfl
  rw [q'] at b
  simp only [integral_const, probReal_univ, one_smul]
  linarith

variable {j : ℕ} {ε τ : ℝ}

/-- A sign that is decided early is well predicted. -/
theorem early_Gam (hj : j ≤ N) (hS : W.Sign S) (hY : Measurable[W.G j] Y) (hε : 0 < ε)
    (hsg : ∀ ω, ε < |Y ω| → |W.pos N ω - W.pos j ω| < ε / 2 → S' ω = sgn (Y ω))
    (hτ : ∑ i ∈ Finset.range (N - j), (d (j + i) : ℝ) = τ) :
    1 - W.Gam S j ≤ 4 * (μ.real {ω | S ω ≠ S' ω} + μ.real {ω | |Y ω| ≤ ε} + 4 * τ / ε ^ 2) := by
  have mY := hY.mono (W.le j) le_rfl
  have ms : Measurable[W.G j] fun ω => sgn (Y ω) := nice_abs.mono.measurable.comp hY
  refine (pred_best hS ms fun ω => nice_abs.bdd _).trans ?_
  set Δ : Ω → ℝ := fun ω => W.pos N ω - W.pos j ω with hΔ
  have eΔ : Δ = (W.drop j).pos (N - j) := funext fun ω => pos_drop hj ω
  obtain ⟨m2, m1, e2⟩ := pos_sq (W.drop j) (k := N - j) le_rfl
  rw [← eΔ] at m2 e2
  have iΔ := m2.integrable_sq
  have mΔ : Measurable Δ := by rw [eΔ]; exact m1.mono ((W.drop j).le _) le_rfl
  set A := {ω | S ω ≠ S' ω}
  set B := {ω | |Y ω| ≤ ε}
  have mB : MeasurableSet B := measurableSet_le (by fun_prop) measurable_const
  have mD : MeasurableSet {ω | S ω ≠ sgn (Y ω)} :=
    (measurableSet_eq_fun hS.meas' (nice_abs.mono.measurable.comp mY)).compl
  have e : ∀ ω, (S ω - sgn (Y ω)) ^ 2 = 4 * {ω | S ω ≠ sgn (Y ω)}.indicator (fun _ => (1 : ℝ)) ω := fun ω => by
    by_cases h : S ω = sgn (Y ω)
    · rw [indicator_of_notMem (by simpa using h), h]; ring
    · rw [indicator_of_mem h]
      rcases hS.val ω with a | a <;> rcases sgn_val (Y ω) with b | b <;> rw [a, b] at h ⊢ <;>
        first | exact absurd rfl h | norm_num
  simp only [e]
  have e3 : ∫ ω, {ω | S ω ≠ sgn (Y ω)}.indicator (fun _ => (1 : ℝ)) ω ∂μ = μ.real {ω | S ω ≠ sgn (Y ω)} :=
    integral_indicator_one mD
  rw [integral_const_mul, e3]
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  have sub : {ω | S ω ≠ sgn (Y ω)} ⊆ A ∪ B ∪ {ω | (ε / 2) ^ 2 ≤ Δ ω ^ 2} := fun ω hω => by
    by_contra hc
    simp only [mem_union, not_or] at hc
    obtain ⟨⟨c1, c2⟩, c3⟩ := hc
    have c1' : S ω = S' ω := not_not.1 c1
    refine hω (c1'.trans (hsg ω (not_le.1 c2) ?_))
    have : Δ ω ^ 2 < (ε / 2) ^ 2 := not_le.1 c3
    exact abs_lt_of_sq_lt_sq this (by positivity)
  refine (measureReal_mono sub).trans ((measureReal_union_le _ _).trans
    (add_le_add (measureReal_union_le _ _) ?_))
  have ch := mul_meas_ge_le_integral_of_nonneg (μ := μ) (Eventually.of_forall fun ω => sq_nonneg (Δ ω))
    iΔ ((ε / 2) ^ 2)
  have e2' : ∫ ω, Δ ω ^ 2 ∂μ = τ := e2.trans hτ
  rw [e2'] at ch
  rw [le_div_iff₀ (by positivity)]
  linarith

/-- **The last steps contribute little.** -/
theorem last_part (hj : j ≤ N) (hS : W.Sign S) (hS' : W.Sign S') (hY : Measurable[W.G j] Y) (hε : 0 < ε)
    (hsg : ∀ ω, ε < |Y ω| → |W.pos N ω - W.pos j ω| < ε / 2 → S' ω = sgn (Y ω))
    (hτ : ∑ i ∈ Finset.range (N - j), (d (j + i) : ℝ) = τ) {a : ℝ} (ha : 0 < a) :
    |∫ ω, S ω * (W.pos N ω - W.pos j ω) ∂μ| ≤ a / 2 * (1 - W.Gam S j) +
      1 / (2 * a) * (τ * μ.real {ω | |Y ω| ≤ ε}) + 1 / (2 * a) * (4 * μ.real {ω | S ω ≠ S' ω}) +
      a / 2 * τ + 16 / ε ^ 3 * (τ ^ 2 * kurt) := by
  have mY := hY.mono (W.le j) le_rfl
  have ms : Measurable[W.G j] fun ω => sgn (Y ω) := nice_abs.mono.measurable.comp hY
  set Δ : Ω → ℝ := fun ω => W.pos N ω - W.pos j ω with hΔ
  have eΔ : Δ = (W.drop j).pos (N - j) := funext fun ω => pos_drop hj ω
  obtain ⟨m2, m1, e2⟩ := pos_sq (W.drop j) (k := N - j) le_rfl
  obtain ⟨i4, e4⟩ := pos_four (W := W.drop j) (k := N - j) le_rfl
  have w := fun {ζ : Ω → ℝ} h0 h1 h2 => pos_weight (W := W.drop j) (k := N - j) (ζ := ζ) h0 h1 h2 le_rfl
  have z := fun {ζ : Ω → ℝ} h0 h1 => pos_zero (W := W.drop j) (k := N - j) (ζ := ζ) h0 h1 le_rfl
  rw [← eΔ] at m2 e2 i4 e4 w z
  rw [hτ] at e2 e4 w
  set B := {ω | |Y ω| ≤ ε}
  have m0 : MeasurableSet {x : ℝ | |x| ≤ ε} := measurableSet_le (by fun_prop) measurable_const
  have mB' : MeasurableSet[W.G j] B := hY m0
  have mB : MeasurableSet B := W.le j _ mB'
  set ζ : Ω → ℝ := B.indicator fun _ => 1
  have mζ : Measurable[W.G j] ζ := (@measurable_const _ _ _ (W.G j) _).indicator mB'
  have ζ0 : ∀ ω, 0 ≤ ζ ω := fun ω => indicator_nonneg (fun _ _ => zero_le_one) ω
  have ζ1 : ∀ ω, ζ ω ≤ 1 := fun ω => indicator_le_self' (fun _ _ => zero_le_one) ω
  have iζ : ∫ ω, ζ ω ∂μ = μ.real B := integral_indicator_one mB
  have wζ := w (ζ := ζ) mζ ζ0 ζ1
  rw [iζ] at wζ
  -- the early guess
  set ξ : Ω → ℝ := fun ω => ζ ω * W.pred S j ω + (1 - ζ ω) * sgn (Y ω)
  have mξ : Measurable[W.G j] ξ :=
    (mζ.mul (pred_meas S j)).add (((@measurable_const _ _ _ (W.G j) (1 : ℝ)).sub mζ).mul ms)
  have ξ1 : ∀ ω, |ξ ω| ≤ 1 := fun ω => by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg (ζ0 ω), abs_of_nonneg (sub_nonneg.2 (ζ1 ω))]
    have a1 := mul_le_mul_of_nonneg_left (pred_le (W := W) S j ω) (ζ0 ω)
    have a2 := mul_le_mul_of_nonneg_left (nice_abs.bdd (Y ω)) (sub_nonneg.2 (ζ1 ω))
    linarith
  have zξ := z (ζ := ξ) mξ ξ1
  have iΔ : Integrable Δ μ := m2.integrable (by norm_num)
  have iSΔ : Integrable (fun ω => S ω * Δ ω) μ := sign_int hS iΔ
  have iξΔ : Integrable (fun ω => ξ ω * Δ ω) μ := mul_int (mξ.mono (W.le j) le_rfl) ξ1 iΔ
  have e5 : ∫ ω, S ω * Δ ω ∂μ = ∫ ω, (S ω * Δ ω - ξ ω * Δ ω) ∂μ := by
    rw [integral_sub iSΔ iξΔ, zξ, sub_zero]
  obtain ⟨p1, p2⟩ := pred_err hS j
  have s1 := sign_sq hS hS'
  have s2 : Integrable (fun ω => (S ω - S' ω) ^ 2) μ := by
    refine Integrable.of_bound ((hS.meas'.sub hS'.meas').pow_const 2).aestronglyMeasurable 4
      (Eventually.of_forall fun ω => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    rcases hS.val ω with a | a <;> rcases hS'.val ω with b | b <;> rw [a, b] <;> norm_num
  have iζΔ : Integrable (fun ω => ζ ω * Δ ω ^ 2) μ :=
    mul_int (mζ.mono (W.le j) le_rfl) (fun ω => by rw [abs_of_nonneg (ζ0 ω)]; exact ζ1 ω) m2.integrable_sq
  -- pointwise
  have amgm : ∀ x y : ℝ, |x| * |y| ≤ a / 2 * x ^ 2 + 1 / (2 * a) * y ^ 2 := fun x y => by
    have : a / 2 * x ^ 2 + 1 / (2 * a) * y ^ 2 - |x| * |y| = (a * |x| - |y|) ^ 2 / (2 * a) := by
      rw [← sq_abs x, ← sq_abs y]; field_simp; ring
    have : 0 ≤ (a * |x| - |y|) ^ 2 / (2 * a) := by positivity
    linarith
  have pt : ∀ ω, |S ω * Δ ω - ξ ω * Δ ω| ≤ a / 2 * (S ω - W.pred S j ω) ^ 2 +
      1 / (2 * a) * (ζ ω * Δ ω ^ 2) + 1 / (2 * a) * (S ω - S' ω) ^ 2 + a / 2 * Δ ω ^ 2 +
      16 / ε ^ 3 * Δ ω ^ 4 := fun ω => by
    have n1 : 0 ≤ a / 2 * (S ω - W.pred S j ω) ^ 2 := by positivity
    have n2 : 0 ≤ 1 / (2 * a) * (S ω - S' ω) ^ 2 := by positivity
    have n3 : 0 ≤ a / 2 * Δ ω ^ 2 := by positivity
    have n4 : 0 ≤ 16 / ε ^ 3 * Δ ω ^ 4 := by positivity
    rw [← sub_mul, abs_mul]
    by_cases hω : ω ∈ B
    · have e : ζ ω = 1 := indicator_of_mem hω _
      have e' : ξ ω = W.pred S j ω := by simp only [ξ, e]; ring
      rw [e', e, one_mul]
      linarith [amgm (S ω - W.pred S j ω) (Δ ω)]
    · have e : ζ ω = 0 := indicator_of_notMem hω _
      have e' : ξ ω = sgn (Y ω) := by simp only [ξ, e]; ring
      rw [e', e, zero_mul, mul_zero]
      have q := amgm (Δ ω) (S ω - S' ω)
      have t : |S ω - sgn (Y ω)| ≤ |S ω - S' ω| + |S' ω - sgn (Y ω)| := abs_sub_le _ _ _
      have t2 : |S' ω - sgn (Y ω)| * |Δ ω| ≤ 16 / ε ^ 3 * Δ ω ^ 4 := by
        rcases lt_or_ge |Δ ω| (ε / 2) with c | c
        · rw [hsg ω (not_le.1 hω) c, sub_self, abs_zero, zero_mul]; exact n4
        · have b1 : |S' ω - sgn (Y ω)| ≤ 2 :=
            (abs_sub _ _).trans (by linarith [hS'.le ω, nice_abs.bdd (Y ω)])
          have b2 : (ε / 2) ^ 3 ≤ |Δ ω| ^ 3 := pow_le_pow_left₀ (by positivity) c 3
          have b3 : Δ ω ^ 4 = |Δ ω| ^ 3 * |Δ ω| := by
            rw [← pow_succ]; exact (Even.pow_abs (by decide) _).symm
          rw [b3]
          calc |S' ω - sgn (Y ω)| * |Δ ω| ≤ 2 * |Δ ω| := mul_le_mul_of_nonneg_right b1 (abs_nonneg _)
            _ = 16 / ε ^ 3 * ((ε / 2) ^ 3 * |Δ ω|) := by field_simp; ring
            _ ≤ _ := by gcongr
      have t3 := mul_le_mul_of_nonneg_right t (abs_nonneg (Δ ω))
      rw [add_mul] at t3
      rw [mul_comm] at q
      linarith
  have j1 : Integrable (fun ω => a / 2 * (S ω - W.pred S j ω) ^ 2) μ := p2.const_mul _
  have j2 : Integrable (fun ω => 1 / (2 * a) * (ζ ω * Δ ω ^ 2)) μ := iζΔ.const_mul _
  have j3 : Integrable (fun ω => 1 / (2 * a) * (S ω - S' ω) ^ 2) μ := s2.const_mul _
  have j4 : Integrable (fun ω => a / 2 * Δ ω ^ 2) μ := m2.integrable_sq.const_mul _
  have j5 : Integrable (fun ω => 16 / ε ^ 3 * Δ ω ^ 4) μ := i4.const_mul _
  have k2 : Integrable (fun ω => a / 2 * (S ω - W.pred S j ω) ^ 2 + 1 / (2 * a) * (ζ ω * Δ ω ^ 2)) μ :=
    j1.add j2
  have k3 : Integrable (fun ω => a / 2 * (S ω - W.pred S j ω) ^ 2 + 1 / (2 * a) * (ζ ω * Δ ω ^ 2) +
      1 / (2 * a) * (S ω - S' ω) ^ 2) μ := k2.add j3
  have k4 : Integrable (fun ω => a / 2 * (S ω - W.pred S j ω) ^ 2 + 1 / (2 * a) * (ζ ω * Δ ω ^ 2) +
      1 / (2 * a) * (S ω - S' ω) ^ 2 + a / 2 * Δ ω ^ 2) μ := k3.add j4
  rw [e5]
  refine abs_integral_le_integral_abs.trans ((integral_mono (iSΔ.sub iξΔ).abs (k4.add j5) pt).trans
    (le_of_eq ?_))
  have tot : ∫ ω, ((a / 2 * (S ω - W.pred S j ω) ^ 2 + 1 / (2 * a) * (ζ ω * Δ ω ^ 2) +
      1 / (2 * a) * (S ω - S' ω) ^ 2 + a / 2 * Δ ω ^ 2) + 16 / ε ^ 3 * Δ ω ^ 4) ∂μ = _ :=
    integral_add k4 j5
  refine tot.trans ?_
  rw [integral_add k3 j4, integral_add k2 j3, integral_add j1 j2]
  simp only [integral_const_mul]
  rw [p1, wζ, s1, e2, e4]

end Walk

end GaussianRounds

#print axioms GaussianRounds.Walk.early_Gam
#print axioms GaussianRounds.Walk.last_part
