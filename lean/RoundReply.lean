import RoundUpper

/-! The gap in the quadratic duality. A displacement whose cost nearly meets the duality bound for a
variable `T` is close in mean square to one fixed linear function of `T`. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal Topology

set_option linter.unusedSectionVars false

noncomputable section

namespace GaussianRounds

namespace Walk
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} {N : ℕ} {d : ℕ → ℝ≥0}

/-- Square integrable sequences whose next value is predicted by the present one. -/
structure Mart (W : Walk μ N d) (U : ℕ → Ω → ℝ) : Prop where
  mem : ∀ j, MemLp (U j) 2 μ
  sm : ∀ j, StronglyMeasurable[W.G j] (U j)
  pair : ∀ j (g : Ω → ℝ), MemLp g 2 μ → StronglyMeasurable[W.G j] g →
    ∫ ω, g ω * U (j + 1) ω ∂μ = ∫ ω, g ω * U j ω ∂μ

/-- The sequence with increments scaled by `b`. -/
def reply (b : ℕ → ℝ) (U : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  b 0 * U 0 ω + ∑ i ∈ Finset.range n, b i * (U (i + 1) ω - U i ω)

variable {W : Walk μ N d} {D T : Ω → ℝ} {U V : ℕ → Ω → ℝ} [IsProbabilityMeasure μ]

lemma l2_mul {f g : Ω → ℝ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    Integrable (fun ω => f ω * g ω) μ := hf.integrable_mul hg

lemma mart_pred (hT : MemLp T 2 μ) : W.Mart fun j => μ[T|W.G j] where
  mem j := hT.condExp (by norm_num)
  sm j := stronglyMeasurable_condExp
  pair j g h1 h2 := by
    rw [← cond_mul (W.le (j + 1)) hT h1 (h2.mono (W.mono j.le_succ)), ← cond_mul (W.le j) hT h1 h2]

lemma Mart.sub (h : W.Mart U) (h' : W.Mart V) : W.Mart fun j ω => U j ω - V j ω where
  mem j := (h.mem j).sub (h'.mem j)
  sm j := (h.sm j).sub (h'.sm j)
  pair j g h1 h2 := by
    simp only [mul_sub]
    rw [integral_sub (l2_mul h1 (h.mem _)) (l2_mul h1 (h'.mem _)),
      integral_sub (l2_mul h1 (h.mem _)) (l2_mul h1 (h'.mem _)), h.pair j g h1 h2, h'.pair j g h1 h2]

lemma Mart.reply (h : W.Mart U) (b : ℕ → ℝ) : W.Mart (reply b U) where
  mem n := ((h.mem 0).const_mul _).add
    (memLp_finsetSum _ fun i _ => ((h.mem (i + 1)).sub (h.mem i)).const_mul _)
  sm n := by
    refine ((((h.sm 0).mono (W.mono n.zero_le)).measurable.const_mul _).add
      (Finset.measurable_fun_sum _ fun i hi => ?_)).stronglyMeasurable
    have hi' := Finset.mem_range.1 hi
    exact (((h.sm (i + 1)).mono (W.mono (by omega))).measurable.sub
      ((h.sm i).mono (W.mono (by omega))).measurable).const_mul _
  pair n g h1 h2 := by
    have m1 : MemLp (Walk.reply b U n) 2 μ := ((h.mem 0).const_mul _).add
      (memLp_finsetSum _ fun i _ => ((h.mem (i + 1)).sub (h.mem i)).const_mul _)
    have m2 : MemLp (fun ω => b n * (U (n + 1) ω - U n ω)) 2 μ :=
      ((h.mem (n + 1)).sub (h.mem n)).const_mul _
    have e : ∀ ω, g ω * Walk.reply b U (n + 1) ω =
        g ω * Walk.reply b U n ω + g ω * (b n * (U (n + 1) ω - U n ω)) := fun ω => by
      simp only [Walk.reply, Finset.sum_range_succ]; ring
    have e2 : ∀ ω, g ω * (b n * (U (n + 1) ω - U n ω)) =
        b n * (g ω * U (n + 1) ω - g ω * U n ω) := fun ω => by ring
    simp only [e]
    rw [integral_add (l2_mul h1 m1) (l2_mul h1 m2)]
    simp only [e2]
    rw [integral_const_mul, integral_sub (l2_mul h1 (h.mem _)) (l2_mul h1 (h.mem _)),
      h.pair n g h1 h2]
    ring

/-- Products of increments add up. -/
lemma Mart.cross (h : W.Mart U) (h' : W.Mart V) (j : ℕ) :
    ∫ ω, (U (j + 1) ω - U j ω) * (V (j + 1) ω - V j ω) ∂μ =
      ∫ ω, U (j + 1) ω * V (j + 1) ω ∂μ - ∫ ω, U j ω * V j ω ∂μ := by
  have e : ∀ ω, (U (j + 1) ω - U j ω) * (V (j + 1) ω - V j ω) =
      (U (j + 1) ω * V (j + 1) ω - V j ω * U (j + 1) ω) -
        (U j ω * V (j + 1) ω - U j ω * V j ω) := fun ω => by ring
  simp only [e]
  have i1 := l2_mul (h.mem (j + 1)) (h'.mem (j + 1))
  have i2 := l2_mul (h'.mem j) (h.mem (j + 1))
  have i3 := l2_mul (h.mem j) (h'.mem (j + 1))
  have i4 := l2_mul (h.mem j) (h'.mem j)
  have i5 : Integrable (fun ω => U (j + 1) ω * V (j + 1) ω - V j ω * U (j + 1) ω) μ := i1.sub i2
  have i6 : Integrable (fun ω => U j ω * V (j + 1) ω - U j ω * V j ω) μ := i3.sub i4
  rw [integral_sub i5 i6, integral_sub i1 i2, integral_sub i3 i4,
    h.pair j _ (h'.mem j) (h'.sm j), h'.pair j _ (h.mem j) (h.sm j)]
  have : ∫ ω, V j ω * U j ω ∂μ = ∫ ω, U j ω * V j ω ∂μ := by simp only [mul_comm]
  rw [this]; ring

lemma Mart.cross_sum (h : W.Mart U) (h' : W.Mart V) (n : ℕ) :
    ∫ ω, U n ω * V n ω ∂μ = ∫ ω, U 0 ω * V 0 ω ∂μ +
      ∑ j ∈ Finset.range n, ∫ ω, (U (j + 1) ω - U j ω) * (V (j + 1) ω - V j ω) ∂μ := by
  simp only [h.cross h']
  rw [Finset.sum_range_sub (fun j => ∫ ω, U j ω * V j ω ∂μ)]; ring

lemma Mart.sq_sum (h : W.Mart U) (n : ℕ) : ∫ ω, U n ω ^ 2 ∂μ = ∫ ω, U 0 ω ^ 2 ∂μ +
      ∑ j ∈ Finset.range n, ∫ ω, (U (j + 1) ω - U j ω) ^ 2 ∂μ := by
  simpa only [pow_two] using h.cross_sum h n

/-- Scaled increments have a scaled mean square. -/
theorem Mart.reply_sq (h : W.Mart U) {b : ℕ → ℝ} {C : ℝ} (hb : ∀ i, |b i| ≤ C) (n : ℕ) :
    ∫ ω, Walk.reply b U n ω ^ 2 ∂μ ≤ C ^ 2 * ∫ ω, U n ω ^ 2 ∂μ := by
  have hC : ∀ i, b i ^ 2 ≤ C ^ 2 := fun i => by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hb i) 2
  rw [(h.reply b).sq_sum, h.sq_sum, mul_add, Finset.mul_sum]
  refine add_le_add ?_ (Finset.sum_le_sum fun j _ => ?_)
  · have e : ∀ ω, Walk.reply b U 0 ω ^ 2 = b 0 ^ 2 * U 0 ω ^ 2 := fun ω => by
      simp only [Walk.reply, Finset.range_zero, Finset.sum_empty]; ring
    simp only [e]
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_right (hC 0) (integral_nonneg fun ω => sq_nonneg _)
  · have e : ∀ ω, (Walk.reply b U (j + 1) ω - Walk.reply b U j ω) ^ 2 =
        b j ^ 2 * (U (j + 1) ω - U j ω) ^ 2 := fun ω => by
      simp only [Walk.reply, Finset.sum_range_succ]; ring
    simp only [e]
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_right (hC j) (integral_nonneg fun ω => sq_nonneg _)

lemma sq_gap {a b : Ω → ℝ} (ha : MemLp a 2 μ) (hb : MemLp b 2 μ) {k : ℝ} (hk : 0 < k) :
    k * ∫ ω, (a ω - 1 / k * b ω) ^ 2 ∂μ =
      k * ∫ ω, a ω ^ 2 ∂μ + 1 / k * ∫ ω, b ω ^ 2 ∂μ - 2 * ∫ ω, b ω * a ω ∂μ := by
  have e : ∀ ω, (a ω - 1 / k * b ω) ^ 2 =
      a ω ^ 2 - 2 * (1 / k) * (b ω * a ω) + (1 / k) ^ 2 * b ω ^ 2 := fun ω => by ring
  simp only [e]
  have i1 : Integrable (fun ω => a ω ^ 2 - 2 * (1 / k) * (b ω * a ω)) μ :=
    ha.integrable_sq.sub ((l2_mul hb ha).const_mul _)
  rw [integral_add i1 (hb.integrable_sq.const_mul _),
    integral_sub ha.integrable_sq ((l2_mul hb ha).const_mul _), integral_const_mul,
    integral_const_mul]
  field_simp
  ring

/-- **Gap in the duality** for two sequences. -/
theorem Mart.gap (h : W.Mart U) (h' : W.Mart V) {k : ℕ → ℝ} (h0 : 0 < k 0) (hk : ∀ j, k 0 ≤ k j)
    (n : ℕ) : k 0 * ∫ ω, (U n ω - Walk.reply (fun j => 1 / k j) V n ω) ^ 2 ∂μ +
      2 * ∫ ω, V n ω * U n ω ∂μ ≤
      (k 0 * ∫ ω, U 0 ω ^ 2 ∂μ +
        ∑ j ∈ Finset.range n, k j * ∫ ω, (U (j + 1) ω - U j ω) ^ 2 ∂μ) +
      (1 / k 0 * ∫ ω, V 0 ω ^ 2 ∂μ +
        ∑ j ∈ Finset.range n, 1 / k j * ∫ ω, (V (j + 1) ω - V j ω) ^ 2 ∂μ) := by
  set b : ℕ → ℝ := fun j => 1 / k j with hb
  have pk : ∀ j, 0 < k j := fun j => h0.trans_le (hk j)
  rw [(h.sub (h'.reply b)).sq_sum n, h'.cross_sum h n, mul_add, mul_add, Finset.mul_sum,
    Finset.mul_sum]
  have a0 : k 0 * ∫ ω, (U 0 ω - Walk.reply b V 0 ω) ^ 2 ∂μ = k 0 * ∫ ω, U 0 ω ^ 2 ∂μ +
      1 / k 0 * ∫ ω, V 0 ω ^ 2 ∂μ - 2 * ∫ ω, V 0 ω * U 0 ω ∂μ := by
    rw [← sq_gap (h.mem 0) (h'.mem 0) h0]
    simp only [Walk.reply, Finset.range_zero, Finset.sum_empty, add_zero, hb]
  have a1 : ∀ j ∈ Finset.range n, k 0 * ∫ ω, (U (j + 1) ω - Walk.reply b V (j + 1) ω -
      (U j ω - Walk.reply b V j ω)) ^ 2 ∂μ ≤ k j * ∫ ω, (U (j + 1) ω - U j ω) ^ 2 ∂μ +
      1 / k j * ∫ ω, (V (j + 1) ω - V j ω) ^ 2 ∂μ -
      2 * ∫ ω, (V (j + 1) ω - V j ω) * (U (j + 1) ω - U j ω) ∂μ := fun j _ => by
    have q := sq_gap (μ := μ) (a := fun ω => U (j + 1) ω - U j ω)
      (b := fun ω => V (j + 1) ω - V j ω) ((h.mem _).sub (h.mem _)) ((h'.mem _).sub (h'.mem _)) (pk j)
    rw [← q]
    have e : ∀ ω, U (j + 1) ω - Walk.reply b V (j + 1) ω - (U j ω - Walk.reply b V j ω) =
        U (j + 1) ω - U j ω - 1 / k j * (V (j + 1) ω - V j ω) := fun ω => by
      simp only [Walk.reply, Finset.sum_range_succ, hb]; ring
    simp only [e]
    exact mul_le_mul_of_nonneg_right (hk j) (integral_nonneg fun ω => sq_nonneg _)
  have a2 := Finset.sum_le_sum a1
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib] at a2
  linarith

/-- Cost of a displacement as a sum over the increments of its predictions. -/
theorem cost_eq (hD : MemLp D 2 μ) (hm : Measurable[W.G N] D) (k : ℕ → ℝ) :
    W.cost k D = k 0 * ∫ ω, (μ[D|W.G 0]) ω ^ 2 ∂μ + ∑ j ∈ Finset.range N,
      k j * ∫ ω, ((μ[D|W.G (j + 1)]) ω - (μ[D|W.G j]) ω) ^ 2 ∂μ := by
  have M := mart_pred (W := W) hD
  set E : ℕ → Ω → ℝ := fun j => μ[D|W.G j]
  set e : ℕ → ℝ := fun j => ∫ ω, E j ω ^ 2 ∂μ
  set v := ∫ ω, D ω ^ 2 ∂μ
  have res : ∀ j, ∫ ω, (D ω - E j ω) ^ 2 ∂μ = v - e j := fun j => by
    have a : ∫ ω, E j ω * D ω ∂μ = e j := by
      rw [cond_mul (W.le j) hD (M.mem j) (M.sm j)]
      simp only [e, E, pow_two]
    have q : ∀ ω, (D ω - E j ω) ^ 2 = D ω ^ 2 - 2 * (E j ω * D ω) + E j ω ^ 2 := fun ω => by ring
    simp only [q]
    have i1 : Integrable (fun ω => D ω ^ 2 - 2 * (E j ω * D ω)) μ :=
      hD.integrable_sq.sub ((l2_mul (M.mem j) hD).const_mul 2)
    rw [integral_add i1 (M.mem j).integrable_sq, integral_sub hD.integrable_sq
      ((l2_mul (M.mem j) hD).const_mul 2), integral_const_mul, a]
    change v - 2 * e j + e j = _
    ring
  have eN : e N = v := by
    have : E N = D := condExp_of_stronglyMeasurable (W.le N) hm.stronglyMeasurable
      (hD.integrable (by norm_num))
    simp only [e, v, this]
  have st : ∀ j, ∫ ω, (E (j + 1) ω - E j ω) ^ 2 ∂μ = e (j + 1) - e j := fun j => by
    have := M.cross M j
    simpa only [e, pow_two] using this
  have ab : ∀ n, k 0 * v + ∑ j ∈ Finset.range n, (k (j + 1) - k j) * (v - e (j + 1)) =
      k 0 * e 0 + ∑ j ∈ Finset.range n, k j * (e (j + 1) - e j) + k n * (v - e n) := by
    intro n
    induction n with
    | zero => simp; ring
    | succ n ih => rw [Finset.sum_range_succ, Finset.sum_range_succ]; linarith
  have c := ab N
  rw [eN, sub_self, mul_zero, add_zero] at c
  unfold cost
  have res' : ∀ j, ∫ ω, (D ω - (μ[D|W.G j]) ω) ^ 2 ∂μ = v - e j := res
  have st' : ∀ j, ∫ ω, ((μ[D|W.G (j + 1)]) ω - (μ[D|W.G j]) ω) ^ 2 ∂μ = e (j + 1) - e j := st
  simp only [res', st']
  exact c

/-- The displacement that is optimal against `T` at the reciprocal prices `b`. -/
def answer (W : Walk μ N d) (b : ℕ → ℝ) (T : Ω → ℝ) : Ω → ℝ :=
  Walk.reply b (fun j => μ[T|W.G j]) N

/-- **Gap in the quadratic duality.** -/
theorem dual_gap (mT : MemLp T 2 μ) (hT : Measurable[W.G N] T) (hD : MemLp D 2 μ)
    (hm : Measurable[W.G N] D) {k : ℕ → ℝ} (h0 : 0 < k 0) (hk : ∀ j, k 0 ≤ k j) :
    k 0 * ∫ ω, (D ω - W.answer (fun j => 1 / k j) T ω) ^ 2 ∂μ + 2 * ∫ ω, T ω * D ω ∂μ ≤
      W.cost k D + (1 / k 0 * W.power T 0 +
        ∑ i ∈ Finset.range N, 1 / k i * (W.power T (i + 1) - W.power T i)) := by
  have M := mart_pred (W := W) hD
  have M' := mart_pred (W := W) mT
  have a := M.gap M' h0 hk N
  have e1 : μ[D|W.G N] = D := condExp_of_stronglyMeasurable (W.le N) hm.stronglyMeasurable
      (hD.integrable (by norm_num))
  have e2 : μ[T|W.G N] = T := condExp_of_stronglyMeasurable (W.le N) hT.stronglyMeasurable
      (mT.integrable (by norm_num))
  have st : ∀ j, ∫ ω, ((μ[T|W.G (j + 1)]) ω - (μ[T|W.G j]) ω) ^ 2 ∂μ =
      W.power T (j + 1) - W.power T j := fun j => by
    have := M'.cross M' j
    simpa only [power, pow_two] using this
  simp only [e1, e2, st] at a
  rw [cost_eq hD hm]
  exact a

/-- The optimal displacement is linear in the variable and bounded in mean square. -/
theorem answer_close {T' : Ω → ℝ} (mT : MemLp T 2 μ) (hT : Measurable[W.G N] T)
    (mT' : MemLp T' 2 μ) (hT' : Measurable[W.G N] T') {b : ℕ → ℝ} {C : ℝ} (hb : ∀ i, |b i| ≤ C) :
    ∫ ω, (W.answer b T ω - W.answer b T' ω) ^ 2 ∂μ ≤ C ^ 2 * ∫ ω, (T ω - T' ω) ^ 2 ∂μ := by
  have M := (mart_pred (W := W) mT).sub (mart_pred (W := W) mT')
  have a := M.reply_sq hb N
  have e1 : μ[T|W.G N] = T := condExp_of_stronglyMeasurable (W.le N) hT.stronglyMeasurable
      (mT.integrable (by norm_num))
  have e2 : μ[T'|W.G N] = T' := condExp_of_stronglyMeasurable (W.le N) hT'.stronglyMeasurable
      (mT'.integrable (by norm_num))
  have e3 : ∀ ω, Walk.reply b (fun j ω => (μ[T|W.G j]) ω - (μ[T'|W.G j]) ω) N ω =
      W.answer b T ω - W.answer b T' ω := fun ω => by
    simp only [answer, Walk.reply]
    have : ∀ x y z t : ℝ, x + y - (z + t) = x - z + (y - t) := fun x y z t => by ring
    rw [this, ← Finset.sum_sub_distrib, mul_sub]
    congr 1
    exact Finset.sum_congr rfl fun i _ => by ring
  simp only [e1, e2, e3] at a
  exact a

end Walk

end GaussianRounds

#print axioms GaussianRounds.Walk.dual_gap
#print axioms GaussianRounds.Walk.answer_close
