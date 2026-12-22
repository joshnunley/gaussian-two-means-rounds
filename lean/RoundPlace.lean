import RoundBridge
import RoundLower
import RoundTransfer

/-! The displacement built from the predictions of a sign at the cuts of a grid. -/

open MeasureTheory ProbabilityTheory Set Filter Matrix
open scoped NNReal Topology ENNReal

noncomputable section

namespace GaussianRounds

section walk
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {N : ℕ}
  {d : ℕ → ℝ≥0} {W : Walk μ N d} {T : Ω → ℝ} {q : ℕ → ℕ} {c : ℕ → ℝ} {m : ℕ}

/-- Combination of the changes of prediction between cuts. -/
def place (W : Walk μ N d) (T : Ω → ℝ) (q : ℕ → ℕ) (c : ℕ → ℝ) (j m : ℕ) (ω : Ω) : ℝ :=
  ∑ l ∈ Finset.Ico j m, c l * (W.pred T (q (l + 1)) ω - W.pred T (q l) ω)

omit [IsProbabilityMeasure μ] in
lemma change_bdd (W : Walk μ N d) (T : Ω → ℝ) (a b : ℕ) (ω : Ω) :
    |W.pred T b ω - W.pred T a ω| ≤ 2 := by
  have h1 := Walk.pred_le (W := W) T b ω
  have h2 := Walk.pred_le (W := W) T a ω
  exact (abs_sub _ _).trans (by linarith)

omit [IsProbabilityMeasure μ] in
lemma place_meas (hq : ∀ i j, i ≤ j → j ≤ m → q i ≤ q j) {i : ℕ} (hi : i ≤ m) (j : ℕ) :
    Measurable[W.G (q i)] (place W T q c j i) := by
  unfold place
  refine Finset.measurable_fun_sum _ fun l hl => ?_
  have h := Finset.mem_Ico.1 hl
  exact (((Walk.pred_meas T _).mono (W.mono (hq (l + 1) i h.2 hi)) le_rfl).sub
    ((Walk.pred_meas T _).mono (W.mono (hq l i h.2.le hi)) le_rfl)).const_mul _

omit [IsProbabilityMeasure μ] in
lemma place_bdd (W : Walk μ N d) (T : Ω → ℝ) (q : ℕ → ℕ) (c : ℕ → ℝ) (j m : ℕ) (ω : Ω) :
    |place W T q c j m ω| ≤ ∑ l ∈ Finset.Ico j m, |c l| * 2 := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun l _ => ?_)
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (change_bdd W T _ _ ω) (abs_nonneg _)

/-- Changes of prediction have mean zero against the past. -/
lemma change_test (hT : W.Sign T) {a b : ℕ} (hab : a ≤ b) {ζ : Ω → ℝ} (hm : Measurable[W.G a] ζ) {C : ℝ}
    (hb : ∀ ω, |ζ ω| ≤ C) : ∫ ω, ζ ω * (W.pred T b ω - W.pred T a ω) ∂μ = 0 := by
  have i : ∀ k, Integrable (fun ω => ζ ω * W.pred T k ω) μ := fun k =>
    ((Walk.pred_i T k).bdd_mul (hm.mono (W.le a) le_rfl).aestronglyMeasurable
      (Eventually.of_forall hb))
  simp_rw [mul_sub]
  rw [integral_sub (i b) (i a), ← Walk.pred_test hT hm hb,
    ← Walk.pred_test hT (hm.mono (W.mono hab) le_rfl) hb, sub_self]

/-- **Second moment of the displacement** after a cut. -/
lemma place_sq (hT : W.Sign T) (hq : ∀ i j, i ≤ j → j ≤ m → q i ≤ q j) {j : ℕ} :
    ∀ i, j ≤ i → i ≤ m → ∫ ω, place W T q c j i ω ^ 2 ∂μ =
      ∑ l ∈ Finset.Ico j i, c l ^ 2 * (W.Gam T (q (l + 1)) - W.Gam T (q l)) := by
  intro i hji
  induction i, hji using Nat.le_induction with
  | base => intro _; simp [place]
  | succ i hji ih =>
    intro hi
    have e : ∀ ω, place W T q c j (i + 1) ω ^ 2 = place W T q c j i ω ^ 2 +
        (2 * c i * (place W T q c j i ω * (W.pred T (q (i + 1)) ω - W.pred T (q i) ω)) +
          c i ^ 2 * (W.pred T (q (i + 1)) ω - W.pred T (q i) ω) ^ 2) := fun ω => by
      unfold place; rw [Finset.sum_Ico_succ_top hji]; ring
    have pm := (place_meas (W := W) (T := T) (c := c) hq (by omega : i ≤ m) j)
    have pm' := pm.mono (W.le _) le_rfl
    have dm : Measurable fun ω => W.pred T (q (i + 1)) ω - W.pred T (q i) ω :=
      ((Walk.pred_meas T _).mono (W.le _) le_rfl).sub ((Walk.pred_meas T _).mono (W.le _) le_rfl)
    have db : ∀ ω, |W.pred T (q (i + 1)) ω - W.pred T (q i) ω| ≤ 2 :=
      change_bdd W T _ _
    have pl : MemLp (place W T q c j i) 2 μ := MemLp.of_bound pm'.aestronglyMeasurable _
      (Eventually.of_forall (place_bdd W T q c j i))
    have dl : MemLp (fun ω => W.pred T (q (i + 1)) ω - W.pred T (q i) ω) 2 μ :=
      MemLp.of_bound dm.aestronglyMeasurable 2 (Eventually.of_forall db)
    simp_rw [e]
    have x1 : Integrable (fun ω => 2 * c i *
        (place W T q c j i ω * (W.pred T (q (i + 1)) ω - W.pred T (q i) ω))) μ :=
      (pl.integrable_mul dl).const_mul _
    have x2 : Integrable (fun ω => c i ^ 2 * (W.pred T (q (i + 1)) ω - W.pred T (q i) ω) ^ 2) μ :=
      dl.integrable_sq.const_mul _
    have x3 : Integrable (fun ω => 2 * c i *
        (place W T q c j i ω * (W.pred T (q (i + 1)) ω - W.pred T (q i) ω)) +
          c i ^ 2 * (W.pred T (q (i + 1)) ω - W.pred T (q i) ω) ^ 2) μ := x1.add x2
    rw [integral_add pl.integrable_sq x3, integral_add x1 x2, integral_const_mul,
      integral_const_mul, change_test hT (hq i (i + 1) i.le_succ hi) pm (place_bdd W T q c j i),
      Walk.pred_diff hT (hq i (i + 1) i.le_succ hi), ih (by omega), Finset.sum_Ico_succ_top hji]
    ring

/-- **Correlation of the displacement with the sign.** -/
lemma place_sign (hT : W.Sign T) :
    ∫ ω, T ω * place W T q c 0 m ω ∂μ =
      ∑ l ∈ Finset.range m, c l * (W.Gam T (q (l + 1)) - W.Gam T (q l)) := by
  have g : ∀ k, ∫ ω, T ω * W.pred T k ω ∂μ = W.Gam T k := fun k => by
    have := Walk.pred_test hT (Walk.pred_meas (W := W) T k) (Walk.pred_le T k)
    simp_rw [mul_comm (T _)]
    rw [this]
    exact integral_congr_ae (Eventually.of_forall fun ω => (pow_two _).symm)
  have i : ∀ k, Integrable (fun ω => T ω * W.pred T k ω) μ := fun k =>
    Walk.sign_int hT (Walk.pred_i T k)
  have e : ∀ ω, T ω * place W T q c 0 m ω = ∑ l ∈ Finset.range m,
      c l * (T ω * W.pred T (q (l + 1)) ω - T ω * W.pred T (q l) ω) := fun ω => by
    rw [place, ← Finset.range_eq_Ico, Finset.mul_sum]
    exact Finset.sum_congr rfl fun l _ => by ring
  have ii : ∀ l ∈ Finset.range m, Integrable (fun ω =>
      c l * (T ω * W.pred T (q (l + 1)) ω - T ω * W.pred T (q l) ω)) μ := fun l _ =>
    ((i _).sub (i _)).const_mul _
  simp_rw [e]
  rw [integral_finsetSum _ ii]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [integral_const_mul, integral_sub (i _) (i _), g, g]

omit [IsProbabilityMeasure μ] in
/-- The displacement has mean zero. -/
lemma place_mean [IsProbabilityMeasure μ] (hT : W.Sign T) (hq : ∀ i j, i ≤ j → j ≤ m → q i ≤ q j) :
    ∫ ω, place W T q c 0 m ω ∂μ = 0 := by
  unfold place
  have i : ∀ k, Integrable (fun ω => W.pred T k ω) μ := fun k => Walk.pred_i T k
  have ii : ∀ l ∈ Finset.Ico 0 m, Integrable (fun ω =>
      c l * (W.pred T (q (l + 1)) ω - W.pred T (q l) ω)) μ := fun l _ =>
    ((i _).sub (i _)).const_mul _
  rw [integral_finsetSum _ ii]
  refine Finset.sum_eq_zero fun l hl => ?_
  have hl := Finset.mem_Ico.1 hl
  rw [integral_const_mul]
  have a := change_test hT (hq l (l + 1) l.le_succ (by omega)) (ζ := fun _ => 1) measurable_const
    (C := 1) (fun _ => by simp)
  simp only [one_mul] at a
  rw [a, mul_zero]

end walk

variable {R γ : ℝ → ℝ} {u : ℝ} {q : ℕ → ℕ} {m n : ℕ}

/-- **A schedule from a sign.** The displacement uses the optimal multiple of every change of
prediction, and its budget is met exactly. -/
theorem sign_schedule (hn : 0 < n) (hq : Cut q (m + 1) n) {T : Access.Input 1 n → ℝ}
    (hT : (seeded n).Sign T)
    (hg : ∀ l < m, 0 < (seeded n).Gam T (q (l + 1)) - (seeded n).Gam T (q l)) :
    ∃ ν ∈ Access.roundOutputs 1 m u,
      ∫ p, T p * (seeded n).pos n p ∂(Access.inputs n (even n)) + u * ∑ l ∈ Finset.range m,
        √(width q (l + 1) / n * ((seeded n).Gam T (q (l + 1)) - (seeded n).Gam T (q l))) ≤
          ∫ x, |x 0| ∂ν ∧ ∫ x, x 0 ∂ν = 0 := by
  obtain ⟨Φ, mp, inf, sums⟩ := exists_bridge hq
  have n0 : (0 : ℝ) < n := by exact_mod_cast hn
  have mono := hq.mono
  have mono' : ∀ i j, i ≤ j → j ≤ m → q i ≤ q j := fun i j hij hj => mono i j hij (by omega)
  have wp : ∀ l < m, 0 < width q (l + 1) := fun l hl => hq.width_pos ⟨l + 1, by omega⟩
  set g : ℕ → ℝ := fun l => (seeded n).Gam T (q (l + 1)) - (seeded n).Gam T (q l) with hgd
  set c : ℕ → ℝ := fun l => √(width q (l + 1) / n / g l) with hc
  set D := place (seeded n) T q c 0 m with hD
  have c2 : ∀ l < m, c l ^ 2 * g l = width q (l + 1) / n := fun l hl => by
    have a := hg l hl
    have b := wp l hl
    simp only [c]
    rw [Real.sq_sqrt (div_nonneg (div_nonneg b.le n0.le) a.le), div_mul_cancel₀ _ a.ne']
  have c1 : ∀ l < m, c l * g l = √(width q (l + 1) / n * g l) := fun l hl => by
    have a := hg l hl
    have b := wp l hl
    simp only [c]
    have e : width q (l + 1) / n * g l = width q (l + 1) / n / g l * g l ^ 2 := by field_simp
    rw [e, Real.sqrt_mul (div_nonneg (div_nonneg b.le n0.le) a.le), Real.sqrt_sq a.le]
  -- remaining variance after each cut
  have rem : ∀ j ≤ m, ∫ p, place (seeded n) T q c j m p ^ 2 ∂(Access.inputs n (even n)) =
      1 - (q (j + 1) : ℝ) / n := by
    intro j hj
    rw [place_sq hT mono' m hj le_rfl, Finset.sum_congr rfl fun l hl => c2 l (Finset.mem_Ico.1 hl).2,
      ← Finset.sum_div]
    have t := Finset.sum_Ico_sub (fun l => (q (l + 1) : ℝ)) hj
    simp only [width]
    rw [t, hq.last]; field_simp
  have Dm : Measurable D := (place_meas mono' le_rfl 0).mono ((seeded n).le _) le_rfl
  have Dl : ∀ j, MemLp (place (seeded n) T q c j m) 2 (Access.inputs n (even n)) := fun j =>
    MemLp.of_bound ((place_meas mono' le_rfl j).mono ((seeded n).le _) le_rfl).aestronglyMeasurable _
      (Eventually.of_forall (place_bdd _ _ _ _ _ _))
  have dot : ∀ (a x : Fin 1 → ℝ), a ⬝ᵥ x = a 0 * x 0 := fun a x => by simp [dotProduct]
  have quad : ∀ (a : Fin 1 → ℝ) (A : Matrix (Fin 1) (Fin 1) ℝ), a ⬝ᵥ A *ᵥ a = a 0 ^ 2 * A 0 0 :=
    fun a A => by simp [dotProduct, Matrix.mulVec]; ring
  have S0 : ∀ j, coarse q n j 0 0 = (q j : ℝ) / n := fun j => by simp [coarse, even]
  have push : ∀ f : Access.Input 1 n → ℝ, AEStronglyMeasurable f (Access.inputs n (even n)) →
      ∫ p, f (Φ p) ∂(Access.inputs (m + 1) (coarse q n)) = ∫ p, f p ∂(Access.inputs n (even n)) :=
    fun f hf => by
      rw [← mp.map_eq] at hf ⊢
      exact (integral_map mp.measurable.aemeasurable hf).symm
  set U : Access.Input 1 (m + 1) → Fin 1 → ℝ := fun p _ => D (Φ p) with hU
  have Um : Measurable U := measurable_pi_lambda _ fun _ => Dm.comp mp.measurable
  have Ul : MemLp (fun p => D (Φ p)) 2 (Access.inputs (m + 1) (coarse q n)) :=
    (Dl 0).comp_measurePreserving mp
  have UL : MemLp U 2 (Access.inputs (m + 1) (coarse q n)) := memLp_pi_iff.2 fun _ => Ul
  have dl : Access.Delayed (m + 1) (coarse q n) (1 - coarse q n 1) U := by
    refine ⟨Um, UL, fun a => ?_, fun j hj a => ?_⟩
    · simp_rw [quad, dot, mul_pow, Matrix.sub_apply, Matrix.one_apply_eq, S0]
      rw [integral_const_mul, push (fun p => D p ^ 2) (Dl 0).integrable_sq.1, rem 0 (Nat.zero_le _)]
    · simp_rw [quad, dot, mul_pow, Matrix.sub_apply, Matrix.one_apply_eq, S0, Pi.sub_apply]
      rw [integral_const_mul]
      refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
      have jm : j ≤ m := by omega
      have cc := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 => ℝ) 0).comp_condExp_comm
        (m := Access.before 1 (m + 1) j) (UL.integrable (by norm_num))
      have e1 : ∫ p, (U p 0 - ((Access.inputs (m + 1) (coarse q n))[U | Access.before 1 (m + 1) j]) p 0) ^ 2
          ∂(Access.inputs (m + 1) (coarse q n)) = ∫ p, (D (Φ p) -
            ((Access.inputs (m + 1) (coarse q n))[fun p => D (Φ p) | Access.before 1 (m + 1) j]) p) ^ 2
              ∂(Access.inputs (m + 1) (coarse q n)) := by
        refine integral_congr_ae ?_
        filter_upwards [cc] with x hx
        have hx' : ((Access.inputs (m + 1) (coarse q n))[U | Access.before 1 (m + 1) j]) x 0 =
          ((Access.inputs (m + 1) (coarse q n))[fun p => D (Φ p) | Access.before 1 (m + 1) j]) x := hx
        rw [hx']
      rw [e1]
      have pj : Measurable[Access.before 1 (m + 1) j] (place (seeded n) T q c 0 j ∘ Φ) := by
        have a : Measurable[(Access.before 1 n (q j)).comap Φ] (place (seeded n) T q c 0 j ∘ Φ) :=
          (place_meas (W := seeded n) mono' jm 0).comp (comap_measurable Φ)
        exact a.mono (inf j (by omega)) le_rfl
      have pl : MemLp (place (seeded n) T q c 0 j ∘ Φ) 2 (Access.inputs (m + 1) (coarse q n)) :=
        MemLp.of_bound (pj.mono (Access.before_le 1 (m + 1) j) le_rfl).aestronglyMeasurable _
          (Eventually.of_forall fun p => place_bdd _ _ _ _ _ _ (Φ p))
      refine (Access.condExp_best (Access.before_le 1 (m + 1) j) Ul pl pj.stronglyMeasurable).trans ?_
      have e2 : ∀ p, D (Φ p) - (place (seeded n) T q c 0 j ∘ Φ) p = place (seeded n) T q c j m (Φ p) :=
        fun p => by
          simp only [D, Function.comp, place]
          rw [← Finset.sum_Ico_consecutive _ (Nat.zero_le j) jm]; ring
      simp_rw [e2]
      rw [push (fun p => place (seeded n) T q c j m p ^ 2) (Dl j).integrable_sq.1, rem j jm]
  refine ⟨_, ⟨coarse q n, U, coarse_schedule hq hn, dl, rfl⟩, ?_⟩
  -- value of the output
  have i0 : Integrable (fun p => (seeded n).pos n p + u * D p) (Access.inputs n (even n)) :=
    ((Walk.pos_memLp le_rfl).integrable (by norm_num)).add
      (((Dl 0).integrable (by norm_num)).const_mul u)
  have mo : Measurable fun x : Access.Input 1 (m + 1) => ∑ j, x.2 j + u • U x := by fun_prop
  have val : ∀ f : ℝ → ℝ, Continuous f → ∫ x, f (x 0) ∂(Access.outputLaw (m + 1) (coarse q n) u U) =
      ∫ p, f ((seeded n).pos n p + u * D p) ∂(Access.inputs n (even n)) := by
    intro f cf
    have mf : Measurable fun x : Fin 1 → ℝ => f (x 0) := (cf.comp (continuous_apply 0)).measurable
    unfold Access.outputLaw
    rw [integral_map mo.aemeasurable mf.aestronglyMeasurable,
      ← push _ (cf.comp_aestronglyMeasurable i0.1)]
    refine integral_congr_ae (Eventually.of_forall fun p => ?_)
    have s := sums p
    have a : (seeded n).pos n (Φ p) = ∑ i, (Φ p).2 i 0 := by
      rw [seeded_pos le_rfl]
      exact Finset.sum_congr rfl fun i _ => by rw [if_pos i.2, one_mul]
    simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [a, s]
  refine ⟨?_, ?_⟩
  swap
  · rw [val (fun x => x) continuous_id, integral_add ((Walk.pos_memLp le_rfl).integrable (by norm_num))
      (((Dl 0).integrable (by norm_num)).const_mul u), integral_const_mul, pos_mean _ le_rfl,
      place_mean hT mono', mul_zero, add_zero]
  rw [val (fun x => |x|) continuous_abs]
  have sg := place_sign (q := q) (c := c) (m := m) hT
  have e3 : ∑ l ∈ Finset.range m, √(width q (l + 1) / n * g l) =
      ∫ p, T p * D p ∂(Access.inputs n (even n)) := by
    rw [hD, sg]
    exact Finset.sum_congr rfl fun l hl => (c1 l (Finset.mem_range.1 hl)).symm
  rw [e3, ← integral_const_mul, ← integral_add
    (Walk.sign_int hT ((Walk.pos_memLp le_rfl).integrable (by norm_num)))
    ((Walk.sign_int hT ((Dl 0).integrable (by norm_num))).const_mul u)]
  refine integral_mono ?_ i0.abs fun p => ?_
  · exact (Walk.sign_int hT ((Walk.pos_memLp le_rfl).integrable (by norm_num))).add
      ((Walk.sign_int hT ((Dl 0).integrable (by norm_num))).const_mul u)
  · have a := Walk.sign_loss hT ((seeded n).pos n p + u * D p) p
    simp only
    linarith

end GaussianRounds
