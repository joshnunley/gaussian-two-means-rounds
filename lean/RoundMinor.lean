import RoundSplit
import AccessTheorems
import AccessTail
import PursuitTrimCount

/-! Group sums of a Gaussian sample: the mean, and all groups of a small share at once. -/

open MeasureTheory ProbabilityTheory Set Filter Matrix
open scoped Topology ENNReal

noncomputable section

namespace GaussianRounds

open Access.Exposure

/-- Rows of a matrix as vectors of a Euclidean space. -/
def rows {n d : ℕ} (X : Matrix (Fin n) (Fin d) ℝ) (i : Fin n) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (X i)

/-- Squared length of the sum of a group of rows. -/
def mass {n d : ℕ} (X : Matrix (Fin n) (Fin d) ℝ) (S : Finset (Fin n)) : ℝ :=
  (∑ i ∈ S, X i) ⬝ᵥ ∑ i ∈ S, X i

lemma norm_part {n d : ℕ} (X : Matrix (Fin n) (Fin d) ℝ) (S : Finset (Fin n)) :
    ‖part (rows X) S‖ ^ 2 = mass X S / n ^ 2 := by
  have e : ∑ i ∈ S, rows X i = WithLp.toLp 2 (∑ i ∈ S, X i) := by
    ext j
    simp [rows]
  have f : ∀ j, (∑ i ∈ S, X i) j * (∑ i ∈ S, X i) j = (∑ i ∈ S, X i) j ^ 2 := fun j => (pow_two _).symm
  rw [part, norm_smul, mul_pow, e, EuclideanSpace.real_norm_sq_eq, mass, dotProduct, Real.norm_eq_abs,
    sq_abs]
  simp only [f]
  ring

lemma norm_middle {n d : ℕ} (X : Matrix (Fin n) (Fin d) ℝ) :
    ‖middle (rows X)‖ ^ 2 = mass X Finset.univ / n ^ 2 := norm_part X _

/-- A normalized group sum is a standard Gaussian vector. -/
lemma group_law {n : ℕ} (d : ℕ) {S : Finset (Fin n)} (hS : S.Nonempty) :
    MeasurePreserving (fun X : Matrix (Fin n) (Fin d) ℝ => (√S.card)⁻¹ • ∑ i ∈ S, X i)
      (gmat (Fin n) (Fin d)) (gv (Fin d)) := by
  classical
  have c0 : (0 : ℝ) < S.card := by exact_mod_cast hS.card_pos
  set b : Fin n → ℝ := fun i => if i ∈ S then (√S.card)⁻¹ else 0
  have hb : b ⬝ᵥ b = 1 := by
    have f : ∀ i, b i * b i = if i ∈ S then (√S.card)⁻¹ * (√S.card)⁻¹ else 0 := fun i => by
      simp only [b]; split_ifs <;> simp
    simp only [dotProduct, f]
    rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul, ← mul_inv,
      Real.mul_self_sqrt c0.le, mul_inv_cancel₀ c0.ne']
  have e : (fun X : Matrix (Fin n) (Fin d) ℝ => (√S.card)⁻¹ • ∑ i ∈ S, X i) =
      Prod.fst ∘ fun X : Fin n → Fin d → ℝ => ((∑ l, b l • X l), X) := by
    funext X
    simp only [Function.comp, b, ite_smul, zero_smul]
    rw [Finset.sum_ite_mem, Finset.univ_inter]
    ext j
    have f : (∑ i ∈ S, X i) j = ∑ i ∈ S, X i j := Finset.sum_apply j S fun i => X i
    rw [Pi.smul_apply, f, Finset.sum_apply, smul_eq_mul, Finset.mul_sum]
    rfl
  have m : Measurable fun X : Fin n → Fin d → ℝ => ((∑ l, b l • X l), X) := by fun_prop
  refine ⟨by rw [e]; exact measurable_fst.comp m, ?_⟩
  rw [e]
  change (gm (Fin n) (Fin d)).map _ = _
  rw [← Measure.map_map measurable_fst m, reveal_left b hb, Measure.map_map measurable_fst (by fun_prop)]
  exact (measurePreserving_fst (μ := gv (Fin d)) (ν := gm (Fin n) (Fin d))).map_eq

lemma mass_scale {n d : ℕ} (X : Matrix (Fin n) (Fin d) ℝ) {S : Finset (Fin n)} (hS : S.Nonempty) :
    ((√S.card)⁻¹ • ∑ i ∈ S, X i) ⬝ᵥ ((√S.card)⁻¹ • ∑ i ∈ S, X i) = mass X S / S.card := by
  have c0 : (0 : ℝ) < S.card := by exact_mod_cast hS.card_pos
  rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc, ← mul_inv,
    Real.mul_self_sqrt c0.le, mass]
  ring

lemma dot_meas (d : ℕ) : Measurable fun z : Fin d → ℝ => z ⬝ᵥ z := by unfold dotProduct; fun_prop

/-- Upper deviation of one group. -/
lemma group_upper {n : ℕ} (d : ℕ) {S : Finset (Fin n)} (hS : S.Nonempty) {s : ℝ} (hs : 1 < s) :
    gmat (Fin n) (Fin d) {X | s * d * S.card ≤ mass X S} ≤ ENNReal.ofReal (Real.exp (-(d * rate s))) := by
  have c0 : (0 : ℝ) < S.card := by exact_mod_cast hS.card_pos
  have e : {X : Matrix (Fin n) (Fin d) ℝ | s * d * S.card ≤ mass X S} =
      (fun X : Matrix (Fin n) (Fin d) ℝ => (√S.card)⁻¹ • ∑ i ∈ S, X i) ⁻¹' {z | s * d ≤ z ⬝ᵥ z} := by
    ext X
    rw [mem_ofPred_eq, mem_preimage, mem_ofPred_eq, mass_scale X hS, le_div_iff₀ c0]
  rw [e, (group_law d hS).measure_preimage
    (measurableSet_le measurable_const (dot_meas d)).nullMeasurableSet]
  have a := chi_upper (ι := Fin d) hs
  rw [Fintype.card_fin] at a
  rw [← ofReal_measureReal]
  exact ENNReal.ofReal_le_ofReal a

/-- Lower deviation of one group. -/
lemma group_lower {n : ℕ} (d : ℕ) {S : Finset (Fin n)} (hS : S.Nonempty) {s : ℝ} (h0 : 0 < s)
    (hs : s < 1) : gmat (Fin n) (Fin d) {X | mass X S ≤ s * d * S.card} ≤
      ENNReal.ofReal (Real.exp (-(d * rate s))) := by
  have c0 : (0 : ℝ) < S.card := by exact_mod_cast hS.card_pos
  have e : {X : Matrix (Fin n) (Fin d) ℝ | mass X S ≤ s * d * S.card} =
      (fun X : Matrix (Fin n) (Fin d) ℝ => (√S.card)⁻¹ • ∑ i ∈ S, X i) ⁻¹' {z | z ⬝ᵥ z ≤ s * d} := by
    ext X
    rw [mem_ofPred_eq, mem_preimage, mem_ofPred_eq, mass_scale X hS, div_le_iff₀ c0]
  rw [e, (group_law d hS).measure_preimage
    (measurableSet_le (dot_meas d) measurable_const).nullMeasurableSet]
  have a := chi_lower (ι := Fin d) h0 hs
  rw [Fintype.card_fin] at a
  rw [← ofReal_measureReal]
  exact ENNReal.ofReal_le_ofReal a

variable {n d : ℕ → ℕ} {u : ℝ}

lemma ratio_sq (hg : Access.Growing n d u) : Tendsto (fun k => (d k : ℝ) / n k) atTop (𝓝 (u ^ 2)) := by
  refine (hg.ratio.pow 2).congr fun k => ?_
  rw [Real.sq_sqrt (by positivity)]

/-- **The squared length of the mean** converges to the limiting ratio of the dimensions. -/
theorem middle_limit (hu : 0 < u) (hg : Access.Growing n d u) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun k => gmat (Fin (n k)) (Fin (d k)) {X | ε ≤ |‖middle (rows X)‖ ^ 2 - u ^ 2|})
      atTop (𝓝 0) := by
  set τ := min (1 / 2) (ε / (4 * u ^ 2)) with hτ
  have τ0 : 0 < τ := by positivity
  have τ1 : τ ≤ 1 / 2 := min_le_left _ _
  have τ2 : τ * (2 * u ^ 2) ≤ ε / 2 := by
    refine (mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)).trans (le_of_eq ?_)
    field_simp; norm_num
  set r := min (rate (1 + τ)) (rate (1 - τ))
  have r0 : 0 < r := lt_min (rate_pos (by linarith) (by linarith))
    (rate_pos (by linarith) (by linarith))
  refine Access.tendsto_of_small fun η hη => ?_
  have rt := (Metric.tendsto_nhds.1 (ratio_sq hg)) (min (u ^ 2) (ε / 2)) (by positivity)
  filter_upwards [Access.exp_small r0 hg.large (half_pos hη), rt] with k h1 h2
  have hn := hg.pos k
  have hn' : (0 : ℝ) < n k := by exact_mod_cast hn
  have hS : (Finset.univ : Finset (Fin (n k))).Nonempty := ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  have cc : ((Finset.univ : Finset (Fin (n k))).card : ℝ) = n k := by simp
  have small : ∀ s, r ≤ rate s → ENNReal.ofReal (Real.exp (-(d k * rate s))) ≤
      ENNReal.ofReal (η / 2) := fun s hs => by
    refine ENNReal.ofReal_le_ofReal (le_trans (Real.exp_le_exp.2 ?_) h1)
    have := mul_le_mul_of_nonneg_right hs (Nat.cast_nonneg (α := ℝ) (d k))
    linarith
  have a1 := (group_upper (d k) hS (s := 1 + τ) (by linarith)).trans (small _ (min_le_left _ _))
  have a2 := (group_lower (d k) hS (s := 1 - τ) (by linarith) (by linarith)).trans
    (small _ (min_le_right _ _))
  rw [cc] at a1 a2
  refine le_trans (measure_mono fun X hX => ?_) ((measure_union_le _ _).trans ((add_le_add a1 a2).trans
    (le_of_eq (by rw [← ENNReal.ofReal_add (by positivity) (by positivity), add_halves]))))
  by_contra hc
  rw [mem_union, mem_ofPred_eq, mem_ofPred_eq, not_or, not_le, not_le] at hc
  rw [mem_ofPred_eq, norm_middle] at hX
  rw [Real.dist_eq] at h2
  have h3 := abs_lt.1 (h2.trans_le (min_le_left _ _))
  have h4 := abs_lt.1 (h2.trans_le (min_le_right _ _))
  set q := (d k : ℝ) / n k
  have e : ∀ s : ℝ, s * d k * n k = s * q * (n k : ℝ) ^ 2 := fun s => by simp only [q]; field_simp
  rw [e, e] at hc
  have c1 := (div_lt_iff₀ (by positivity : (0 : ℝ) < (n k : ℝ) ^ 2)).2 hc.1
  have c2 := (lt_div_iff₀ (by positivity : (0 : ℝ) < (n k : ℝ) ^ 2)).2 hc.2
  have c3 : τ * q ≤ ε / 2 := le_trans (mul_le_mul_of_nonneg_left (by linarith) τ0.le) τ2
  refine absurd hX (not_le.2 (abs_lt.2 ⟨?_, ?_⟩)) <;> linarith

/-- **All small groups at once.** Outside an event of vanishing probability every nonempty group of a
sufficiently small share has squared length below `s` times its expected value. -/
theorem parts_small (hu : 0 < u) (hg : Access.Growing n d u) {s : ℝ} (hs : 1 < s) :
    ∃ ρ₀ > 0, ∀ ρ ≤ ρ₀, Tendsto (fun k => gmat (Fin (n k)) (Fin (d k))
      {X | ∃ S : Finset (Fin (n k)), S.Nonempty ∧ share S ≤ ρ ∧ s * d k * S.card ≤ mass X S})
        atTop (𝓝 0) := by
  have r0 : 0 < rate s := rate_pos (by linarith) (by linarith)
  obtain ⟨ρ₀, h0, hρ⟩ := Projection.Law.exists_rate (η := u ^ 2 * rate s / 4) (by positivity)
  refine ⟨ρ₀, h0, fun ρ h1 => Access.tendsto_of_small fun η hη => ?_⟩
  have rt := (ratio_sq hg).eventually (lt_mem_nhds (by have := pow_pos hu 2; linarith :
    u ^ 2 / 2 < u ^ 2))
  filter_upwards [Access.exp_small (half_pos r0) hg.large hη, rt] with k h2 h3
  have hn' : (0 : ℝ) < n k := by exact_mod_cast hg.pos k
  set K := Projection.Law.keeps (n k) ρ
  have sub : {X : Matrix (Fin (n k)) (Fin (d k)) ℝ | ∃ S : Finset (Fin (n k)), S.Nonempty ∧
      share S ≤ ρ ∧ s * d k * S.card ≤ mass X S} ⊆
        ⋃ T ∈ K, {X | Tᶜ.Nonempty ∧ s * d k * Tᶜ.card ≤ mass X Tᶜ} := by
    rintro X ⟨S, a, b, c⟩
    refine mem_iUnion₂.2 ⟨Sᶜ, Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩, ?_⟩
    · rw [compl_compl]; exact (div_le_iff₀ hn').1 b
    · rw [mem_ofPred_eq, compl_compl]; exact ⟨a, c⟩
  refine (measure_mono sub).trans ((measure_biUnion_finset_le _ _).trans ?_)
  have each : ∀ T ∈ K, gmat (Fin (n k)) (Fin (d k)) {X | Tᶜ.Nonempty ∧ s * d k * Tᶜ.card ≤ mass X Tᶜ} ≤
      ENNReal.ofReal (Real.exp (-(d k * rate s))) := fun T _ => by
    by_cases hT : Tᶜ.Nonempty
    · exact (measure_mono fun X hX => hX.2).trans (group_upper (d k) hT hs)
    · simp [hT]
  refine (Finset.sum_le_sum each).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal (le_trans ?_ h2)
  refine (mul_le_mul_of_nonneg_right (hρ ρ h1 (n k)) (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_add]
  refine Real.exp_le_exp.2 ?_
  have a : u ^ 2 / 2 * n k ≤ d k := ((lt_div_iff₀ hn').1 h3).le
  have b := mul_le_mul_of_nonneg_left a (by positivity : 0 ≤ rate s / 2)
  have c : u ^ 2 * rate s / 4 * n k = rate s / 2 * (u ^ 2 / 2 * n k) := by ring
  rw [c]; linarith

end GaussianRounds

#print axioms GaussianRounds.middle_limit
#print axioms GaussianRounds.parts_small
