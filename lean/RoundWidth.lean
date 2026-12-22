import RoundLoad

/-! The final value of the optimal reciprocal price is `u² / A`, where `A` is the optimal value. A
nearly optimal sign is played at a changed speed. Its score is still at most the value, for every
change of speed, and the last steps contribute little. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal Topology Interval ENNReal

set_option linter.unusedSectionVars false

noncomputable section

namespace GaussianRounds

variable {R : ℝ → ℝ} {u : ℝ}

/-- Change of time that sends `t` to `x` and is linear before and after. -/
def warp (t x s : ℝ) : ℝ := x / t * min s t + (1 - x) / (1 - t) * (max s t - t)

section warp
variable {t x : ℝ}

lemma warp_cont : Continuous (warp t x) := by unfold warp; fun_prop

lemma warp_mono (t0 : 0 < t) (t1 : t < 1) (x0 : 0 < x) (x1 : x < 1) : Monotone (warp t x) :=
  fun r s h => by
    have a : 0 ≤ x / t := by positivity
    have b : 0 ≤ (1 - x) / (1 - t) := div_nonneg (by linarith) (by linarith)
    unfold warp
    exact add_le_add (mul_le_mul_of_nonneg_left (min_le_min_right t h) a)
      (mul_le_mul_of_nonneg_left (sub_le_sub_right (max_le_max_right t h) t) b)

lemma warp_early (s : ℝ) (h : s ≤ t) : warp t x s = x / t * s := by
  unfold warp; rw [min_eq_left h, max_eq_right h]; ring

lemma warp_late (t0 : 0 < t) (s : ℝ) (h : t ≤ s) :
    warp t x s = (1 - x) / (1 - t) * s + (x - (1 - x) / (1 - t) * t) := by
  unfold warp; rw [min_eq_right h, max_eq_left h]
  have : x / t * t = x := div_mul_cancel₀ x t0.ne'
  rw [this]; ring

lemma warp_zero (t0 : 0 < t) : warp t x 0 = 0 := by rw [warp_early 0 t0.le, mul_zero]

lemma warp_one (t0 : 0 < t) (t1 : t < 1) : warp t x 1 = 1 := by
  rw [warp_late t0 1 t1.le]
  have : 1 - t ≠ 0 := by linarith
  field_simp; ring

lemma warp_mem (t0 : 0 < t) (t1 : t < 1) (x0 : 0 < x) (x1 : x < 1) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    warp t x s ∈ Icc (0 : ℝ) 1 := by
  have a := warp_mono t0 t1 x0 x1 hs.1
  have b := warp_mono t0 t1 x0 x1 hs.2
  rw [warp_zero t0] at a
  rw [warp_one t0 t1] at b
  exact ⟨a, b⟩

/-- Integrals after the change of time. -/
lemma warp_int (t0 : 0 < t) (t1 : t < 1) (x0 : 0 < x) (x1 : x < 1) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Icc 0 1)) : ∫ s in (0 : ℝ)..1, f (warp t x s) =
      t / x * (∫ s in (0 : ℝ)..x, f s) + (1 - t) / (1 - x) * ∫ s in x..1, f s := by
  have cg : ContinuousOn (fun s => f (warp t x s)) (Icc 0 1) :=
    hf.comp warp_cont.continuousOn fun s hs => warp_mem t0 t1 x0 x1 hs
  have i1 : IntervalIntegrable (fun s => f (warp t x s)) volume 0 t :=
    (cg.mono (ordConnected_Icc.uIcc_subset ⟨le_rfl, zero_le_one⟩ ⟨t0.le, t1.le⟩)).intervalIntegrable
  have i2 : IntervalIntegrable (fun s => f (warp t x s)) volume t 1 :=
    (cg.mono (ordConnected_Icc.uIcc_subset ⟨t0.le, t1.le⟩ ⟨zero_le_one, le_rfl⟩)).intervalIntegrable
  rw [← intervalIntegral.integral_add_adjacent_intervals i1 i2]
  congr 1
  · have a := intervalIntegral.integral_comp_mul_left (a := 0) (b := t) f
      (show x / t ≠ 0 from (div_pos x0 t0).ne')
    rw [mul_zero, div_mul_cancel₀ x t0.ne', inv_div, smul_eq_mul] at a
    rw [← a]
    refine intervalIntegral.integral_congr fun s hs => ?_
    rw [uIcc_of_le t0.le] at hs
    simp only [warp_early s hs.2]
  · have c0 : (1 - x) / (1 - t) ≠ 0 := (div_pos (by linarith) (by linarith)).ne'
    have a := intervalIntegral.integral_comp_mul_add (a := t) (b := 1) f c0
      (x - (1 - x) / (1 - t) * t)
    have e1 : (1 - x) / (1 - t) * t + (x - (1 - x) / (1 - t) * t) = x := by ring
    have e2 : (1 - x) / (1 - t) * 1 + (x - (1 - x) / (1 - t) * t) = 1 := by
      rw [← warp_late t0 1 t1.le, warp_one t0 t1]
    rw [e1, e2, inv_div, smul_eq_mul] at a
    rw [← a]
    refine intervalIntegral.integral_congr fun s hs => ?_
    rw [uIcc_of_le t1.le] at hs
    simp only [warp_late t0 s hs.1]

end warp

namespace Walk
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}

/-- Group ends for two speeds. -/
def ends (p q m j : ℕ) : ℕ := p * min j m + q * (j - m)

lemma ends_mono (p q m : ℕ) : Monotone (ends p q m) := fun i j h => by
  unfold ends
  exact add_le_add (Nat.mul_le_mul_left p (min_le_min_right m h))
    (Nat.mul_le_mul_left q (Nat.sub_le_sub_right h m))

lemma ends_early {p q m j : ℕ} (h : j < m) : ends p q m (j + 1) - ends p q m j = p := by
  unfold ends
  rw [min_eq_left h.le, min_eq_left (by omega : j + 1 ≤ m), Nat.sub_eq_zero_of_le h.le,
    Nat.sub_eq_zero_of_le (by omega : j + 1 ≤ m)]
  rw [mul_add, mul_one]; omega

lemma ends_late {p q m j : ℕ} (h : m ≤ j) : ends p q m (j + 1) - ends p q m j = q := by
  unfold ends
  rw [min_eq_right h, min_eq_right (by omega : m ≤ j + 1), show j + 1 - m = (j - m) + 1 by omega,
    mul_add, mul_one]
  omega

end Walk

section regroup
variable {k k' K M : ℕ}

/-- Speeds before and after the change. -/
def speed (k k' K M j : ℕ) : ℝ :=
  if j < k * M then √((k' : ℝ) / K / (k / K)) else √((1 - (k' : ℝ) / K) / (1 - k / K))

lemma ends_end (hk : k < K) (hk' : k' < K) :
    Walk.ends (k' * (K - k)) ((K - k') * k) (k * M) (K * M) = k * (K - k) * (K * M) := by
  unfold Walk.ends
  rw [min_eq_right (Nat.mul_le_mul_right M hk.le), ← Nat.sub_mul]
  zify [hk.le, hk'.le]
  ring

lemma ends_mesh (h0 : 0 < k) (hk : k < K) (h0' : 0 < k') (hk' : k' < K) (hM : 0 < M) (j : ℕ) :
    (speed k k' K M j)⁻¹ ^ 2 * ∑ i ∈ Finset.range
      (Walk.ends (k' * (K - k)) ((K - k') * k) (k * M) (j + 1) -
        Walk.ends (k' * (K - k)) ((K - k') * k) (k * M) j),
      ((mesh (k * (K - k) * (K * M)) (Walk.ends (k' * (K - k)) ((K - k') * k) (k * M) j + i) : ℝ≥0) : ℝ) =
      mesh (K * M) j := by
  have a1 : (0 : ℝ) < k := by exact_mod_cast h0
  have a2 : (0 : ℝ) < k' := by exact_mod_cast h0'
  have a3 : (0 : ℝ) < K := by exact_mod_cast h0.trans hk
  have a4 : (0 : ℝ) < K - k := sub_pos.2 (by exact_mod_cast hk)
  have a5 : (0 : ℝ) < K - k' := sub_pos.2 (by exact_mod_cast hk')
  have a6 : (0 : ℝ) < M := by exact_mod_cast hM
  simp only [mesh_coe, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have e1 : 1 - (k : ℝ) / K = (K - k) / K := by field_simp
  have e2 : 1 - (k' : ℝ) / K = (K - k') / K := by field_simp
  rcases lt_or_ge j (k * M) with hj | hj
  · rw [Walk.ends_early hj, speed, if_pos hj, inv_pow, Real.sq_sqrt (by positivity)]
    push_cast [Nat.cast_sub hk.le]; field_simp
  · rw [Walk.ends_late hj, speed, if_neg (not_lt.2 hj), e1, e2, inv_pow, Real.sq_sqrt (by positivity)]
    push_cast [Nat.cast_sub hk.le, Nat.cast_sub hk'.le]; field_simp

lemma ends_node (h0 : 0 < k) (hk : k < K) (hk' : k' < K) (hM : 0 < M) {j : ℕ} (hj : j ≤ K * M) :
    node (k * (K - k) * (K * M)) (Walk.ends (k' * (K - k)) ((K - k') * k) (k * M) j) =
      warp ((k : ℝ) / K) ((k' : ℝ) / K) (node (K * M) j) := by
  have a1 : (0 : ℝ) < k := by exact_mod_cast h0
  have a3 : (0 : ℝ) < K := by exact_mod_cast h0.trans hk
  have a4 : (0 : ℝ) < K - k := sub_pos.2 (by exact_mod_cast hk)
  have a6 : (0 : ℝ) < M := by exact_mod_cast hM
  have hj2 := Walk.ends_mono (k' * (K - k)) ((K - k') * k) (k * M) hj
  rw [ends_end hk hk'] at hj2
  rw [node_of_le hj, node_of_le hj2]
  have e1 : 1 - (k : ℝ) / K = (K - k) / K := by field_simp
  have e2 : 1 - (k' : ℝ) / K = (K - k') / K := by field_simp
  have tr : (k : ℝ) / K = ((k * M : ℕ) : ℝ) / ((K * M : ℕ) : ℝ) := by push_cast; field_simp
  rcases le_total j (k * M) with h | h
  · have h' : (j : ℝ) / ((K * M : ℕ) : ℝ) ≤ k / K := by rw [tr]; gcongr
    rw [warp_early _ h', Walk.ends, min_eq_left h, Nat.sub_eq_zero_of_le h]
    push_cast [Nat.cast_sub hk.le]; field_simp; ring
  · have h' : (k : ℝ) / K ≤ (j : ℝ) / ((K * M : ℕ) : ℝ) := by rw [tr]; gcongr
    rw [warp_late (by positivity) _ h', Walk.ends, min_eq_right h, e1, e2]
    push_cast [Nat.cast_sub hk.le, Nat.cast_sub hk'.le, Nat.cast_sub h]; field_simp; ring

/-- A walk whose signs, played at the changed speed, are signs of a uniform walk. -/
theorem regroup (cone : Cone R) (h0 : 0 < k) (hk : k < K) (h0' : 0 < k') (hk' : k' < K) (hM : 0 < M) :
    ∃ W : Walk (space (k * (K - k) * (K * M)) (mesh (k * (K - k) * (K * M)))) (K * M) (mesh (K * M)),
      ∀ S, W.Sign S →
        √((k' : ℝ) / K / (k / K)) * (∫ ω, S ω * W.pos (k * M) ω
            ∂(space (k * (K - k) * (K * M)) (mesh (k * (K - k) * (K * M))))) +
          √((1 - (k' : ℝ) / K) / (1 - k / K)) * (∫ ω, S ω * (W.pos (K * M) ω - W.pos (k * M) ω)
            ∂(space (k * (K - k) * (K * M)) (mesh (k * (K - k) * (K * M))))) +
          W.load (fun s => R (warp (k / K) (k' / K) s)) S / 2 ≤ value R := by
  have a1 : (0 : ℝ) < k := by exact_mod_cast h0
  have a2 : (0 : ℝ) < k' := by exact_mod_cast h0'
  have a3 : (0 : ℝ) < K := by exact_mod_cast h0.trans hk
  have a4 : (0 : ℝ) < K - k := sub_pos.2 (by exact_mod_cast hk)
  have a5 : (0 : ℝ) < K - k' := sub_pos.2 (by exact_mod_cast hk')
  have e1 : 1 - (k : ℝ) / K = (K - k) / K := by field_simp
  have e2 : 1 - (k' : ℝ) / K = (K - k') / K := by field_simp
  have n0 : 0 < K * M := Nat.mul_pos (h0.trans hk) hM
  have L0 : 0 < k * (K - k) * (K * M) := Nat.mul_pos (Nat.mul_pos h0 (by omega)) n0
  have rn : k * M ≤ K * M := Nat.mul_le_mul_right M hk.le
  have en := ends_end (M := M) hk hk'
  have hd := fun j (_ : j < K * M) => ends_mesh h0 hk h0' hk' hM j
  have hn := fun j (hj : j ≤ K * M) => (ends_node h0 hk hk' hM hj).symm
  have e0 : Walk.ends (k' * (K - k)) ((K - k') * k) (k * M) 0 = 0 := by simp [Walk.ends]
  generalize k * (K - k) * (K * M) = L at *
  generalize he : Walk.ends (k' * (K - k)) ((K - k') * k) (k * M) = e at *
  have me : Monotone e := he ▸ Walk.ends_mono _ _ _
  set a := √((k' : ℝ) / K / (k / K))
  set b := √((1 - (k' : ℝ) / K) / (1 - k / K))
  have a0 : 0 < a := Real.sqrt_pos.2 (by positivity)
  have b0 : 0 < b := Real.sqrt_pos.2 (by rw [e1, e2]; positivity)
  have c0 : ∀ j, speed k k' K M j ≠ 0 := fun j => by
    unfold speed; split_ifs; exacts [a0.ne', b0.ne']
  refine ⟨(canon L (mesh L)).group e me en.le (fun j => (speed k k' K M j)⁻¹) (mesh (K * M)) hd,
    fun S hS => ?_⟩
  have top := score_le_value cone L0 (canon L (mesh L)) (Walk.group_sign hS)
  have ld := Walk.group_load (R := R) (F := fun s => R (warp (k / K) (k' / K) s)) e0 en
    (fun i j hij _ => cone.anti (node_mem _ _) (node_mem _ _) (node_mono _ hij))
    (fun j hj => congrArg R (hn j hj)) n0 L0 hS
  have g := fun ω => (congrArg (fun r => (canon L (mesh L)).pos r ω) en.symm).trans
    (Walk.group_pos (W := canon L (mesh L)) (he := me) (hN := en.le) (hd := hd) e0
      (b := speed k k' K M) (fun j => mul_inv_cancel₀ (c0 j)) (K * M) ω)
  generalize (canon L (mesh L)).group e me en.le (fun j => (speed k k' K M j)⁻¹) (mesh (K * M)) hd = W at *
  have ps : ∀ ω, (canon L (mesh L)).pos L ω =
      a * W.pos (k * M) ω + b * (W.pos (K * M) ω - W.pos (k * M) ω) := fun ω => by
    rw [g, ← Finset.sum_range_add_sum_Ico _ rn]
    have q1 : ∑ j ∈ Finset.range (k * M), speed k k' K M j * W.g j ω = a * W.pos (k * M) ω := by
      rw [Walk.pos, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j hj => by rw [speed, if_pos (Finset.mem_range.1 hj)]
    have q2 : ∑ j ∈ Finset.Ico (k * M) (K * M), speed k k' K M j * W.g j ω =
        b * (W.pos (K * M) ω - W.pos (k * M) ω) := by
      have : W.pos (K * M) ω - W.pos (k * M) ω = ∑ j ∈ Finset.Ico (k * M) (K * M), W.g j ω := by
        rw [Walk.pos, Walk.pos, Finset.sum_Ico_eq_sub _ rn]
      rw [this, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j hj => by
        rw [speed, if_neg (not_lt.2 (Finset.mem_Ico.1 hj).1)]
    rw [q1, q2]
  have ir : Integrable (fun ω => S ω * W.pos (k * M) ω) (space L (mesh L)) :=
    Walk.sign_int hS ((Walk.pos_memLp (W := W) rn).integrable (by norm_num))
  have in' : Integrable (fun ω => S ω * W.pos (K * M) ω) (space L (mesh L)) :=
    Walk.sign_int hS ((Walk.pos_memLp (W := W) le_rfl).integrable (by norm_num))
  have id : Integrable (fun ω => S ω * (W.pos (K * M) ω - W.pos (k * M) ω)) (space L (mesh L)) :=
    (in'.sub ir).congr (Eventually.of_forall fun ω => (mul_sub _ _ _).symm)
  have f1 : ∫ ω, S ω * (canon L (mesh L)).pos L ω ∂(space L (mesh L)) =
      a * (∫ ω, S ω * W.pos (k * M) ω ∂(space L (mesh L))) +
        b * ∫ ω, S ω * (W.pos (K * M) ω - W.pos (k * M) ω) ∂(space L (mesh L)) := by
    have : ∀ ω, S ω * (canon L (mesh L)).pos L ω = a * (S ω * W.pos (k * M) ω) +
        b * (S ω * (W.pos (K * M) ω - W.pos (k * M) ω)) := fun ω => by rw [ps]; ring
    simp only [this]
    rw [integral_add (ir.const_mul _) (id.const_mul _), integral_const_mul, integral_const_mul]
  unfold Walk.score at top
  rw [f1] at top
  linarith

end regroup

/-- The last steps of nearly optimal signs contribute at most `δ (1 - t)`. -/
def Calm (R : ℝ → ℝ) (t δ : ℝ) : Prop := ∃ e > 0, ∃ i₀ : ℕ, ∀ i ≥ i₀, ∀ k : ℕ, (k : ℝ) = t * 2 ^ i →
  ∃ M₀ : ℕ, ∀ M ≥ M₀, 0 < M → ∀ {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (W : Walk μ (2 ^ i * M) (mesh (2 ^ i * M))) (S : Ω → ℝ), W.Sign S →
    value R - W.score R S ≤ e →
      |∫ ω, S ω * (W.pos (2 ^ i * M) ω - W.pos (k * M) ω) ∂μ| ≤ δ * (1 - t)

/-- **Any change of speed keeps the score below the value.** -/
theorem speed_change (h : Best u R) (hu : 0 < u) {m k₀ k₁ : ℕ} (h0 : 0 < k₀) (h0' : k₀ < 2 ^ m)
    (h1 : 0 < k₁) (h1' : k₁ < 2 ^ m) {t x δ : ℝ} (ht : t = k₀ / 2 ^ m) (hx : x = k₁ / 2 ^ m)
    (hl : Calm R t δ) :
    √(x / t) * (value R - (∫ s in (0 : ℝ)..1, R s * pace u R s) / 2) +
      (∫ s in (0 : ℝ)..1, R (warp t x s) * pace u R s) / 2 ≤
      value R + |√((1 - x) / (1 - t)) - √(x / t)| * (δ * (1 - t)) := by
  have cone := h.1.toCone
  have P0 : (0 : ℝ) < 2 ^ m := by positivity
  have k0r : (0 : ℝ) < k₀ := by exact_mod_cast h0
  have k1r : (0 : ℝ) < k₁ := by exact_mod_cast h1
  have t0 : 0 < t := by rw [ht]; positivity
  have x0 : 0 < x := by rw [hx]; positivity
  have t1 : t < 1 := by rw [ht, div_lt_one P0]; exact_mod_cast h0'
  have x1 : x < 1 := by rw [hx, div_lt_one P0]; exact_mod_cast h1'
  have aF : AntitoneOn (fun s => R (warp t x s)) (Icc 0 1) := fun r hr s hs hrs =>
    cone.anti (warp_mem t0 t1 x0 x1 hr) (warp_mem t0 t1 x0 x1 hs) (warp_mono t0 t1 x0 x1 hrs)
  have cF : ContinuousOn (fun s => R (warp t x s)) (Icc 0 1) :=
    cone.cont.comp warp_cont.continuousOn fun s hs => warp_mem t0 t1 x0 x1 hs
  have a0 : 0 < √(x / t) := Real.sqrt_pos.2 (by positivity)
  refine le_of_forall_pos_le_add fun η hη => ?_
  obtain ⟨ε, ε0, hε⟩ : ∃ ε > 0, ε * (2 * √(x / t) + 1) = η :=
    ⟨η / (2 * √(x / t) + 1), by positivity, by field_simp⟩
  obtain ⟨e₁, he₁, i₁, H₁⟩ := load_near h hu cone.anti cone.cont ε0
  obtain ⟨e₂, he₂, i₂, H₂⟩ := load_near h hu aF cF ε0
  obtain ⟨e₃, he₃, i₃, H₃⟩ := hl
  obtain ⟨i, im, ii1, ii2, ii3⟩ : ∃ i, m ≤ i ∧ i₁ ≤ i ∧ i₂ ≤ i ∧ i₃ ≤ i :=
    ⟨m + i₁ + i₂ + i₃, by omega, by omega, by omega, by omega⟩
  have w0 : 0 < 2 ^ (i - m) := by positivity
  have eK : 2 ^ i = 2 ^ m * 2 ^ (i - m) := by rw [← pow_add, Nat.add_sub_cancel' im]
  have eKr : (2 : ℝ) ^ i = 2 ^ m * 2 ^ (i - m) := by rw [← pow_add, Nat.add_sub_cancel' im]
  have kK : k₀ * 2 ^ (i - m) < 2 ^ i := by rw [eK]; exact Nat.mul_lt_mul_of_pos_right h0' w0
  have kK' : k₁ * 2 ^ (i - m) < 2 ^ i := by rw [eK]; exact Nat.mul_lt_mul_of_pos_right h1' w0
  have tk : ((k₀ * 2 ^ (i - m) : ℕ) : ℝ) / ((2 ^ i : ℕ) : ℝ) = t := by
    rw [ht]; push_cast; rw [eKr]; field_simp
  have xk : ((k₁ * 2 ^ (i - m) : ℕ) : ℝ) / ((2 ^ i : ℕ) : ℝ) = x := by
    rw [hx]; push_cast; rw [eKr]; field_simp
  obtain ⟨M₁, J₁⟩ := H₁ i ii1
  obtain ⟨M₂, J₂⟩ := H₂ i ii2
  obtain ⟨M₃, J₃⟩ := H₃ i ii3 (k₀ * 2 ^ (i - m)) (by rw [ht]; push_cast; rw [eKr]; field_simp)
  obtain ⟨M, hM, hM0, rd⟩ := ready cone (lt_min ε0 (lt_min he₁ (lt_min he₂ he₃)))
    (K := 2 ^ i) (by positivity) (M₁ + M₂ + M₃)
  obtain ⟨W, hW⟩ := regroup cone (Nat.mul_pos h0 w0) kK (Nat.mul_pos h1 w0) kK' hM0
  rw [tk, xk] at hW
  obtain ⟨S, hS, hv⟩ := rd W
  have top := hW S hS
  have g1 := J₁ M (by omega) hM0 W S hS (hv.trans ((min_le_right _ _).trans (min_le_left _ _)))
  have g2 := J₂ M (by omega) hM0 W S hS
    (hv.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))
  have g3 := J₃ M (by omega) hM0 W S hS
    (hv.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))))
  have g4 : value R - W.score R S ≤ ε := hv.trans (min_le_left _ _)
  have rn : k₀ * 2 ^ (i - m) * M ≤ 2 ^ i * M := Nat.mul_le_mul_right M kK.le
  generalize k₀ * 2 ^ (i - m) = k at *
  generalize k * (2 ^ i - k) * (2 ^ i * M) = L at *
  have ir : Integrable (fun ω => S ω * W.pos (k * M) ω) (space L (mesh L)) :=
    Walk.sign_int hS ((Walk.pos_memLp (W := W) rn).integrable (by norm_num))
  have in' : Integrable (fun ω => S ω * W.pos (2 ^ i * M) ω) (space L (mesh L)) :=
    Walk.sign_int hS ((Walk.pos_memLp (W := W) le_rfl).integrable (by norm_num))
  have f2 : ∫ ω, S ω * (W.pos (2 ^ i * M) ω - W.pos (k * M) ω) ∂(space L (mesh L)) =
      ∫ ω, S ω * W.pos (2 ^ i * M) ω ∂(space L (mesh L)) -
        ∫ ω, S ω * W.pos (k * M) ω ∂(space L (mesh L)) := by
    rw [← integral_sub in' ir]
    exact integral_congr_ae (Eventually.of_forall fun ω => mul_sub _ _ _)
  unfold Walk.score at g4
  have h1' := (abs_le.1 g1).2
  have h2' := (abs_le.1 g2).1
  generalize √(x / t) = a at *
  generalize √((1 - x) / (1 - t)) = b at *
  generalize ∫ ω, S ω * (W.pos (2 ^ i * M) ω - W.pos (k * M) ω) ∂(space L (mesh L)) = J at *
  generalize ∫ ω, S ω * W.pos (2 ^ i * M) ω ∂(space L (mesh L)) = Q at *
  generalize ∫ ω, S ω * W.pos (k * M) ω ∂(space L (mesh L)) = P at *
  have h3' : (a - b) * J ≤ |b - a| * (δ * (1 - t)) := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul, abs_sub_comm a b]
    exact mul_le_mul_of_nonneg_left g3 (abs_nonneg _)
  have h4 := mul_le_mul_of_nonneg_left (show value R - ε -
    (∫ s in (0 : ℝ)..1, R s * pace u R s) / 2 - ε / 2 - J ≤ P by linarith) a0.le
  nlinarith [mul_pos a0 ε0]

end GaussianRounds

#print axioms GaussianRounds.regroup
#print axioms GaussianRounds.speed_change
