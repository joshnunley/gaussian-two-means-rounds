import RoundAssigned
import RoundUneven
import Mathlib.Analysis.SpecialFunctions.Arsinh

/-! Deterministic comparison of two free centers with the score of the split they induce. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology

noncomputable section

namespace GaussianRounds

section split
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n : ℕ} {x : Fin n → E}

/-- Training gain of two centers over the origin, per observation. -/
def trained (x : Fin n → E) (cp cm : E) : ℝ :=
  (n : ℝ)⁻¹ * ∑ i, (‖x i‖ ^ 2 - min (‖x i - cp‖ ^ 2) (‖x i - cm‖ ^ 2))

/-- Sum over a group divided by the sample size. -/
def part (x : Fin n → E) (S : Finset (Fin n)) : E := (n : ℝ)⁻¹ • ∑ i ∈ S, x i

/-- Mean of the sample. -/
def middle (x : Fin n → E) : E := (n : ℝ)⁻¹ • ∑ i, x i

/-- Share of a group. -/
def share (S : Finset (Fin n)) : ℝ := (S.card : ℝ) / n

lemma part_add (x : Fin n → E) (S : Finset (Fin n)) : part x Sᶜ + part x S = middle x := by
  unfold part middle
  rw [← smul_add, add_comm, Finset.sum_add_sum_compl]

lemma share_add (hn : 0 < n) (S : Finset (Fin n)) : share Sᶜ + share S = 1 := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have a := Finset.card_add_card_compl S
  rw [Fintype.card_fin] at a
  unfold share
  rw [← add_div, div_eq_one_iff_eq hn']
  exact_mod_cast (add_comm _ _).trans a

lemma share_nonneg (S : Finset (Fin n)) : 0 ≤ share S := by unfold share; positivity

lemma share_pos (hn : 0 < n) {S : Finset (Fin n)} (hS : S.Nonempty) : 0 < share S := by
  have a : (0 : ℝ) < S.card := by exact_mod_cast hS.card_pos
  have b : (0 : ℝ) < n := by exact_mod_cast hn
  exact div_pos a b

lemma trained_split (x : Fin n → E) (cp cm : E) : ∃ S : Finset (Fin n), trained x cp cm =
    (2 * Inner.inner ℝ cp (part x Sᶜ) - share Sᶜ * ‖cp‖ ^ 2) +
      (2 * Inner.inner ℝ cm (part x S) - share S * ‖cm‖ ^ 2) := by
  classical
  refine ⟨Finset.univ.filter fun i => ‖x i - cm‖ ^ 2 < ‖x i - cp‖ ^ 2, ?_⟩
  set S := Finset.univ.filter fun i => ‖x i - cm‖ ^ 2 < ‖x i - cp‖ ^ 2 with hS
  have on : ∀ (c : E) (T : Finset (Fin n)), (n : ℝ)⁻¹ * ∑ i ∈ T, (2 * Inner.inner ℝ c (x i) - ‖c‖ ^ 2) =
      2 * Inner.inner ℝ c (part x T) - share T * ‖c‖ ^ 2 := fun c T => by
    unfold part share
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← inner_sum, Finset.sum_const, nsmul_eq_mul,
      real_inner_smul_right]
    ring
  unfold trained
  rw [← Finset.sum_compl_add_sum S, mul_add, ← on, ← on]
  congr 2
  · refine Finset.sum_congr rfl fun i hi => ?_
    have h : ¬ ‖x i - cm‖ ^ 2 < ‖x i - cp‖ ^ 2 := by simpa [hS] using hi
    rw [min_eq_left (not_lt.1 h), assignedRow]
  · refine Finset.sum_congr rfl fun i hi => ?_
    have h : ‖x i - cm‖ ^ 2 < ‖x i - cp‖ ^ 2 := by simpa [hS] using hi
    rw [min_eq_right h.le, assignedRow]

/-- Normalized contrast of a split in one direction. -/
def contrast (x : Fin n → E) (S : Finset (Fin n)) (q : E) : ℝ :=
  (share S * Inner.inner ℝ q (middle x) - Inner.inner ℝ q (part x S)) / √(share Sᶜ * share S)

lemma contrast_neg (x : Fin n → E) (S : Finset (Fin n)) (q : E) :
    contrast x S (-q) = -contrast x S q := by
  unfold contrast; rw [inner_neg_left, inner_neg_left]; ring

/-- Gain of two centers whose difference has a given direction. -/
lemma split_line (hn : 0 < n) {B : ℝ} {q cp cm : E} {r : ℝ} (hq : ‖q‖ = 1) (hd : cp - cm = r • q)
    {S : Finset (Fin n)} (hc : S.card ≤ Sᶜ.card) (h : S.Nonempty → |contrast x S q| ≤ B) :
    (2 * Inner.inner ℝ cp (part x Sᶜ) - share Sᶜ * ‖cp‖ ^ 2) +
      (2 * Inner.inner ℝ cm (part x S) - share S * ‖cm‖ ^ 2) ≤ ‖middle x‖ ^ 2 + B ^ 2 := by
  have sum := share_add hn S
  have pa := part_add x S
  rcases S.eq_empty_or_nonempty with rfl | hS
  · have e0 : part x (∅ : Finset (Fin n)) = 0 := by simp [part]
    have s0 : share (∅ : Finset (Fin n)) = 0 := by simp [share]
    rw [e0, add_zero] at pa
    rw [s0, add_zero] at sum
    rw [e0, s0, pa, sum, inner_zero_right]
    have a := sq_nonneg ‖middle x - cp‖
    rw [norm_sub_sq_real, real_inner_comm] at a
    nlinarith [sq_nonneg B]
  set p := share Sᶜ
  set w := share S
  have w0 : 0 < w := share_pos hn hS
  have wp : w ≤ p := by
    simp only [w, p, share]
    gcongr
  have p0 : 0 < p := w0.trans_le wp
  set a := 2 * √(p * w)
  have s0 : 0 < √(p * w) := Real.sqrt_pos.2 (mul_pos p0 w0)
  have ss := Real.sq_sqrt (mul_pos p0 w0).le
  have a0 : 0 < a := by positivity
  have as : a ^ 2 = 1 - (p - w) ^ 2 := by
    simp only [a]; rw [mul_pow, ss]
    have : p = 1 - w := by linarith
    rw [this]; ring
  set v := w • middle x - part x S
  have hv : Inner.inner ℝ q v = a * contrast x S q / 2 := by
    have ce : contrast x S q =
      (w * Inner.inner ℝ q (middle x) - Inner.inner ℝ q (part x S)) / √(p * w) := rfl
    rw [ce, inner_sub_right, real_inner_smul_right]
    simp only [a]
    field_simp
  have key := assignmentGain cp cm (middle x) v q (h := contrast x S q) hq a0 as hd hv
  simp only at key
  have e1 : (1 + (p - w)) / 2 = p := by linarith
  have e2 : (1 - (p - w)) / 2 = w := by linarith
  rw [e1, e2] at key
  have e3 : p • middle x + v = part x Sᶜ := by
    simp only [v]
    rw [← add_sub_assoc, ← add_smul, sum, one_smul, ← pa, add_sub_cancel_right]
  have e4 : w • middle x - v = part x S := by simp only [v]; rw [sub_sub_cancel]
  rw [e3, e4] at key
  rw [key]
  have b3 : contrast x S q ^ 2 ≤ B ^ 2 := sq_le_sq' (abs_le.1 (h hS)).1 (abs_le.1 (h hS)).2
  have n1 := mul_nonneg p0.le (sq_nonneg
    ‖cp - middle x - ((1 - (p - w)) / a * contrast x S q) • q‖)
  have n2 := mul_nonneg w0.le (sq_nonneg
    ‖cm - middle x - ((-1 - (p - w)) / a * contrast x S q) • q‖)
  linarith

lemma split_le (hn : 0 < n) {B : ℝ} {e : E} (he : ‖e‖ = 1) {S : Finset (Fin n)}
    (hc : S.card ≤ Sᶜ.card) (h : S.Nonempty → ∀ q : E, ‖q‖ = 1 → contrast x S q ≤ B) (cp cm : E) :
    (2 * Inner.inner ℝ cp (part x Sᶜ) - share Sᶜ * ‖cp‖ ^ 2) +
      (2 * Inner.inner ℝ cm (part x S) - share S * ‖cm‖ ^ 2) ≤ ‖middle x‖ ^ 2 + B ^ 2 := by
  obtain ⟨q, r, hq, hd⟩ : ∃ (q : E) (r : ℝ), ‖q‖ = 1 ∧ cp - cm = r • q := by
    by_cases h0 : cp - cm = 0
    · exact ⟨e, 0, he, by rw [h0, zero_smul]⟩
    · have h1 : ‖cp - cm‖ ≠ 0 := norm_ne_zero_iff.2 h0
      refine ⟨‖cp - cm‖⁻¹ • (cp - cm), ‖cp - cm‖, ?_, ?_⟩
      · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ h1]
      · rw [smul_smul, mul_inv_cancel₀ h1, one_smul]
  refine split_line hn hq hd hc fun hS => abs_le.2 ⟨?_, h hS q hq⟩
  have b := h hS (-q) (by rw [norm_neg, hq])
  rw [contrast_neg] at b
  linarith

/-- Gain of two centers on a line against the contrast of the smaller group in its direction. -/
theorem trained_line (hn : 0 < n) {B : ℝ} {q cp cm : E} {r : ℝ} (hq : ‖q‖ = 1)
    (hd : cp - cm = r • q) (h : ∀ S : Finset (Fin n), S.Nonempty → S.card ≤ Sᶜ.card →
      |contrast x S q| ≤ B) : trained x cp cm ≤ ‖middle x‖ ^ 2 + B ^ 2 := by
  obtain ⟨S, hS⟩ := trained_split x cp cm
  rw [hS]
  rcases le_total S.card Sᶜ.card with hc | hc
  · exact split_line hn hq hd hc fun h1 => h S h1 hc
  · have a := split_line (x := x) (S := Sᶜ) (cp := cm) (cm := cp) (r := -r) hn hq
      (by rw [neg_smul, ← hd, neg_sub]) (by rwa [compl_compl])
      (fun h1 => h Sᶜ h1 (by rwa [compl_compl]))
    rw [compl_compl] at a
    linarith

/-- **Gain of two centers against the contrast of the smaller group.** -/
theorem trained_le (hn : 0 < n) {B : ℝ} {e : E} (he : ‖e‖ = 1)
    (h : ∀ S : Finset (Fin n), S.Nonempty → S.card ≤ Sᶜ.card → ∀ q : E, ‖q‖ = 1 →
      contrast x S q ≤ B) (cp cm : E) : trained x cp cm ≤ ‖middle x‖ ^ 2 + B ^ 2 := by
  obtain ⟨S, hS⟩ := trained_split x cp cm
  rw [hS]
  rcases le_total S.card Sᶜ.card with hc | hc
  · exact split_le hn he hc (fun h1 => h S h1 hc) cp cm
  · have a := split_le (x := x) (S := Sᶜ) hn he (by rwa [compl_compl])
      (fun h1 => h Sᶜ h1 (by rwa [compl_compl])) cm cp
    rw [compl_compl] at a
    linarith

/-- The contrast is an average of the skew function of the shifted projections. -/
theorem contrast_skew (hn : 0 < n) {S : Finset (Fin n)} (hS : S.Nonempty) (hc : S.card ≤ Sᶜ.card) :
    ∃ θ, 0 ≤ θ ∧ Real.sinh θ = (share Sᶜ - share S) / (2 * √(share Sᶜ * share S)) ∧
      (∀ ρ, 0 < ρ → ρ ≤ share S → Real.sinh θ ≤ 1 / ρ) ∧ ∀ (q : E) (ξ : ℝ),
      contrast x S q ≤ (n : ℝ)⁻¹ * ∑ i, skew θ (Inner.inner ℝ q (x i) + ξ) := by
  classical
  have sum := share_add hn S
  set p := share Sᶜ with hp
  set w := share S with hw
  have w0 : 0 < w := share_pos hn hS
  have wp : w ≤ p := by
    simp only [w, p, share]
    gcongr
  have p0 : 0 < p := w0.trans_le wp
  set b := √(p * w) with hb
  have s0 : 0 < b := Real.sqrt_pos.2 (mul_pos p0 w0)
  have ss : b ^ 2 = p * w := Real.sq_sqrt (mul_pos p0 w0).le
  have pe : p = 1 - w := by linarith
  set θ := Real.arsinh ((p - w) / (2 * b))
  have hs : Real.sinh θ = (p - w) / (2 * b) := Real.sinh_arsinh _
  have hch : Real.cosh θ = 1 / (2 * b) := by
    refine (sq_eq_sq₀ (Real.cosh_pos θ).le (by positivity : 0 ≤ 1 / (2 * b))).1 ?_
    rw [Real.cosh_sq, hs]
    field_simp
    rw [ss, pe]; ring
  have d0 : 0 ≤ (p - w) / (2 * b) := div_nonneg (by linarith) (by positivity)
  refine ⟨θ, Real.arsinh_nonneg_iff.2 d0, hs, fun ρ h0 h1 => ?_, fun q ξ => ?_⟩
  · rw [hs]
    have b1 : ρ ≤ 2 * b := by
      refine le_of_sq_le_sq ?_ (by positivity)
      rw [mul_pow, ss]
      have : ρ ^ 2 ≤ w ^ 2 := by gcongr
      nlinarith
    exact div_le_div₀ zero_le_one (by linarith) h0 b1
  · have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
    set s : Fin n → ℝ := fun i => if i ∈ S then -1 else 1
    have sb : ∀ i, |s i| ≤ 1 := fun i => by simp only [s]; split_ifs <;> simp
    have each : ∀ i, (Real.cosh θ * s i - Real.sinh θ) * (Inner.inner ℝ q (x i) + ξ) =
        1 / b * (w * Inner.inner ℝ q (x i) - if i ∈ S then Inner.inner ℝ q (x i) else 0) +
          ξ / b * (w - if i ∈ S then 1 else 0) := fun i => by
      simp only [s]; rw [hch, hs, pe]; split_ifs <;> field_simp <;> ring
    have t1 : (n : ℝ)⁻¹ * ∑ i, (Real.cosh θ * s i - Real.sinh θ) * (Inner.inner ℝ q (x i) + ξ) =
        contrast x S q := by
      simp only [each]
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_sub_distrib,
        Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_ite_mem, Finset.sum_ite_mem,
        Finset.univ_inter, Finset.sum_const, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, nsmul_eq_mul, mul_one, contrast, ← hb, middle, part, real_inner_smul_right,
        real_inner_smul_right, inner_sum, inner_sum, ← hw]
      have : (n : ℝ) * w = S.card := by simp only [w, share]; field_simp
      rw [this]
      field_simp
      ring
    rw [← t1]
    exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => skew_ge_sign θ _ (sb i))
      (by positivity)

/-- The contrast of a small group. -/
theorem contrast_small (hn : 0 < n) {S : Finset (Fin n)} (hS : S.Nonempty) {κ : ℝ}
    (h1 : ‖middle x‖ ≤ κ) (h2 : ‖part x S‖ ≤ √(share S) * κ) (hp : 0 < share Sᶜ) {q : E}
    (hq : ‖q‖ = 1) : contrast x S q ≤ κ * (√(share S) + 1) / √(share Sᶜ) := by
  set w := share S
  have w0 : 0 < w := share_pos hn hS
  have s0 : 0 < √w := Real.sqrt_pos.2 w0
  have t0 : 0 < √(share Sᶜ) := Real.sqrt_pos.2 hp
  have ss : √w * √w = w := Real.mul_self_sqrt w0.le
  have a1 := (real_inner_le_norm q (middle x)).trans (le_of_eq_of_le (by rw [hq, one_mul]) h1)
  have a2 := (abs_le.1 (abs_real_inner_le_norm q (part x S))).1
  rw [hq, one_mul] at a2
  have a3 := mul_le_mul_of_nonneg_left a1 w0.le
  rw [contrast, Real.sqrt_mul hp.le, div_le_div_iff₀ (mul_pos t0 s0) t0]
  have a4 : w * Inner.inner ℝ q (middle x) - Inner.inner ℝ q (part x S) ≤ √w * (κ * (√w + 1)) := by
    have : √w * (κ * (√w + 1)) = w * κ + √w * κ := by
      calc _ = (√w * √w) * κ + √w * κ := by ring
        _ = _ := by rw [ss]
    rw [this]; linarith
  have := mul_le_mul_of_nonneg_right a4 t0.le
  calc _ ≤ _ := this
    _ = _ := by ring

/-- Gain of two centers placed symmetrically around the mean. -/
theorem trained_ge (hn : 0 < n) {q : E} (hq : ‖q‖ = 1) {a : ℝ} (ha : 0 ≤ a) :
    ‖middle x‖ ^ 2 - a ^ 2 + 2 * a * ((n : ℝ)⁻¹ * ∑ i, |Inner.inner ℝ q (x i)| - |Inner.inner ℝ q (middle x)|) ≤
      trained x (middle x + a • q) (middle x - a • q) := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  set b := middle x with hb
  have each : ∀ i, 2 * Inner.inner ℝ b (x i) - ‖b‖ ^ 2 - a ^ 2 +
      2 * a * (|Inner.inner ℝ q (x i)| - |Inner.inner ℝ q b|) ≤
        ‖x i‖ ^ 2 - min (‖x i - (b + a • q)‖ ^ 2) (‖x i - (b - a • q)‖ ^ 2) := fun i => by
    have e1 := assignedRow (x i) (b + a • q)
    have e2 := assignedRow (x i) (b - a • q)
    rw [norm_add_sq_real b (a • q), inner_add_left, real_inner_smul_left, real_inner_smul_right, norm_smul, hq,
      mul_one, Real.norm_eq_abs, sq_abs, real_inner_comm q b] at e1
    rw [norm_sub_sq_real b (a • q), inner_sub_left, real_inner_smul_left, real_inner_smul_right, norm_smul, hq,
      mul_one, Real.norm_eq_abs, sq_abs, real_inner_comm q b] at e2
    have m1 := min_le_left (‖x i - (b + a • q)‖ ^ 2) (‖x i - (b - a • q)‖ ^ 2)
    have m2 := min_le_right (‖x i - (b + a • q)‖ ^ 2) (‖x i - (b - a • q)‖ ^ 2)
    have t := abs_sub_abs_le_abs_sub (Inner.inner ℝ q (x i)) (Inner.inner ℝ q b)
    have t' := mul_le_mul_of_nonneg_left t ha
    rcases abs_cases (Inner.inner ℝ q (x i) - Inner.inner ℝ q b) with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h] at t' <;>
      linarith
  unfold trained
  have s := mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => each i)
    (by positivity : 0 ≤ (n : ℝ)⁻¹)
  refine le_trans (le_of_eq ?_) s
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    ← Finset.mul_sum, ← inner_sum, Finset.sum_sub_distrib]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have : ∑ i, x i = (n : ℝ) • b := by rw [hb, middle, smul_smul, mul_inv_cancel₀ hn', one_smul]
  rw [this, real_inner_smul_right, real_inner_self_eq_norm_sq]
  field_simp
  ring

/-- Gain of two centers at different distances from the mean, against an average of the skew function. -/
theorem trained_skew (hn : 0 < n) {q : E} (hq : ‖q‖ = 1) (h θ : ℝ) :
    ∃ ξ : ℝ, ‖middle x‖ ^ 2 - h ^ 2 + 2 * h * ((n : ℝ)⁻¹ * ∑ i, skew θ (Inner.inner ℝ q (x i) + ξ)) ≤
      trained x (middle x + (h * Real.exp (-θ)) • q) (middle x - (h * Real.exp θ) • q) := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  set b := middle x with hb
  refine ⟨h * Real.sinh θ - Inner.inner ℝ q b, ?_⟩
  have p1 : Real.exp (-θ) = Real.cosh θ - Real.sinh θ := (Real.cosh_sub_sinh θ).symm
  have p2 : Real.exp θ = Real.cosh θ + Real.sinh θ := (Real.cosh_add_sinh θ).symm
  rw [p1, p2]
  have cs := Real.cosh_sq θ
  have each : ∀ i, 2 * Inner.inner ℝ b (x i) - ‖b‖ ^ 2 - h ^ 2 +
      2 * h * skew θ (Inner.inner ℝ q (x i) + (h * Real.sinh θ - Inner.inner ℝ q b)) ≤
        ‖x i‖ ^ 2 - min (‖x i - (b + (h * (Real.cosh θ - Real.sinh θ)) • q)‖ ^ 2)
          (‖x i - (b - (h * (Real.cosh θ + Real.sinh θ)) • q)‖ ^ 2) := fun i => by
    have e1 := assignedRow (x i) (b + (h * (Real.cosh θ - Real.sinh θ)) • q)
    have e2 := assignedRow (x i) (b - (h * (Real.cosh θ + Real.sinh θ)) • q)
    rw [norm_add_sq_real b, inner_add_left, real_inner_smul_left, real_inner_smul_right, norm_smul, hq,
      mul_one, Real.norm_eq_abs, sq_abs, real_inner_comm q b] at e1
    rw [norm_sub_sq_real b, inner_sub_left, real_inner_smul_left, real_inner_smul_right, norm_smul, hq,
      mul_one, Real.norm_eq_abs, sq_abs, real_inner_comm q b] at e2
    have m1 := min_le_left (‖x i - (b + (h * (Real.cosh θ - Real.sinh θ)) • q)‖ ^ 2)
      (‖x i - (b - (h * (Real.cosh θ + Real.sinh θ)) • q)‖ ^ 2)
    have m2 := min_le_right (‖x i - (b + (h * (Real.cosh θ - Real.sinh θ)) • q)‖ ^ 2)
      (‖x i - (b - (h * (Real.cosh θ + Real.sinh θ)) • q)‖ ^ 2)
    set y := Inner.inner ℝ q (x i)
    set z := Inner.inner ℝ q b
    set c := Real.cosh θ
    set s := Real.sinh θ
    unfold skew
    rcases abs_cases (y + (h * s - z)) with ⟨ha, _⟩ | ⟨ha, _⟩ <;> rw [ha]
    · have k : 2 * h * (c * (y + (h * s - z)) - s * (y + (h * s - z))) - h ^ 2 =
          2 * (h * (c - s)) * (y - z) - (h * (c - s)) ^ 2 := by linear_combination h ^ 2 * cs
      linarith
    · have k : 2 * h * (c * -(y + (h * s - z)) - s * (y + (h * s - z))) - h ^ 2 =
          -(2 * (h * (c + s)) * (y - z)) - (h * (c + s)) ^ 2 := by linear_combination h ^ 2 * cs
      linarith
  unfold trained
  have s := mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => each i)
    (by positivity : 0 ≤ (n : ℝ)⁻¹)
  refine le_trans (le_of_eq ?_) s
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    ← Finset.mul_sum, ← inner_sum]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have : ∑ i, x i = (n : ℝ) • b := by rw [hb, middle, smul_smul, mul_inv_cancel₀ hn', one_smul]
  rw [this, real_inner_smul_right, real_inner_self_eq_norm_sq]
  field_simp
  ring

end split

/-- Finitely many parameters of the skew function suffice on a bounded range. -/
theorem skew_net (ξ : ℝ → ℝ) (Θ : ℝ) {ε : ℝ} (hε : 0 < ε) : ∃ t : Finset ℝ, (∀ θ ∈ t, 0 ≤ θ) ∧
    ∀ θ ∈ Icc 0 Θ, ∃ θ' ∈ t, ∀ y, skew θ (y + ξ θ') ≤ skew θ' (y + ξ θ') + ε * (|y| + 1) := by
  set f : ℝ → ℝ → ℝ := fun θ' θ => |Real.cosh θ - Real.cosh θ'| + |Real.sinh θ - Real.sinh θ'|
  have cf : ∀ θ', Continuous (f θ') := fun θ' =>
    ((Real.continuous_cosh.sub continuous_const).abs).add
      ((Real.continuous_sinh.sub continuous_const).abs)
  obtain ⟨t, ht, hc⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := Θ)).elim_nhds_subcover
    (fun θ' => {θ | f θ' θ < ε / (1 + |ξ θ'|)}) fun θ' _ => by
      refine (isOpen_lt (cf θ') continuous_const).mem_nhds ?_
      simp only [f, mem_ofPred_eq, sub_self, abs_zero, add_zero]
      positivity
  refine ⟨t, fun θ h => (ht θ h).1, fun θ hθ => ?_⟩
  obtain ⟨θ', h1, h2⟩ := mem_iUnion₂.1 (hc hθ)
  refine ⟨θ', h1, fun y => ?_⟩
  set z := y + ξ θ'
  have a : skew θ z - skew θ' z = (Real.cosh θ - Real.cosh θ') * |z| -
      (Real.sinh θ - Real.sinh θ') * z := by unfold skew; ring
  have b1 := mul_le_mul_of_nonneg_right (le_abs_self (Real.cosh θ - Real.cosh θ')) (abs_nonneg z)
  have b2 := neg_abs_le ((Real.sinh θ - Real.sinh θ') * z)
  rw [abs_mul] at b2
  have b3 : f θ' θ * |z| ≤ ε / (1 + |ξ θ'|) * |z| :=
    mul_le_mul_of_nonneg_right (le_of_lt h2) (abs_nonneg z)
  have b4 : |z| ≤ (1 + |ξ θ'|) * (|y| + 1) := by
    have := abs_add_le y (ξ θ')
    nlinarith [abs_nonneg y, abs_nonneg (ξ θ')]
  have b5 : ε / (1 + |ξ θ'|) * |z| ≤ ε * (|y| + 1) := by
    refine (mul_le_mul_of_nonneg_left b4 (by positivity)).trans (le_of_eq ?_)
    field_simp
  simp only [f, add_mul] at b3
  linarith

end GaussianRounds

#print axioms GaussianRounds.trained_le
#print axioms GaussianRounds.contrast_skew
#print axioms GaussianRounds.skew_net
