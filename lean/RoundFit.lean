import RoundEven

/-! Two centers with nearly the largest gain: the groups have nearly equal size, the centers are close
to the two points at distance `A` from the mean on their line, and the direction of the line has
nearly the largest absolute score. -/

open Set Finset
noncomputable section
namespace GaussianRounds

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n : ℕ} {x : Fin n → E}

/-- An assignment to nearest centers: the points of `S` go to `cm`, the others to `cp`. -/
def Nearest (x : Fin n → E) (cp cm : E) (S : Finset (Fin n)) : Prop :=
  (∀ i ∈ S, ‖x i - cm‖ ≤ ‖x i - cp‖) ∧ ∀ i ∉ S, ‖x i - cp‖ ≤ ‖x i - cm‖

omit [InnerProductSpace ℝ E] in
lemma nearest_exists (x : Fin n → E) (cp cm : E) : ∃ S, Nearest x cp cm S := by
  classical
  refine ⟨Finset.univ.filter fun i => ‖x i - cm‖ ≤ ‖x i - cp‖, fun i hi => (Finset.mem_filter.1 hi).2,
    fun i hi => ?_⟩
  by_contra h
  exact hi (Finset.mem_filter.2 ⟨Finset.mem_univ _, (not_le.1 h).le⟩)

/-- Gain of centers for a given assignment. -/
def assigned (x : Fin n → E) (S : Finset (Fin n)) (cp cm : E) : ℝ :=
  (2 * Inner.inner ℝ cp (part x Sᶜ) - share Sᶜ * ‖cp‖ ^ 2) +
    (2 * Inner.inner ℝ cm (part x S) - share S * ‖cm‖ ^ 2)

lemma assigned_sum (x : Fin n → E) (S : Finset (Fin n)) (cp cm : E) : assigned x S cp cm =
    (n : ℝ)⁻¹ * (∑ i ∈ Sᶜ, (‖x i‖ ^ 2 - ‖x i - cp‖ ^ 2) + ∑ i ∈ S, (‖x i‖ ^ 2 - ‖x i - cm‖ ^ 2)) := by
  have on : ∀ (c : E) (T : Finset (Fin n)), (n : ℝ)⁻¹ * ∑ i ∈ T, (‖x i‖ ^ 2 - ‖x i - c‖ ^ 2) =
      2 * Inner.inner ℝ c (part x T) - share T * ‖c‖ ^ 2 := fun c T => by
    simp only [assignedRow]
    unfold part share
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← inner_sum, Finset.sum_const, nsmul_eq_mul,
      real_inner_smul_right]
    ring
  rw [mul_add, on, on, assigned]

/-- No assignment gains more than the nearest one. -/
lemma assigned_le (x : Fin n → E) (S : Finset (Fin n)) (cp cm : E) :
    assigned x S cp cm ≤ trained x cp cm := by
  classical
  rw [assigned_sum, trained, ← Finset.sum_compl_add_sum S]
  refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (by positivity)
  · exact Finset.sum_le_sum fun i _ => sub_le_sub_left (min_le_left _ _) _
  · exact Finset.sum_le_sum fun i _ => sub_le_sub_left (min_le_right _ _) _

lemma trained_near {cp cm : E} {S : Finset (Fin n)} (h : Nearest x cp cm S) :
    trained x cp cm = assigned x S cp cm := by
  classical
  rw [assigned_sum, trained, ← Finset.sum_compl_add_sum S]
  congr 2
  · refine Finset.sum_congr rfl fun i hi => ?_
    have a := pow_le_pow_left₀ (norm_nonneg _) (h.2 i (Finset.mem_compl.1 hi)) 2
    rw [min_eq_left a]
  · refine Finset.sum_congr rfl fun i hi => ?_
    have a := pow_le_pow_left₀ (norm_nonneg _) (h.1 i hi) 2
    rw [min_eq_right a]

lemma contrast_compl (hn : 0 < n) (x : Fin n → E) (S : Finset (Fin n)) (q : E) :
    contrast x Sᶜ q = -contrast x S q := by
  have a := share_add hn S
  have b := part_add x S
  have c : Inner.inner ℝ q (part x Sᶜ) + Inner.inner ℝ q (part x S) = Inner.inner ℝ q (middle x) := by
    rw [← inner_add_right, b]
  unfold contrast
  rw [compl_compl, mul_comm (share S), ← neg_div]
  congr 1
  have : share Sᶜ = 1 - share S := by linarith
  rw [this, ← c]; ring

/-- **Exact gain of two centers on a line** for an assignment with two nonempty groups. -/
lemma assigned_exact (hn : 0 < n) {q cp cm : E} {r : ℝ} (hq : ‖q‖ = 1) (hd : cp - cm = r • q)
    {S : Finset (Fin n)} (w0 : 0 < share S) (p0 : 0 < share Sᶜ) :
    assigned x S cp cm = ‖middle x‖ ^ 2 + contrast x S q ^ 2 -
      (share Sᶜ * ‖cp - middle x - (share S / √(share Sᶜ * share S) * contrast x S q) • q‖ ^ 2 +
        share S * ‖cm - middle x - (-(share Sᶜ / √(share Sᶜ * share S)) * contrast x S q) • q‖ ^ 2) := by
  have sum := share_add hn S
  have pa := part_add x S
  unfold assigned
  set p := share Sᶜ
  set w := share S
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
  have e5 : (1 - (p - w)) / a = w / √(p * w) := by
    have : 1 - (p - w) = 2 * w := by linarith
    rw [this]; simp only [a]; field_simp
  have e6 : (-1 - (p - w)) / a = -(p / √(p * w)) := by
    have : -1 - (p - w) = -(2 * p) := by linarith
    rw [this]; simp only [a]; field_simp
  rw [e1, e2, e5, e6] at key
  have e3 : p • middle x + v = part x Sᶜ := by
    simp only [v]
    rw [← add_sub_assoc, ← add_smul, sum, one_smul, ← pa, add_sub_cancel_right]
  have e4 : w • middle x - v = part x S := by simp only [v]; rw [sub_sub_cancel]
  rwa [e3, e4] at key

/-- With an empty group the gain is at most the squared norm of the mean. -/
lemma assigned_empty (hn : 0 < n) {cp cm : E} {S : Finset (Fin n)} (h : S = ∅ ∨ Sᶜ = ∅) :
    assigned x S cp cm ≤ ‖middle x‖ ^ 2 := by
  have sum := share_add hn S
  have pa := part_add x S
  have e0 : part x (∅ : Finset (Fin n)) = 0 := by simp [part]
  have s0 : share (∅ : Finset (Fin n)) = 0 := by simp [share]
  have one : ∀ c : E, 2 * Inner.inner ℝ c (middle x) - ‖c‖ ^ 2 ≤ ‖middle x‖ ^ 2 := fun c => by
    have a := sq_nonneg ‖middle x - c‖
    rw [norm_sub_sq_real, real_inner_comm] at a
    linarith
  unfold assigned
  rcases h with h | h
  · rw [h, e0, add_zero] at pa
    rw [h, s0, add_zero] at sum
    rw [h, e0, s0, pa, sum, inner_zero_right]
    linarith [one cp]
  · rw [h, e0, zero_add] at pa
    rw [h, s0, zero_add] at sum
    rw [h, e0, s0, pa, sum, inner_zero_right]
    linarith [one cm]

/-- The absolute score in a direction is at least the signed one. -/
lemma score_ge (hn : 0 < n) (S : Finset (Fin n)) {q : E} (h : 0 < share Sᶜ * share S) :
    2 * √(share Sᶜ * share S) * contrast x S q + (1 - 2 * share S) * Inner.inner ℝ q (middle x) ≤
      (n : ℝ)⁻¹ * ∑ i, |Inner.inner ℝ q (x i)| := by
  classical
  have b := part_add x S
  have c : Inner.inner ℝ q (part x Sᶜ) + Inner.inner ℝ q (part x S) = Inner.inner ℝ q (middle x) := by
    rw [← inner_add_right, b]
  have s0 : 0 < √(share Sᶜ * share S) := Real.sqrt_pos.2 h
  have e : √(share Sᶜ * share S) * contrast x S q =
      share S * Inner.inner ℝ q (middle x) - Inner.inner ℝ q (part x S) := by
    unfold contrast; field_simp
  have f : 2 * √(share Sᶜ * share S) * contrast x S q + (1 - 2 * share S) * Inner.inner ℝ q (middle x) =
      Inner.inner ℝ q (part x Sᶜ) - Inner.inner ℝ q (part x S) := by
    rw [mul_assoc, e, ← c]; ring
  rw [f, part, part, real_inner_smul_right, real_inner_smul_right, inner_sum, inner_sum, ← mul_sub,
    ← Finset.sum_compl_add_sum S, sub_eq_add_neg, ← Finset.sum_neg_distrib]
  refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (by positivity)
  · exact Finset.sum_le_sum fun i _ => le_abs_self _
  · exact Finset.sum_le_sum fun i _ => neg_le_abs _

/-- Scalar bounds for a nearly balanced split. -/
lemma ratio_near {p w δ : ℝ} (hs : p + w = 1) (hw : |w - 1 / 2| ≤ δ) (hδ : δ ≤ 1 / 8) :
    3 / 8 ≤ w ∧ 3 / 8 ≤ p ∧ |w / √(p * w) - 1| ≤ 6 * δ ∧ |p / √(p * w) - 1| ≤ 6 * δ ∧
      1 - 2 * δ ≤ 2 * √(p * w) ∧ √(p * w) ≤ 1 / 2 := by
  obtain ⟨h1, h2⟩ := abs_le.1 hw
  have w0 : 3 / 8 ≤ w := by linarith
  have p0 : 3 / 8 ≤ p := by linarith
  set b := √(p * w)
  have bs : b ^ 2 = p * w := Real.sq_sqrt (by positivity)
  have b0 : 3 / 8 ≤ b := Real.le_sqrt_of_sq_le (by nlinarith)
  have b1 : 1 / 2 - δ ≤ b := Real.le_sqrt_of_sq_le (by nlinarith)
  have b2 : b ≤ 1 / 2 := Real.sqrt_le_iff.2 ⟨by norm_num, by nlinarith [sq_nonneg (p - w)]⟩
  have bp : 0 < b := by linarith
  have near : ∀ y z : ℝ, 3 / 8 ≤ y → b ^ 2 = z * y → |y - z| ≤ 2 * δ → |y / b - 1| ≤ 6 * δ :=
    fun y z y0 hb hyz => by
      have e : (y / b - 1) * (b * (y + b)) = y * (y - z) := by
        field_simp; linear_combination -hb
      have q : 0 < b * (y + b) := by positivity
      have a : |y / b - 1| * (b * (y + b)) = y * |y - z| := by
        rw [← abs_of_pos q, ← abs_mul, e, abs_mul, abs_of_pos (by linarith : 0 < y)]
      have a2 : y * |y - z| ≤ y * (2 * δ) := by gcongr
      have d0 : 0 ≤ δ := by linarith [abs_nonneg (y - z)]
      have a3 : y * (2 * δ) ≤ 6 * δ * (b * (y + b)) := by
        have : y * 2 ≤ 6 * (b * (y + b)) := by nlinarith
        nlinarith
      exact le_of_mul_le_mul_right (a ▸ a2.trans a3) q
  refine ⟨w0, p0, near w p w0 bs ?_, near p w p0 (by rw [bs, mul_comm]) ?_, by linarith, b2⟩
  · rw [abs_le]; constructor <;> linarith
  · rw [abs_le]; constructor <;> linarith

/-- A number whose square is nearly `A ^ 2` and which is not far below zero is nearly `A`. -/
lemma near_top {A K e δ : ℝ} (hA : 0 < A) (hδ : 0 < δ) (δA : δ ≤ A / 2) (e2 : 2 * e ≤ A * δ)
    (K3 : A ^ 2 - 2 * e ≤ K ^ 2) (low : -δ ≤ K) : A - δ ≤ K := by
  by_contra h
  have h1 : K ^ 2 ≤ (A - δ) ^ 2 := sq_le_sq' (by linarith) (not_le.1 h).le
  have h2 : δ * δ ≤ A / 2 * δ := mul_le_mul_of_nonneg_right δA hδ.le
  have h3 := mul_pos hA hδ
  have h4 : (A - δ) ^ 2 = A ^ 2 - 2 * (A * δ) + δ * δ := by ring
  linarith

/-- Positions of two centers whose loss of gain is small. -/
lemma fit_place {m cp cm q : E} {p w b K r A e δ : ℝ} (hA : 0 < A) (hδ : 0 < δ) (δA : δ ≤ A / 2)
    (δ1 : δ ≤ 1) (e3 : 4 * (2 * e + 2 * A * e + e ^ 2) ≤ δ ^ 2) (eδ : e ≤ δ) (e2 : 2 * e ≤ A * δ)
    (hq : ‖q‖ = 1) (r0 : 0 < r) (hd : cp - cm = r • q) (sum : p + w = 1) (b0 : 0 < b)
    (w1 : 3 / 8 ≤ w) (p1 : 3 / 8 ≤ p) (t1 : |w / b - 1| ≤ 6 * δ) (t2 : |p / b - 1| ≤ 6 * δ)
    (b2 : b ≤ 1 / 2) (K1 : |K| ≤ A + e)
    (id : A ^ 2 - 2 * e ≤ K ^ 2 - (p * ‖cp - m - (w / b * K) • q‖ ^ 2 +
      w * ‖cm - m - (-(p / b) * K) • q‖ ^ 2)) :
    A - δ ≤ K ∧ ‖cp - (m + A • q)‖ ≤ (6 * A + 14) * δ ∧ ‖cm - (m - A • q)‖ ≤ (6 * A + 14) * δ := by
  generalize h₁ : cp - m - (w / b * K) • q = v₁ at id
  generalize h₂ : cm - m - (-(p / b) * K) • q = v₂ at id
  have K2 : K ^ 2 ≤ (A + e) ^ 2 := sq_le_sq' (abs_le.1 K1).1 (abs_le.1 K1).2
  have q1 : 0 ≤ p * ‖v₁‖ ^ 2 := mul_nonneg (by linarith) (sq_nonneg _)
  have q2 : 0 ≤ w * ‖v₂‖ ^ 2 := mul_nonneg (by linarith) (sq_nonneg _)
  have q3 := mul_le_mul_of_nonneg_right p1 (sq_nonneg ‖v₁‖)
  have q4 := mul_le_mul_of_nonneg_right w1 (sq_nonneg ‖v₂‖)
  have d1 : ‖v₁‖ ≤ δ := le_of_sq_le_sq (by linarith) hδ.le
  have d2 : ‖v₂‖ ≤ δ := le_of_sq_le_sq (by linarith) hδ.le
  have K3 : A ^ 2 - 2 * e ≤ K ^ 2 := by linarith
  have in1 := abs_le.1 ((abs_real_inner_le_norm q v₁).trans (by rw [hq, one_mul]))
  have in2 := abs_le.1 ((abs_real_inner_le_norm q v₂).trans (by rw [hq, one_mul]))
  have qq : Inner.inner ℝ q q = (1 : ℝ) := by rw [real_inner_self_eq_norm_sq, hq, one_pow]
  have rr : r = K / b + (Inner.inner ℝ q v₁ - Inner.inner ℝ q v₂) := by
    have a : v₁ - v₂ = r • q - (K / b) • q := by
      have : K / b = w / b * K - -(p / b) * K := by
        field_simp; linear_combination (-K) * sum
      rw [this, sub_smul, ← hd, ← h₁, ← h₂]; abel
    rw [← inner_sub_right, a, inner_sub_right, real_inner_smul_right, real_inner_smul_right, qq]; ring
  have low : -δ ≤ K := by
    by_contra hK
    have hK' : K < -δ := not_le.1 hK
    have h3 : -(2 * δ) ≤ K / b := by linarith [in1.2, in2.1]
    rw [le_div_iff₀ b0] at h3
    have h4 := mul_le_mul_of_nonneg_left b2 hδ.le
    linarith
  have K4 : A - δ ≤ K := near_top hA hδ δA e2 K3 low
  have K5 : K ≤ A + δ := by linarith [(abs_le.1 K1).2]
  have KA : |K - A| ≤ δ := abs_le.2 ⟨by linarith, by linarith⟩
  have shift : ∀ s : ℝ, |s - 1| ≤ 6 * δ → |s * K - A| ≤ 6 * δ * (A + e) + δ := fun s hs => by
    have e : s * K - A = (s - 1) * K + (K - A) := by ring
    rw [e]
    refine (abs_add_le _ _).trans (add_le_add ?_ KA)
    rw [abs_mul]
    exact mul_le_mul hs K1 (abs_nonneg _) (by positivity)
  have e6 : 6 * δ * e ≤ 6 * δ := by
    have h1 : e ≤ 1 := eδ.trans δ1
    have h2 := mul_le_mul_of_nonneg_left h1 hδ.le
    linarith
  refine ⟨K4, ?_, ?_⟩
  · have e : cp - (m + A • q) = v₁ + (w / b * K - A) • q := by rw [← h₁, sub_smul]; abel
    rw [e]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, hq, mul_one, Real.norm_eq_abs]
    linarith [shift _ t1]
  · have e : cm - (m - A • q) = v₂ - (p / b * K - A) • q := by
      rw [← h₂, sub_smul, neg_mul, neg_smul]; abel
    rw [e]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_smul, hq, mul_one, Real.norm_eq_abs]
    linarith [shift _ t2]

/-- **Shape of centers with nearly the largest gain.** -/
theorem fit_shape (hn : 0 < n) {A u e g δ : ℝ} (hA : 0 < A) (hδ : 0 < δ)
    (δ1 : δ ≤ 1 / 8) (δA : δ ≤ A / 2) (he : 0 < e) (e1 : 2 * e < g * (2 * A - g)) (e2 : 2 * e ≤ A * δ)
    (e3 : 4 * (2 * e + 2 * A * e + e ^ 2) ≤ δ ^ 2) (eδ : e ≤ δ)
    (H1 : |‖middle x‖ ^ 2 - u ^ 2| ≤ e)
    (H2 : ∀ S : Finset (Fin n), S.Nonempty → S.card ≤ Sᶜ.card → ∀ q : E, ‖q‖ = 1 →
      contrast x S q ≤ A + e)
    (H3 : ∀ S : Finset (Fin n), S.Nonempty → S.card ≤ Sᶜ.card → share S ≤ 1 / 2 - δ → ∀ q : E,
      ‖q‖ = 1 → contrast x S q ≤ A - g)
    {cp cm : E} (hT : u ^ 2 + A ^ 2 - e ≤ trained x cp cm) :
    ∃ (q : E) (r : ℝ), ‖q‖ = 1 ∧ 0 < r ∧ cp - cm = r • q ∧
      (∀ S, Nearest x cp cm S → |share S - 1 / 2| ≤ δ) ∧
      ‖cp - (middle x + A • q)‖ ≤ (6 * A + 2 * u ^ 2 + 14) * δ ∧
      ‖cm - (middle x - A • q)‖ ≤ (6 * A + 2 * u ^ 2 + 14) * δ ∧
      A - (6 * A + 2 * u ^ 2 + 14) * δ ≤ (n : ℝ)⁻¹ * ∑ i, |Inner.inner ℝ q (x i)| := by
  obtain ⟨m1, m2⟩ := abs_le.1 H1
  have room : u ^ 2 + e < u ^ 2 + A ^ 2 - e := by nlinarith
  -- both groups are nonempty
  have full : ∀ S, Nearest x cp cm S → S.Nonempty ∧ Sᶜ.Nonempty := fun S hS => by
    by_contra hc
    have hc' : S = ∅ ∨ Sᶜ = ∅ := by
      by_contra h
      rw [not_or] at h
      exact hc ⟨Finset.nonempty_iff_ne_empty.2 h.1, Finset.nonempty_iff_ne_empty.2 h.2⟩
    have := assigned_empty (x := x) hn (cp := cp) (cm := cm) hc'
    rw [← trained_near hS] at this
    linarith
  have ne : cp - cm ≠ 0 := fun h => by
    have h' : cp = cm := sub_eq_zero.1 h
    exact Finset.not_nonempty_empty (full ∅ ⟨fun i hi => absurd hi (Finset.notMem_empty i),
      fun i _ => by rw [h']⟩).1
  obtain ⟨q, r, hq, r0, hd⟩ : ∃ (q : E) (r : ℝ), ‖q‖ = 1 ∧ 0 < r ∧ cp - cm = r • q := by
    have h1 : 0 < ‖cp - cm‖ := norm_pos_iff.2 ne
    refine ⟨‖cp - cm‖⁻¹ • (cp - cm), ‖cp - cm‖, ?_, h1, ?_⟩
    · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ h1.ne']
    · rw [smul_smul, mul_inv_cancel₀ h1.ne', one_smul]
  have hq' : ‖-q‖ = 1 := by rw [norm_neg, hq]
  -- two-sided bounds for either group
  have two : ∀ (S : Finset (Fin n)) (B : ℝ), (∀ q : E, ‖q‖ = 1 → contrast x S q ≤ B) →
      |contrast x S q| ≤ B := fun S B h => by
    have a := h (-q) hq'
    rw [contrast_neg] at a
    exact abs_le.2 ⟨by linarith, h q hq⟩
  have bound : ∀ S, Nearest x cp cm S → |contrast x S q| ≤ A + e ∧
      (δ < |share S - 1 / 2| → |contrast x S q| ≤ A - g) := fun S hS => by
    obtain ⟨n1, n2⟩ := full S hS
    have sum := share_add hn S
    rcases le_total S.card Sᶜ.card with hc | hc
    · refine ⟨two S _ (H2 S n1 hc), fun h => two S _ (H3 S n1 hc ?_)⟩
      have : share S ≤ share Sᶜ := by unfold share; gcongr
      rw [abs_of_nonpos (by linarith)] at h; linarith
    · have hc' : Sᶜ.card ≤ Sᶜᶜ.card := by rwa [compl_compl]
      have e : |contrast x S q| = |contrast x Sᶜ q| := by rw [contrast_compl hn, abs_neg]
      rw [e]
      refine ⟨two _ _ (H2 _ n2 hc'), fun h => two _ _ (H3 _ n2 hc' ?_)⟩
      have : share Sᶜ ≤ share S := by unfold share; gcongr
      rw [abs_of_nonneg (by linarith)] at h; linarith
  have even : ∀ S, Nearest x cp cm S → |share S - 1 / 2| ≤ δ := fun S hS => by
    by_contra h
    obtain ⟨n1, n2⟩ := full S hS
    have w0 := share_pos hn n1
    have p0 := share_pos hn n2
    have a := assigned_exact (x := x) hn hq hd w0 p0
    rw [← trained_near hS] at a
    have b := (bound S hS).2 (not_le.1 h)
    have c : contrast x S q ^ 2 ≤ (A - g) ^ 2 := sq_le_sq' (abs_le.1 b).1 (abs_le.1 b).2
    have d1 := mul_nonneg p0.le (sq_nonneg
      ‖cp - middle x - (share S / √(share Sᶜ * share S) * contrast x S q) • q‖)
    have d2 := mul_nonneg w0.le (sq_nonneg
      ‖cm - middle x - (-(share Sᶜ / √(share Sᶜ * share S)) * contrast x S q) • q‖)
    nlinarith
  obtain ⟨S, hS⟩ := nearest_exists x cp cm
  obtain ⟨n1, n2⟩ := full S hS
  have w0 := share_pos hn n1
  have p0 := share_pos hn n2
  have id := assigned_exact (x := x) hn hq hd w0 p0
  rw [← trained_near hS] at id
  have K1 := (bound S hS).1
  have sg := score_ge (x := x) hn S (q := q) (mul_pos p0 w0)
  obtain ⟨w1, p1, t1, t2, b1, b2⟩ := ratio_near (share_add hn S) (even S hS) δ1
  have evS := abs_le.1 (even S hS)
  set p := share Sᶜ
  set w := share S
  set b := √(p * w)
  set K := contrast x S q
  have b0 : 0 < b := Real.sqrt_pos.2 (mul_pos p0 w0)
  obtain ⟨K4, c1, c2⟩ := fit_place (m := middle x) (A := A) (e := e) (δ := δ) hA hδ δA
    (by linarith) e3 eδ e2 hq r0 hd (share_add hn S) b0 w1 p1 t1 t2 b2 K1 (by linarith)
  have u0 := mul_nonneg (sq_nonneg u) hδ.le
  refine ⟨q, r, hq, r0, hd, even, c1.trans (by linarith), c2.trans (by linarith), ?_⟩
  · refine le_trans ?_ sg
    have mm : |Inner.inner ℝ q (middle x)| ≤ u ^ 2 + 2 := by
      refine (abs_real_inner_le_norm q _).trans ?_
      rw [hq, one_mul]
      have h1 := sq_nonneg (‖middle x‖ - 1)
      have h2 : (‖middle x‖ - 1) ^ 2 = ‖middle x‖ ^ 2 - 2 * ‖middle x‖ + 1 := by ring
      linarith [norm_nonneg (middle x)]
    have m3 : |(1 - 2 * w) * Inner.inner ℝ q (middle x)| ≤ 2 * δ * (u ^ 2 + 2) := by
      rw [abs_mul]
      refine mul_le_mul ?_ mm (abs_nonneg _) (by positivity)
      rw [abs_le]; constructor <;> linarith [evS.1, evS.2]
    have m4 := (abs_le.1 m3).1
    have m5 : (1 - 2 * δ) * (A - δ) ≤ 2 * b * K := by
      refine mul_le_mul b1 K4 (by linarith) (by positivity)
    nlinarith

end GaussianRounds

#print axioms GaussianRounds.fit_shape
