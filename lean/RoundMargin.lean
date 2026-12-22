import RoundPlaced
import RoundFlip

/-! Smallest margins of exact fits: deterministic lower bounds from optimality, and uniform bounds for the
lengths of the rows. -/

open MeasureTheory ProbabilityTheory Set Filter Matrix
open scoped Topology ENNReal

noncomputable section

namespace GaussianRounds

section fits
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n : ℕ} {x : Fin n → E}

/-- **Margins of an exact direction.** At a unit vector with the largest sum of absolute projections every
point has squared length at most this sum times its absolute projection. -/
theorem flip_gap {q : E} (hq : ‖q‖ = 1)
    (hmax : ∀ q' : E, ‖q'‖ = 1 → ∑ i, |Inner.inner ℝ q' (x i)| ≤ ∑ i, |Inner.inner ℝ q (x i)|) (i : Fin n) :
    ‖x i‖ ^ 2 ≤ (∑ j, |Inner.inner ℝ q (x j)|) * |Inner.inner ℝ q (x i)| := by
  classical
  set L := ∑ j, |Inner.inner ℝ q (x j)|
  have L0 : 0 ≤ L := Finset.sum_nonneg fun j _ => abs_nonneg _
  have bound : ∀ s : Fin n → ℝ, (∀ j, |s j| = 1) → ‖∑ j, s j • x j‖ ≤ L := fun s hs => by
    set z := ∑ j, s j • x j with hz
    by_cases h0 : z = 0
    · rw [h0, norm_zero]; exact L0
    have h1 : 0 < ‖z‖ := norm_pos_iff.2 h0
    have h2 : ‖‖z‖⁻¹ • z‖ = 1 := by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ h1.ne']
    refine le_trans ?_ (hmax _ h2)
    have h3 : Inner.inner ℝ (‖z‖⁻¹ • z) z = ‖z‖ := by
      rw [real_inner_smul_left, real_inner_self_eq_norm_sq]; field_simp
    have h4 : ∀ w : E, Inner.inner ℝ w z = ∑ j, s j * Inner.inner ℝ w (x j) := fun w => by
      rw [hz, inner_sum]
      exact Finset.sum_congr rfl fun j _ => real_inner_smul_right _ _ _
    refine (h3.symm.trans (h4 _)).trans_le ?_
    refine Finset.sum_le_sum fun j _ => (le_abs_self _).trans ?_
    rw [abs_mul, hs, one_mul]
  set s : Fin n → ℝ := fun j => if 0 ≤ (Inner.inner ℝ q (x j) : ℝ) then 1 else -1 with hs
  have s1 : ∀ j, |s j| = 1 := fun j => by simp only [s]; split_ifs <;> simp
  have s2 : ∀ j, s j * Inner.inner ℝ q (x j) = |Inner.inner ℝ q (x j)| := fun j => by
    simp only [s]; split_ifs with h
    · rw [one_mul, abs_of_nonneg h]
    · rw [abs_of_neg (not_le.1 h)]; ring
  set y := ∑ j, s j • x j with hy
  have qy : Inner.inner ℝ q y = L := by
    rw [hy, inner_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [real_inner_smul_right, s2]
  have ny := bound s s1
  have e : y = L • q := by
    refine sub_eq_zero.1 (norm_eq_zero.1 ((sq_eq_zero_iff).1 (le_antisymm ?_ (sq_nonneg _))))
    rw [norm_sub_sq_real, real_inner_smul_right, real_inner_comm, qy, norm_smul, hq, mul_one,
      Real.norm_eq_abs, sq_abs]
    have := pow_le_pow_left₀ (norm_nonneg _) ny 2
    nlinarith
  have ny' : ‖y‖ = L := by rw [e, norm_smul, hq, mul_one, Real.norm_eq_abs, abs_of_nonneg L0]
  have moved : ‖y - (2 * s i) • x i‖ ≤ ‖y‖ := by
    have a := bound (Function.update s i (-s i)) fun j => by
      by_cases h : j = i
      · rw [h, Function.update_self, abs_neg, s1]
      · rw [Function.update_of_ne h, s1]
    have b : ∑ j, Function.update s i (-s i) j • x j = y - (2 * s i) • x i := by
      rw [hy, ← Finset.add_sum_erase _ _ (Finset.mem_univ i),
        ← Finset.add_sum_erase _ _ (Finset.mem_univ i), Function.update_self]
      have c : ∑ j ∈ Finset.univ.erase i, Function.update s i (-s i) j • x j =
          ∑ j ∈ Finset.univ.erase i, s j • x j :=
        Finset.sum_congr rfl fun j hj => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
      rw [c]; module
    rw [← b, ny']; exact a
  have key := binaryFlip y (x i) (s i) (by rw [← sq_abs, s1, one_pow]) moved
  rw [e, real_inner_smul_left] at key
  rw [← s2]
  linarith

/-- Points equidistant from two centers. -/
def bisector (cp cm : E) : Set E := {z | ‖z - cp‖ = ‖z - cm‖}

/-- Distance to the bisector. -/
theorem bisector_dist {cp cm q : E} {r : ℝ} (hq : ‖q‖ = 1) (r0 : 0 < r) (hr : cp - cm = r • q) (z : E) :
    Metric.infDist z (bisector cp cm) = |‖z - cp‖ ^ 2 - ‖z - cm‖ ^ 2| / (2 * r) := by
  set y := (‖z - cp‖ ^ 2 - ‖z - cm‖ ^ 2) / (2 * r) with hy
  have ay : |‖z - cp‖ ^ 2 - ‖z - cm‖ ^ 2| / (2 * r) = |y| := by
    rw [hy, abs_div, abs_of_pos (by positivity : 0 < 2 * r)]
  -- moving a point changes the difference of squared distances linearly
  have move : ∀ w : E, ‖w - cp‖ ^ 2 - ‖w - cm‖ ^ 2 =
      2 * r * y + 2 * r * Inner.inner ℝ (z - w) q := fun w => by
    have a : ∀ c : E, ‖w - c‖ ^ 2 = ‖z - c‖ ^ 2 - 2 * Inner.inner ℝ (z - c) (z - w) + ‖z - w‖ ^ 2 :=
      fun c => by
        have : w - c = (z - c) - (z - w) := by abel
        rw [this, norm_sub_sq_real]
    have b : Inner.inner ℝ (z - cp) (z - w) - Inner.inner ℝ (z - cm) (z - w) =
        -(r * Inner.inner ℝ (z - w) q) := by
      have : (z - cp) - (z - cm) = -(r • q) := by rw [← hr]; abel
      rw [← inner_sub_left, this, inner_neg_left, real_inner_smul_left, real_inner_comm]
    have c : 2 * r * y = ‖z - cp‖ ^ 2 - ‖z - cm‖ ^ 2 := by rw [hy]; field_simp
    rw [a, a, c]
    linarith
  have mem : z + y • q ∈ bisector cp cm := by
    have a := move (z + y • q)
    have b : z - (z + y • q) = -(y • q) := by abel
    rw [b, inner_neg_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hq] at a
    have c : ‖z + y • q - cp‖ ^ 2 = ‖z + y • q - cm‖ ^ 2 := by linarith
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 c
  rw [ay]
  refine le_antisymm ?_ ((Metric.le_infDist ⟨_, mem⟩).2 fun w hw => ?_)
  · refine (Metric.infDist_le_dist_of_mem mem).trans (le_of_eq ?_)
    have b : z - (z + y • q) = -(y • q) := by abel
    rw [dist_eq_norm, b, norm_neg, norm_smul, hq, mul_one, Real.norm_eq_abs]
  · have a := move w
    have h : ‖w - cp‖ = ‖w - cm‖ := hw
    rw [h, sub_self] at a
    have b : y = -Inner.inner ℝ (z - w) q := by
      have : 2 * r * (y + Inner.inner ℝ (z - w) q) = 0 := by linarith
      have := (mul_eq_zero.1 this).resolve_left (by positivity)
      linarith
    rw [b, abs_neg, dist_eq_norm]
    have := abs_real_inner_le_norm (z - w) q
    rwa [hq, mul_one] at this

/-- Difference of squared distances through the projections on the line of the centers. -/
lemma dist_line {cp cm q : E} {r : ℝ} (hr : cp - cm = r • q) (z : E) :
    ‖z - cp‖ ^ 2 - ‖z - cm‖ ^ 2 =
      -(2 * r) * (Inner.inner ℝ q z - Inner.inner ℝ q ((1 / 2 : ℝ) • (cp + cm))) := by
  have a : cp = cm + r • q := by rw [← hr]; abel
  have e1 : z - cp = (z - cm) - r • q := by rw [a]; abel
  have e2 : (1 / 2 : ℝ) • (cp + cm) = cm + (r / 2) • q := by rw [a]; module
  rw [e1, norm_sub_sq_real, e2, inner_add_right, real_inner_smul_right, real_inner_smul_right,
    inner_sub_left, norm_smul, real_inner_self_eq_norm_sq, mul_pow, Real.norm_eq_abs, sq_abs,
    real_inner_comm q z, real_inner_comm q cm]
  ring

/-- Centers of an exact fit are the means of their groups. -/
lemma fit_mean (hn : 0 < n) {cp cm : E} (hmax : ∀ cp' cm', trained x cp' cm' ≤ trained x cp cm)
    {S : Finset (Fin n)} (hS : Nearest x cp cm S) :
    part x Sᶜ = share Sᶜ • cp ∧ part x S = share S • cm := by
  have sum := share_add hn S
  have p0 := share_nonneg Sᶜ
  have w0 := share_nonneg S
  have top : ∀ c c', assigned x S c c' ≤ assigned x S cp cm := fun c c' =>
    (assigned_le x S c c').trans ((hmax c c').trans (trained_near hS).le)
  have shift : ∀ (T : Finset (Fin n)) (c v : E), 2 * Inner.inner ℝ (c + v) (part x T) -
      share T * ‖c + v‖ ^ 2 = 2 * Inner.inner ℝ c (part x T) - share T * ‖c‖ ^ 2 +
        2 * Inner.inner ℝ v (part x T - share T • c) - share T * ‖v‖ ^ 2 := fun T c v => by
    rw [norm_add_sq_real, inner_add_left, inner_sub_right, real_inner_smul_right, real_inner_comm c v]
    ring
  have zero : ∀ T : Finset (Fin n), share T ≤ 1 → ∀ c, 2 * Inner.inner ℝ (part x T - share T • c)
      (part x T - share T • c) - share T * ‖part x T - share T • c‖ ^ 2 ≤ 0 →
        part x T = share T • c := fun T hT c h => by
    rw [real_inner_self_eq_norm_sq] at h
    have : ‖part x T - share T • c‖ ^ 2 ≤ 0 := by nlinarith [sq_nonneg ‖part x T - share T • c‖]
    exact sub_eq_zero.1 (norm_eq_zero.1 (sq_eq_zero_iff.1 (le_antisymm this (sq_nonneg _))))
  constructor
  · refine zero _ (by linarith) cp ?_
    have a := top (cp + (part x Sᶜ - share Sᶜ • cp)) cm
    unfold assigned at a
    rw [shift] at a
    linarith
  · refine zero _ (by linarith) cm ?_
    have a := top cp (cm + (part x S - share S • cm))
    unfold assigned at a
    rw [shift] at a
    linarith

/-- **Moving one point of an exact fit** to the other group, with both centers corrected, does not
increase the gain. -/
theorem stay_gap (hn : 0 < n) {cp cm : E} (hmax : ∀ cp' cm', trained x cp' cm' ≤ trained x cp cm)
    {S : Finset (Fin n)} (hS : Nearest x cp cm S) {i : Fin n} (hi : i ∈ S) :
    ‖x i - cm‖ ^ 2 * ((1 + 2 / n) ^ 2 - share S * (4 / n)) ≤
      ‖x i - cp‖ ^ 2 * ((1 - 2 / n) ^ 2 + share Sᶜ * (4 / n)) := by
  classical
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  obtain ⟨g1, g2⟩ := fit_mean hn hmax hS
  set P := x i - cp with hP
  set M := x i - cm with hM
  set v := (2 / n : ℝ) • P with hv
  set v' := -((2 / n : ℝ) • M) with hv'
  have lossS : assigned x S (cp + v) (cm + v') =
      assigned x S cp cm - (share Sᶜ * ‖v‖ ^ 2 + share S * ‖v'‖ ^ 2) := by
    unfold assigned
    rw [g1, g2, norm_add_sq_real, norm_add_sq_real]
    simp only [inner_add_left, real_inner_smul_right, real_inner_self_eq_norm_sq]
    rw [real_inner_comm cp v, real_inner_comm cm v']
    ring
  have move : assigned x (S.erase i) (cp + v) (cm + v') = assigned x S (cp + v) (cm + v') +
      (n : ℝ)⁻¹ * (‖x i - (cm + v')‖ ^ 2 - ‖x i - (cp + v)‖ ^ 2) := by
    rw [assigned_sum, assigned_sum, ← Finset.add_sum_erase S _ hi]
    have c : (S.erase i)ᶜ = insert i Sᶜ := by
      ext j; simp only [Finset.mem_compl, Finset.mem_erase, Finset.mem_insert]; tauto
    rw [c, Finset.sum_insert (by simpa using hi)]
    ring
  have top := (assigned_le x (S.erase i) (cp + v) (cm + v')).trans ((hmax _ _).trans (trained_near hS).le)
  rw [move, lossS] at top
  have e1 : x i - (cm + v') = (1 + 2 / n : ℝ) • M := by rw [hv', add_smul, one_smul, hM]; abel
  have e2 : x i - (cp + v) = (1 - 2 / n : ℝ) • P := by rw [hv, sub_smul, one_smul, hP]; abel
  have n1 : ‖v‖ ^ 2 = (2 / n) ^ 2 * ‖P‖ ^ 2 := by
    rw [hv, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  have n2 : ‖v'‖ ^ 2 = (2 / n) ^ 2 * ‖M‖ ^ 2 := by
    rw [hv', norm_neg, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  have n3 : ‖x i - (cm + v')‖ ^ 2 = (1 + 2 / n) ^ 2 * ‖M‖ ^ 2 := by
    rw [e1, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  have n4 : ‖x i - (cp + v)‖ ^ 2 = (1 - 2 / n) ^ 2 * ‖P‖ ^ 2 := by
    rw [e2, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  rw [n1, n2, n3, n4] at top
  have a : (n : ℝ)⁻¹ * ((1 + 2 / n) ^ 2 * ‖M‖ ^ 2 - (1 - 2 / n) ^ 2 * ‖P‖ ^ 2) ≤
      share Sᶜ * ((2 / n) ^ 2 * ‖P‖ ^ 2) + share S * ((2 / n) ^ 2 * ‖M‖ ^ 2) := by linarith
  rw [inv_mul_le_iff₀ hn'] at a
  have b : (n : ℝ) * (share Sᶜ * ((2 / n) ^ 2 * ‖P‖ ^ 2) + share S * ((2 / n) ^ 2 * ‖M‖ ^ 2)) =
      share Sᶜ * (4 / n) * ‖P‖ ^ 2 + share S * (4 / n) * ‖M‖ ^ 2 := by field_simp; ring
  rw [b] at a
  linarith

/-- The margin forced by `stay_gap` when all squared distances to the centers are close to `u ^ 2 n`. -/
lemma gap_value {n P M p w u η : ℝ} (hn : 1 ≤ n) (hη : 0 ≤ η) (sum : p + w = 1) (p0 : 0 ≤ p) (w0 : 0 ≤ w)
    (hP : |P - u ^ 2 * n| ≤ η * n) (hM : |M - u ^ 2 * n| ≤ η * n)
    (h : M * ((1 + 2 / n) ^ 2 - w * (4 / n)) ≤ P * ((1 - 2 / n) ^ 2 + p * (4 / n))) :
    4 * u ^ 2 - 20 * η ≤ P - M := by
  have n0 : 0 < n := by linarith
  obtain ⟨a1, a2⟩ := abs_le.1 hP
  obtain ⟨b1, b2⟩ := abs_le.1 hM
  have e : 4 * (P + M) + 4 * (M - P) / n - 4 * (p * P + w * M) ≤ (P - M) * n := by
    have f : (P * ((1 - 2 / n) ^ 2 + p * (4 / n)) - M * ((1 + 2 / n) ^ 2 - w * (4 / n))) * n =
        (P - M) * n - (4 * (P + M) + 4 * (M - P) / n - 4 * (p * P + w * M)) := by field_simp; ring
    have := mul_nonneg (sub_nonneg.2 h) n0.le
    linarith
  have c1 : -(8 * η * n) ≤ 4 * (M - P) / n := by
    have h1 : -(8 * η) ≤ 4 * (M - P) / n := by rw [le_div_iff₀ n0]; linarith
    have h2 : 8 * η ≤ 8 * η * n := le_mul_of_one_le_right (by positivity) hn
    linarith
  have c2 : p * P + w * M ≤ (u ^ 2 + η) * n := by
    have h1 := mul_le_mul_of_nonneg_left (show P ≤ (u ^ 2 + η) * n by linarith) p0
    have h2 := mul_le_mul_of_nonneg_left (show M ≤ (u ^ 2 + η) * n by linarith) w0
    have h3 : p * ((u ^ 2 + η) * n) + w * ((u ^ 2 + η) * n) = (u ^ 2 + η) * n := by
      rw [← add_mul, sum, one_mul]
    linarith
  refine le_of_mul_le_mul_right ?_ n0
  linarith

/-- **Margins of an exact fit of two centers.** -/
theorem fit_gap (hn : 0 < n) {cp cm : E} (hmax : ∀ cp' cm', trained x cp' cm' ≤ trained x cp cm)
    {u η : ℝ} (hη : 0 ≤ η) (i : Fin n) (hp : |‖x i - cp‖ ^ 2 - u ^ 2 * n| ≤ η * n)
    (hm : |‖x i - cm‖ ^ 2 - u ^ 2 * n| ≤ η * n) :
    4 * u ^ 2 - 20 * η ≤ |‖x i - cp‖ ^ 2 - ‖x i - cm‖ ^ 2| := by
  obtain ⟨S, hS⟩ := nearest_exists x cp cm
  have sum := share_add hn S
  have n1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  by_cases hi : i ∈ S
  · exact (gap_value n1 hη sum (share_nonneg _) (share_nonneg _) hp hm
      (stay_gap hn hmax hS hi)).trans (le_abs_self _)
  · have sw : ∀ c c' : E, trained x c c' = trained x c' c := fun c c' => by
      unfold trained; simp only [min_comm]
    have hmax' : ∀ c c' : E, trained x c c' ≤ trained x cm cp := fun c c' => by rw [sw cm]; exact hmax c c'
    have hS' : Nearest x cm cp Sᶜ := ⟨fun j hj => hS.2 j (Finset.mem_compl.1 hj), fun j hj =>
      hS.1 j (by simpa using hj)⟩
    have a := stay_gap hn hmax' hS' (Finset.mem_compl.2 hi)
    rw [compl_compl] at a
    rw [abs_sub_comm]
    exact (gap_value n1 hη ((add_comm _ _).trans sum) (share_nonneg _) (share_nonneg _) hm hp a).trans
      (le_abs_self _)

end fits

end GaussianRounds

#print axioms GaussianRounds.flip_gap
#print axioms GaussianRounds.bisector_dist
#print axioms GaussianRounds.fit_gap
