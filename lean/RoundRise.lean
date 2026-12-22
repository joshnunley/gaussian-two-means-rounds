import RoundLopsided

/-! The slope of the recursion at a positive point is bounded below, uniformly over grids. Hence the best
starting points for nearly balanced groups are close to the origin. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal Topology

noncomputable section

namespace GaussianRounds

variable {l : ℕ → ℝ} {d : ℕ → ℝ≥0} {N : ℕ}

/-- Exponentials of convex functions are log-convex. -/
lemma Fine.convexExp {F s c : ℝ → ℝ} (h : Fine F s c) {m : ℝ} (hm : 0 ≤ m) :
    Semi 0 fun y => Real.exp (m * F y) := fun η hη v w hvw => by
  have mono : Monotone fun x => F (x + η) - F x := by
    have d : ∀ x, HasDerivAt (fun x => F (x + η) - F x) (s (x + η) - s x) x := fun x =>
      ((h.ders (x + η)).comp_add_const x η).sub (h.ders x)
    refine monotone_of_deriv_nonneg (fun x => (d x).differentiableAt) fun x => ?_
    rw [(d x).deriv]
    exact sub_nonneg.2 (h.mono (by linarith))
  have a := mul_le_mul_of_nonneg_left (mono hvw) hm
  simp only at a
  rw [zero_mul, zero_mul, Real.exp_zero, mul_one, ← Real.exp_add, ← Real.exp_add]
  exact Real.exp_le_exp.2 (by linarith)

/-- Slope of the recursion of the absolute value up to the final step `N`. -/
def lead (l : ℕ → ℝ) (d : ℕ → ℝ≥0) (N k : ℕ) : ℝ → ℝ := pull l d (fun y => |y|) sgn k (N - k)

section chain
variable (hl : ∀ k, 0 ≤ l k) (hd : ∀ k, d k ≠ 0)
include hl hd

lemma lead_nice (k : ℕ) : Nice (full l d N k) (lead l d N k) := run_nice hl hd nice_abs (N - k) k

/-- **A shift grows along the motion.** -/
theorem ride {t : ℕ} (ht : t < N) {η : ℝ} (hη : 0 ≤ η) (j : ℕ) : ∀ k, k + j = t → ∀ x,
    pull l d (full l d N t) (fun y => lead l d N t (y + η) - lead l d N t y) k j x ≤
      lead l d N k (x + η) - lead l d N k x := by
  have nn := fun k => lead_nice (N := N) hl hd k
  have sh : ∀ k, Mild fun y => lead l d N k (y + η) := fun k =>
    .bdd ((nn k).mono.measurable.comp (measurable_id.add_const η)) fun y => (nn k).bdd _
  have gd : ∀ k, Grow fun y => lead l d N k (y + η) - lead l d N k y := fun k => by
    refine .bdd (C := 1 + 1) (((nn k).mono.measurable.comp (measurable_id.add_const η)).sub
      (nn k).mono.measurable) fun y => (abs_sub _ _).trans (add_le_add ((nn k).bdd _) ((nn k).bdd _))
  induction j with
  | zero => intro k hk x; rw [add_zero] at hk; rw [hk]; simp [pull]
  | succ j ih =>
    intro k hk x
    have kN : k < N := by omega
    have rr : run l d (full l d N t) (k + 1) j = full l d N (k + 1) := by
      unfold full
      rw [show N - (k + 1) = j + (N - t) by omega, run_add, show k + 1 + j = t by omega]
    have sF := full_short (d := d) (N := N) hl (k + 1)
    have sT := full_short (d := d) (N := N) hl t
    rw [pull_succ, rr]
    refine (tilt_mono (l := l k) (d := d k) sF (pull_Grow hl hd sT (gd t) j (k + 1)).mild
      (gd (k + 1)).mild (ih (k + 1) (by omega)) x).trans ?_
    obtain ⟨n, hn⟩ : ∃ n, N - (k + 1) = n + 1 := ⟨N - (k + 1) - 1, by omega⟩
    have fine := run_fine (c := fun _ => 0) hl hd nice_abs (k + 1) n
    rw [← hn] at fine
    set G : ℝ → ℝ := fun y => Real.exp (l k * full l d N (k + 1) y) with hG
    have mG : Mild G := sF.exp _
    have Z := fun x => heat_exp_pos sF (l k) (d k) x
    have b := semi_ahead (hd k) mG (nn (k + 1)).mild (nn (k + 1)).mono (fine.convexExp (hl k)) le_rfl hη x
    rw [zero_mul, add_zero, div_one] at b
    have st : ∀ x, lead l d N k x = heat (d k) (fun y => lead l d N (k + 1) y * G y) x /
        heat (d k) G x := fun x => by
      unfold lead full at *
      rw [show N - k = (N - (k + 1)) + 1 by omega, pull_succ]; rfl
    have e3 : tilt (l k) (d k) (full l d N (k + 1))
        (fun y => lead l d N (k + 1) (y + η) - lead l d N (k + 1) y) x =
          heat (d k) (fun y => lead l d N (k + 1) (y + η) * G y) x / heat (d k) G x -
            heat (d k) (fun y => lead l d N (k + 1) y * G y) x / heat (d k) G x := by
      rw [← sub_div, tilt, ← heat_sub ((sh (k + 1)).mul mG) ((nn (k + 1)).mild.mul mG)]
      congr 2; ext y; simp only [hG]; ring
    rw [e3, st, st]
    refine sub_le_sub_right ?_ _
    rw [div_le_div_iff₀ (Z x) (Z (x + η))]
    exact b

end chain

/-- **The slope at a positive point is bounded below.** -/
theorem rise {L B z : ℝ} (hB : 0 ≤ B) (hz : 0 < z) : ∃ c > 0, ∀ r > 0, ∀ l, Slow r l L B →
    c ≤ hit l (mesh (8 * r)) 0 (8 * r) z - hit l (mesh (8 * r)) 0 (8 * r) (-z) := by
  set b := 2 * (1 + B) with hb
  have b0 : 0 < b := by positivity
  set P := ⌈b / z⌉₊ with hP
  have P1 : b / z ≤ P := Nat.le_ceil _
  have P0' : (0 : ℝ) < P := lt_of_lt_of_le (by positivity) P1
  have P0 : 0 < P := by exact_mod_cast P0'
  have P2 : b ≤ P * z := by rwa [div_le_iff₀ hz] at P1
  set K := P * z + z with hK
  have τ0 : (7 / 8 : ℝ≥0) ≠ 0 := by norm_num
  set g := gaussianPDFReal 0 (7 / 8 : ℝ≥0) K
  have g0 : 0 < g := gaussianPDFReal_pos _ _ _ τ0
  refine ⟨1 / (2 * P) * (Real.exp (-(L ^ 2 * (7 / 8))) * (z * g) ^ 2) / 2, by positivity,
    fun r hr l h => ?_⟩
  have hl := h.nonneg
  have hd := mesh_ne (N := 8 * r) (by omega)
  have r0 : (0 : ℝ) < r := by exact_mod_cast hr
  set d := mesh (8 * r)
  obtain ⟨n, hn⟩ : ∃ n, 8 * r - 7 * r = n + 1 := ⟨r - 1, by omega⟩
  obtain ⟨N, hN⟩ : ∃ N, 8 * r = N + 1 := ⟨8 * r - 1, by omega⟩
  have s1 : ∑ i ∈ Finset.Ico (7 * r) (7 * r + (n + 1)), d i ≤ 1 := by
    rw [← NNReal.coe_le_coe]; push_cast
    rw [show 7 * r + (n + 1) = 8 * r by omega, mesh_sum (by omega), div_le_one (by push_cast; positivity)]
    push_cast; linarith
  have s2 : ∑ i ∈ Finset.Ico (7 * r) (7 * r + (n + 1)), l i * d i ≤ B := by
    refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg (fun i hi => ?_) fun i _ _ =>
      mul_nonneg (hl i) (d i).2) h.sum
    have := Finset.mem_Ico.1 hi
    exact Finset.mem_range.2 (by omega)
  set F := full l d (8 * r) (7 * r) with hF
  set s := lead l d (8 * r) (7 * r) with hs
  have nice : Nice F s := lead_nice hl hd _
  have fine := run_fine (c := fun _ => 0) hl hd nice_abs (7 * r) n
  have e1 : F = run l d (fun y => |y|) (7 * r) (n + 1) := by rw [hF, full, hn]
  have e2 : s = pull l d (fun y => |y|) sgn (7 * r) (n + 1) := by rw [hs, lead, hn]
  rw [← e1, ← e2] at fine
  have sz : s 0 = 0 := by rw [e2, hit_sign hl hd, neg_zero, sub_self]
  have far : 1 / 2 ≤ s (P * z) := by
    have w0 : 0 < P * z := by positivity
    obtain ⟨c, hc, e⟩ := exists_hasDerivAt_eq_slope F s w0
      (fun y _ => (fine.ders y).continuousAt.continuousWithinAt) fun y _ => fine.ders y
    refine le_trans ?_ (nice.mono hc.2.le)
    have a1 := skew_le_run (d := d) hl 0 (n + 1) (7 * r) (P * z)
    rw [skew_zero, ← e1] at a1
    simp only [abs_of_pos w0] at a1
    have a2 := run_abs_le hl hd s1 s2 0
    rw [← e1, abs_zero] at a2
    rw [e, sub_zero, le_div_iff₀ w0]
    linarith
  obtain ⟨i, hi, gap⟩ := one_gap (q := fun y => 2 * s (y - 1)) (e := 2 * z) P0 (by
    have : 1 + (P : ℝ) * (2 * z / 2) - 1 = P * z := by ring
    simp only [this, sub_self, sz]; linarith)
  set w := i * z with hw
  have w0 : 0 ≤ w := by positivity
  have w1 : w ≤ P * z := by
    have : (i : ℝ) ≤ P := by exact_mod_cast hi.le
    simp only [hw]; gcongr
  have q1 : 1 + ((i + 1 : ℕ) : ℝ) * (2 * z / 2) - 1 = w + z := by rw [hw]; push_cast; ring
  have q2 : 1 + (i : ℝ) * (2 * z / 2) - 1 = w := by rw [hw]; ring
  simp only [q1, q2] at gap
  set J := Icc (w - z) w
  set ind : ℝ → ℝ := J.indicator fun _ => 1 with hind
  have im : Measurable ind := measurable_const.indicator measurableSet_Icc
  have i0 : ∀ x, 0 ≤ ind x := fun x => indicator_nonneg (fun _ _ => zero_le_one) x
  have i1 : ∀ x, ind x ≤ 1 := fun x => indicator_le_self' (fun _ _ => zero_le_one) x
  have ig : Grow ind := .bdd im (C := 1) fun x => by rw [abs_of_nonneg (i0 x)]; exact i1 x
  have root : ∀ x, √(ind x) = ind x := fun x => by
    by_cases hx : x ∈ J
    · simp only [ind]; rw [indicator_of_mem hx]; simp
    · simp only [ind]; rw [indicator_of_notMem hx]; simp
  have lipF : Lip 1 F := run_lip hl d lip_abs _ _
  have low := pull_root hl hd lipF im i0 i1 (7 * r) 0 (-z)
  simp only [root] at low
  have t1 : ∑ i ∈ Finset.Ico 0 (0 + 7 * r), d i = 7 / 8 := by
    rw [← NNReal.coe_inj]; push_cast
    rw [mesh_sum (by omega)]; push_cast; field_simp; ring
  have t2 : ∑ i ∈ Finset.Ico 0 (0 + 7 * r), l i ^ 2 * (d i : ℝ) ≤ L ^ 2 * (7 / 8) := by
    have a : ∀ i ∈ Finset.Ico 0 (0 + 7 * r), l i ^ 2 * (d i : ℝ) ≤ L ^ 2 * d i := fun i hi => by
      have := Finset.mem_Ico.1 hi
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (hl i) (h.le i (by omega)) 2) (d i).2
    refine (Finset.sum_le_sum a).trans (le_of_eq ?_)
    rw [← Finset.mul_sum, mesh_sum (by omega)]; push_cast; field_simp; ring
  rw [t1] at low
  have mass := heat_low τ0 im i0 i1 (a := w - z) (b := w) (K := K) (x := -z) (by linarith)
    (by linarith) (by linarith) fun x hx => by simp only [ind]; exact indicator_of_mem hx _
  have e4 : w - (w - z) = z := by ring
  rw [e4] at mass
  have pl : Real.exp (-(L ^ 2 * (7 / 8))) * (z * g) ^ 2 ≤ pull l d F ind 0 (7 * r) (-z) := by
    have a := (pow_le_pow_left₀ (by positivity) mass 2).trans low
    have b := pow_pos (mul_pos hz g0) 2
    have p0 : 0 ≤ pull l d F ind 0 (7 * r) (-z) :=
      (pos_of_mul_pos_right (b.trans_le a) (Real.exp_pos _).le).le
    have c := a.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 t2) p0)
    have k := mul_le_mul_of_nonneg_left c (Real.exp_pos (-(L ^ 2 * (7 / 8)))).le
    rwa [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul] at k
  have car := ride hl hd (N := 8 * r) (t := 7 * r) (by omega) (by positivity : 0 ≤ 2 * z) (7 * r) 0
    (by omega) (-z)
  have ge : Grow fun y => s (y + 2 * z) - s y := by
    refine .bdd (C := 1 + 1) ((nice.mono.measurable.comp (measurable_id.add_const _)).sub
      nice.mono.measurable) fun y => (abs_sub _ _).trans (add_le_add (nice.bdd _) (nice.bdd _))
  have cmp := pull_mono' hl hd lipF.short (φ := fun x => 1 / (2 * P) * ind x + 0 * ind x)
    (by
      have e5 : (fun x => 1 / (2 * (P : ℝ)) * ind x + 0 * ind x) = fun x => 1 / (2 * P) * ind x := by
        ext x; ring
      rw [e5]
      exact .bdd (im.const_mul _) (C := 1 / (2 * P)) fun x => by
        rw [abs_mul, abs_of_nonneg (i0 x), abs_of_pos (by positivity)]
        exact mul_le_of_le_one_right (by positivity) (i1 x)) ge (fun x => by
      by_cases hx : x ∈ J
      · simp only [ind]; rw [indicator_of_mem hx]
        have c1 := nice.mono (by linarith [hx.1] : w + z ≤ x + 2 * z)
        have c2 := nice.mono hx.2
        have c3 : 1 / (2 * (P : ℝ)) = 1 / P / 2 := by field_simp
        rw [c3]; linarith
      · simp only [ind]; rw [indicator_of_notMem hx]
        have c1 := nice.mono (by linarith : x ≤ x + 2 * z)
        linarith) (7 * r) 0 (-z)
  rw [pull_comb hl hd lipF.short ig ig] at cmp
  have tot := cmp.trans car
  have e6 : -z + 2 * z = z := by ring
  rw [e6, lead, Nat.sub_zero, hN, hit_sign hl hd, hit_sign hl hd, neg_neg, ← hN] at tot
  have f5 := mul_le_mul_of_nonneg_left pl (by positivity : (0 : ℝ) ≤ 1 / (2 * P))
  linarith

end GaussianRounds
