import Mathlib.Analysis.Calculus.DerivativeTest
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! A maximum principle for functions of a time and a position. -/

open Set Filter
open scoped Topology

noncomputable section

namespace GaussianRounds

/-- First and second derivative at a local maximum. -/
lemma second_max {g g1 : ℝ → ℝ} {g2 x : ℝ} (hm : IsLocalMax g x)
    (h1 : ∀ y, HasDerivAt g (g1 y) y) (h2 : HasDerivAt g1 g2 x) : g1 x = 0 ∧ g2 ≤ 0 := by
  have z := hm.hasDerivAt_eq_zero (h1 x)
  refine ⟨z, ?_⟩
  by_contra hc
  rw [not_le] at hc
  have e : deriv g = g1 := funext fun y => (h1 y).deriv
  have hn : IsLocalMin g x := isLocalMin_of_deriv_deriv_pos (by rw [e, h2.deriv]; exact hc)
    (by rw [e, z]) (h1 x).continuousAt
  have hq : g =ᶠ[𝓝 x] fun _ => g x := by
    filter_upwards [hm, hn] with y a b using le_antisymm a b
  have hd : g1 =ᶠ[𝓝 x] fun _ => 0 := by
    filter_upwards [hq.eventuallyEq_nhds] with y hy
    exact (h1 y).unique ((hasDerivAt_const y (g x)).congr_of_eventuallyEq hy)
  exact hc.ne' (h2.unique ((hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq hd))

/-- Derivative at a maximum over earlier times. -/
lemma left_max {g : ℝ → ℝ} {g' t : ℝ} (h : HasDerivAt g g' t) (hm : ∀ᶠ s in 𝓝[<] t, g s ≤ g t) :
    0 ≤ g' := by
  have h1 : Tendsto (slope g t) (𝓝[<] t) (𝓝 g') := (hasDerivAt_iff_tendsto_slope.1 h).mono_left
    (nhdsWithin_mono t fun s (hs : s < t) => hs.ne)
  refine ge_of_tendsto h1 ?_
  filter_upwards [hm, self_mem_nhdsWithin] with s a b
  have b' : s < t := b
  rw [slope_def_field]
  exact div_nonneg_of_nonpos (by linarith) (by linarith)

/-- **Maximum principle.** A bounded function on `[0, T] × S` that starts nonpositive, and that
satisfies a parabolic inequality wherever it is positive, stays nonpositive. -/
theorem top_principle {T B K A : ℝ} {S : Set ℝ} (hS : IsClosed S) {f ft fx fxx b : ℝ → ℝ → ℝ}
    (hB : 0 ≤ B) (hK : 0 ≤ K) (cont : ContinuousOn (fun p : ℝ × ℝ => f p.1 p.2) (Icc 0 T ×ˢ S))
    (init : ∀ x ∈ S, f 0 x ≤ 0) (bound : ∀ t ∈ Icc 0 T, ∀ x ∈ S, f t x ≤ A)
    (h : ∀ t ∈ Ioc 0 T, ∀ x ∈ S, 0 < f t x → S ∈ 𝓝 x ∧ HasDerivAt (fun r => f r x) (ft t x) t ∧
      (∀ y, HasDerivAt (f t) (fx t y) y) ∧ HasDerivAt (fx t) (fxx t x) x ∧ |b t x| ≤ B ∧
      ft t x ≤ 1 / 2 * fxx t x + b t x * fx t x + K * f t x) :
    ∀ t ∈ Icc 0 T, ∀ x ∈ S, f t x ≤ 0 := by
  intro t0 ht0 x0 hx0
  by_contra hc
  rw [not_le] at hc
  set L := K + B + 1 with hL
  have L0 : 0 ≤ L := by positivity
  set v := f t0 x0 * Real.exp (-(L * t0)) with hv
  have v0 : 0 < v := by positivity
  set ε := v / (2 * (1 + x0 ^ 2)) with hε
  have ε0 : 0 < ε := by positivity
  set A' := max A 0
  set r := |x0| + (A' + 1) / ε + 1 with hr
  have A0 : 0 ≤ A' := le_max_right _ _
  have r1 : 1 ≤ r := by rw [hr]; have : 0 ≤ (A' + 1) / ε := by positivity
                        linarith [abs_nonneg x0]
  set H : ℝ × ℝ → ℝ := fun p => f p.1 p.2 * Real.exp (-(L * p.1)) - ε * (1 + p.2 ^ 2) with hH
  have cH : ContinuousOn H (Icc 0 T ×ˢ S) := by
    refine (cont.mul ?_).sub ?_
    · exact (by fun_prop : Continuous fun p : ℝ × ℝ => Real.exp (-(L * p.1))).continuousOn
    · exact (by fun_prop : Continuous fun p : ℝ × ℝ => ε * (1 + p.2 ^ 2)).continuousOn
  have cK : IsCompact (Icc (0 : ℝ) T ×ˢ (S ∩ Icc (-r) r)) :=
    isCompact_Icc.prod (isCompact_Icc.inter_left hS)
  have x0r : x0 ∈ Icc (-r) r := by
    have : 0 ≤ (A' + 1) / ε := by positivity
    rw [mem_Icc, ← abs_le, hr]; linarith
  obtain ⟨⟨t, x⟩, ⟨ht, hxS, hxr⟩, hmax⟩ := cK.exists_isMaxOn ⟨(t0, x0), ht0, hx0, x0r⟩
    (cH.mono (prod_mono le_rfl inter_subset_left))
  have h0 : v / 2 ≤ H (t, x) := by
    refine le_trans (le_of_eq ?_) (hmax (⟨ht0, hx0, x0r⟩ : (t0, x0) ∈ Icc (0 : ℝ) T ×ˢ (S ∩ Icc (-r) r)))
    simp only [hH]
    rw [← hv, hε]; field_simp; ring
  have e1 : ∀ s, 0 ≤ s → Real.exp (-(L * s)) ≤ 1 := fun s hs =>
    Real.exp_le_one_iff.2 (by have := mul_nonneg L0 hs; linarith)
  -- the maximum is global
  have glob : ∀ s ∈ Icc 0 T, ∀ y ∈ S, H (s, y) ≤ H (t, x) := fun s hs y hy => by
    by_cases hyr : y ∈ Icc (-r) r
    · exact hmax (⟨hs, hy, hyr⟩ : (s, y) ∈ Icc (0 : ℝ) T ×ˢ (S ∩ Icc (-r) r))
    · rw [mem_Icc, ← abs_le, not_le] at hyr
      have a1 : f s y * Real.exp (-(L * s)) ≤ A' := by
        rcases le_or_gt (f s y) 0 with h1 | h1
        · exact (mul_nonpos_of_nonpos_of_nonneg h1 (Real.exp_pos _).le).trans A0
        · exact (mul_le_of_le_one_right h1.le (e1 s hs.1)).trans
            ((bound s hs y hy).trans (le_max_left _ _))
      have a2 : (A' + 1) / ε ≤ y ^ 2 := by
        have : (A' + 1) / ε ≤ |y| := by linarith [abs_nonneg x0]
        have h3 : |y| ≤ |y| ^ 2 := by nlinarith
        rw [sq_abs] at h3; linarith
      rw [div_le_iff₀ ε0] at a2
      have : H (s, y) ≤ 0 := by simp only [hH]; nlinarith
      linarith
  have fp : ε * (1 + x ^ 2) < f t x * Real.exp (-(L * t)) := by
    simp only [hH] at h0; linarith
  have Ep := Real.exp_pos (-(L * t))
  have fpos : 0 < f t x := by
    by_contra hn
    have := mul_nonpos_of_nonpos_of_nonneg (not_lt.1 hn) Ep.le
    have : 0 < ε * (1 + x ^ 2) := by positivity
    linarith
  have tpos : 0 < t := by
    rcases ht.1.eq_or_lt with h1 | h1
    · have := init x hxS
      rw [h1] at this; linarith
    · exact h1
  obtain ⟨nS, dt, dx, dxx, hb, ineq⟩ := h t ⟨tpos, ht.2⟩ x hxS fpos
  set E := Real.exp (-(L * t)) with hE
  have s1 := second_max (g := fun y => H (t, y)) (g1 := fun y => fx t y * E - 2 * ε * y)
    (g2 := fxx t x * E - 2 * ε) (x := x) (by
      filter_upwards [nS] with y hy using glob t ht y hy)
    (fun y => by
      have h1 := ((dx y).mul_const E).sub
        (((hasDerivAt_pow 2 y).const_add 1).const_mul ε)
      refine h1.congr_deriv ?_
      simp; ring)
    (by
      have h1 := (dxx.mul_const E).sub ((hasDerivAt_id x).const_mul (2 * ε))
      refine h1.congr_deriv ?_
      simp)
  have s2 := left_max (g := fun s => H (s, x)) (g' := ft t x * E + f t x * (E * -L)) (t := t) (by
      have h1 : HasDerivAt (fun s : ℝ => -(L * s)) (-L) t := by
        have := ((hasDerivAt_id t).const_mul L).neg
        rwa [mul_one] at this
      exact (dt.mul h1.exp).sub_const (ε * (1 + x ^ 2)))
    (by
      have : Ioo 0 t ∈ 𝓝[<] t := Ioo_mem_nhdsLT tpos
      filter_upwards [this] with s hs
      exact glob s ⟨hs.1.le, hs.2.le.trans ht.2⟩ x hxS)
  obtain ⟨g1, g2⟩ := s1
  have m1 := mul_le_mul_of_nonneg_right ineq Ep.le
  have m2 : b t x * (2 * ε * x) ≤ B * ε * (1 + x ^ 2) := by
    have h1 : b t x * (2 * ε * x) ≤ |b t x| * (2 * ε * |x|) := by
      refine (le_abs_self _).trans (le_of_eq ?_)
      rw [abs_mul, abs_mul, abs_of_pos (by positivity : 0 < 2 * ε)]
    have h2 : |b t x| * (2 * ε * |x|) ≤ B * (2 * ε * |x|) :=
      mul_le_mul_of_nonneg_right hb (by positivity)
    have h3 : 2 * |x| ≤ 1 + x ^ 2 := by rw [← sq_abs x]; nlinarith [sq_nonneg (|x| - 1)]
    have h4 := mul_le_mul_of_nonneg_left h3 (mul_nonneg hB ε0.le)
    nlinarith
  have m3 : fx t x * E = 2 * ε * x := by linarith
  have m4 : (1 / 2 * fxx t x + b t x * fx t x + K * f t x) * E =
      1 / 2 * (fxx t x * E) + b t x * (fx t x * E) + K * (f t x * E) := by ring
  rw [m4, m3] at m1
  have m5 : (B + 1) * (ε * (1 + x ^ 2)) < (B + 1) * (f t x * E) :=
    mul_lt_mul_of_pos_left fp (by positivity)
  have m6 : 0 ≤ ε * x ^ 2 := by positivity
  rw [hL] at s2
  nlinarith

end GaussianRounds

#print axioms GaussianRounds.top_principle
