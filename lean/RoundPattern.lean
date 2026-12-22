import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! Shape of the difference of two increasing functions from the curvature inequality. -/

open Set Filter
open scoped Topology

noncomputable section

namespace GaussianRounds

/-- A continuous function that never decreases while positive stays above a positive level. -/
lemma stay {w w' : ℝ → ℝ} {D κ : ℝ} (hκ : 0 < κ) (hw : ∀ s ∈ Ioo 0 D, HasDerivAt w (w' s) s)
    (h : ∀ s ∈ Ioo 0 D, 0 ≤ w s → 0 ≤ w' s) {s t : ℝ} (hs : s ∈ Ioo 0 D) (ht : t ∈ Ioo 0 D)
    (hst : s ≤ t) (hκs : κ ≤ w s) : κ ≤ w t := by
  by_contra hc
  rw [not_le] at hc
  have sub : Icc s t ⊆ Ioo 0 D := fun x hx => ⟨hs.1.trans_le hx.1, hx.2.trans_lt ht.2⟩
  have cont : ContinuousOn w (Icc s t) := fun x hx => (hw x (sub hx)).continuousAt.continuousWithinAt
  set E := Icc s t ∩ {x | κ ≤ w x}
  have cE : IsCompact E := by
    have : IsClosed E := cont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
    exact isCompact_Icc.of_isClosed_subset this inter_subset_left
  obtain ⟨p, hp, hm⟩ := cE.exists_isGreatest ⟨s, ⟨le_rfl, hst⟩, hκs⟩
  have pt : p < t := hp.1.2.lt_of_ne fun e => by
    have := hp.2; rw [e] at this; exact absurd this (not_le.2 hc)
  have pD := sub hp.1
  have near : ∀ᶠ x in 𝓝 p, 0 < w x := (hw p pD).continuousAt.eventually
    (lt_mem_nhds (hκ.trans_le hp.2))
  obtain ⟨r, hr, hb⟩ := Metric.eventually_nhds_iff.1 near
  set q := min (p + r / 2) t
  have pq : p < q := lt_min (by linarith) pt
  have qt : q ≤ t := min_le_right _ _
  have sub2 : Icc p q ⊆ Ioo 0 D := fun x hx => ⟨pD.1.trans_le hx.1, (hx.2.trans qt).trans_lt ht.2⟩
  have mono : MonotoneOn w (Icc p q) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc p q)
      (fun x hx => (hw x (sub2 hx)).continuousAt.continuousWithinAt)
      (fun x hx => (hw x (sub2 (interior_subset hx))).differentiableAt.differentiableWithinAt)
      fun x hx => ?_
    have hx' := interior_subset hx
    rw [(hw x (sub2 hx')).deriv]
    refine h x (sub2 hx') (hb ?_).le
    rw [Real.dist_eq, abs_of_nonneg (by linarith [hx'.1])]
    linarith [hx'.2, min_le_left (p + r / 2) t]
  have : κ ≤ w q := hp.2.trans (mono ⟨le_rfl, pq.le⟩ ⟨pq.le, le_rfl⟩ pq.le)
  exact absurd (hm ⟨⟨hp.1.1.trans pq.le, qt⟩, this⟩) (not_le.2 pq)

/-- The region where a function that first decreases and then increases is negative. -/
lemma valley {g : ℝ → ℝ} {D σ : ℝ} (hD : 0 < D) (h0 : 0 ≤ σ) (h1 : σ ≤ D)
    (ha : AntitoneOn g (Ioo 0 D ∩ Iic σ)) (hm : MonotoneOn g (Ioo 0 D ∩ Ici σ)) :
    ∃ s1 s2, 0 ≤ s1 ∧ s1 ≤ s2 ∧ s2 ≤ D ∧ (∀ s ∈ Ioo 0 s1, 0 ≤ g s) ∧ (∀ s ∈ Ioo s1 s2, g s ≤ 0) ∧
      ∀ s ∈ Ioo s2 D, 0 ≤ g s := by
  have hD0 := hD
  set A := insert 0 {s | s ∈ Ioo 0 D ∩ Iic σ ∧ 0 ≤ g s}
  set B := insert D {s | s ∈ Ioo 0 D ∩ Ici σ ∧ 0 ≤ g s}
  have Au : ∀ s ∈ A, s ≤ σ := by
    rintro s (rfl | hs)
    · exact h0
    · exact hs.1.2
  have Bl : ∀ s ∈ B, σ ≤ s := by
    rintro s (rfl | hs)
    · exact h1
    · exact hs.1.2
  have Ab : BddAbove A := ⟨σ, Au⟩
  have Bb : BddBelow B := ⟨σ, Bl⟩
  have An : A.Nonempty := ⟨0, mem_insert _ _⟩
  have Bn : B.Nonempty := ⟨D, mem_insert _ _⟩
  have s1σ : sSup A ≤ σ := csSup_le An Au
  have σs2 : σ ≤ sInf B := le_csInf Bn Bl
  refine ⟨sSup A, sInf B, le_csSup Ab (mem_insert _ _), s1σ.trans σs2, csInf_le Bb (mem_insert _ _),
    fun s hs => ?_, fun s hs => ?_, fun s hs => ?_⟩
  · obtain ⟨x, hx, hxs⟩ := exists_lt_of_lt_csSup An hs.2
    rcases hx with rfl | hx
    · linarith [hs.1]
    · exact hx.2.trans (ha ⟨⟨hs.1, hxs.trans hx.1.1.2⟩, hxs.le.trans hx.1.2⟩ hx.1 hxs.le)
  · by_contra hc
    rw [not_le] at hc
    have s0 : 0 < s := (le_csSup Ab (mem_insert _ _)).trans_lt hs.1
    have sD : s < D := hs.2.trans_le (csInf_le Bb (mem_insert _ _))
    rcases le_total s σ with h | h
    · exact absurd (le_csSup Ab (mem_insert_of_mem _ ⟨⟨⟨s0, sD⟩, h⟩, hc.le⟩)) (not_le.2 hs.1)
    · exact absurd (csInf_le Bb (mem_insert_of_mem _ ⟨⟨⟨s0, sD⟩, h⟩, hc.le⟩)) (not_le.2 hs.2)
  · obtain ⟨x, hx, hxs⟩ := exists_lt_of_csInf_lt Bn hs.1
    rcases hx with rfl | hx
    · linarith [hs.2]
    · exact hx.2.trans (hm hx.1 ⟨⟨hx.1.1.1.trans hxs, hs.2⟩, hx.1.2.trans hxs.le⟩ hxs.le)

/-- **Shape from curvature.** If `M` satisfies the curvature inequality, then the integral of `M`
minus the integral of `u ^ 2 / R ^ 2` with `R` linear and decreasing increases, then decreases,
then increases. -/
theorem pattern {G q M M1 M2 ρ : ℝ → ℝ} {D m u : ℝ} (hD : 0 < D) (hm : 0 < m) (hu : 0 < u)
    (hG : ∀ s ∈ Ioo 0 D, HasDerivAt G (M s) s) (hM : ∀ s ∈ Ioo 0 D, HasDerivAt M (M1 s) s)
    (hM1 : ∀ s ∈ Ioo 0 D, HasDerivAt M1 (M2 s) s) (pos : ∀ s ∈ Ioo 0 D, 0 < M s)
    (curv : ∀ s ∈ Ioo 0 D, 0 ≤ M1 s → 3 / 2 * M1 s ^ 2 ≤ M s * M2 s)
    (hρ : ∀ s ∈ Ioo 0 D, HasDerivAt ρ (-m) s) (ρ0 : ∀ s ∈ Ioo 0 D, 0 < ρ s)
    (hq : ∀ s ∈ Ioo 0 D, HasDerivAt q (u ^ 2 / ρ s ^ 2) s) : ∃ s1 s2, 0 ≤ s1 ∧ s1 ≤ s2 ∧ s2 ≤ D ∧
      MonotoneOn (fun s => G s - q s) (Ioo 0 s1) ∧ AntitoneOn (fun s => G s - q s) (Ioo s1 s2) ∧
        MonotoneOn (fun s => G s - q s) (Ioo s2 D) := by
  set N := fun s => (√(M s))⁻¹
  set w := fun s => M1 s * N s ^ 3
  set g := fun s => ρ s / u - N s
  have Np : ∀ s ∈ Ioo 0 D, 0 < N s := fun s hs => inv_pos.2 (Real.sqrt_pos.2 (pos s hs))
  have N2 : ∀ s ∈ Ioo 0 D, M s * N s ^ 2 = 1 := fun s hs => by
    simp only [N]
    rw [inv_pow, Real.sq_sqrt (pos s hs).le, mul_inv_cancel₀ (pos s hs).ne']
  have dN : ∀ s ∈ Ioo 0 D, HasDerivAt N (-(1 / 2) * w s) s := fun s hs => by
    have h1 := ((hM s hs).sqrt (pos s hs).ne').inv (Real.sqrt_pos.2 (pos s hs)).ne'
    refine h1.congr_deriv ?_
    have p := Real.sqrt_pos.2 (pos s hs)
    simp only [w, N]
    field_simp
  have dw : ∀ s ∈ Ioo 0 D, HasDerivAt w (N s ^ 5 * (M s * M2 s - 3 / 2 * M1 s ^ 2)) s := fun s hs => by
    have h1 := (hM1 s hs).mul ((dN s hs).pow 3)
    refine h1.congr_deriv ?_
    have e := N2 s hs
    have e3 : N s ^ 3 = M s * N s ^ 5 := by
      calc N s ^ 3 = (M s * N s ^ 2) * N s ^ 3 := by rw [e, one_mul]
        _ = _ := by ring
    simp only [w, Pi.pow_apply]
    norm_num
    linear_combination M2 s * e3
  have dg : ∀ s ∈ Ioo 0 D, HasDerivAt g (1 / 2 * w s - m / u) s := fun s hs => by
    refine (((hρ s hs).div_const u).sub (dN s hs)).congr_deriv ?_
    ring
  set κ := 2 * m / u
  have hκ : 0 < κ := by positivity
  have wn : ∀ s ∈ Ioo 0 D, 0 ≤ w s → 0 ≤ N s ^ 5 * (M s * M2 s - 3 / 2 * M1 s ^ 2) := fun s hs h => by
    have p := Np s hs
    have : 0 ≤ M1 s := nonneg_of_mul_nonneg_left h (by positivity)
    exact mul_nonneg (by positivity) (sub_nonneg.2 (curv s hs this))
  set σ := sInf (insert D {s | s ∈ Ioo 0 D ∧ κ ≤ w s})
  have bb : BddBelow (insert D {s | s ∈ Ioo 0 D ∧ κ ≤ w s}) := ⟨0, by
    rintro s (rfl | hs)
    · exact hD.le
    · exact hs.1.1.le⟩
  have ne : (insert D {s | s ∈ Ioo 0 D ∧ κ ≤ w s}).Nonempty := ⟨D, mem_insert _ _⟩
  have σ0 : 0 ≤ σ := le_csInf ne (by
    rintro s (rfl | hs)
    · exact hD.le
    · exact hs.1.1.le)
  have σD : σ ≤ D := csInf_le bb (mem_insert _ _)
  have below : ∀ s ∈ Ioo 0 D, s < σ → w s < κ := fun s hs h => by
    by_contra hc
    exact absurd (csInf_le bb (mem_insert_of_mem _ ⟨hs, not_lt.1 hc⟩)) (not_le.2 h)
  have over : ∀ s ∈ Ioo 0 D, σ < s → κ ≤ w s := fun s hs h => by
    obtain ⟨x, hx, hxs⟩ := exists_lt_of_csInf_lt ne h
    rcases hx with rfl | hx
    · linarith [hs.2]
    · exact stay hκ dw wn hx.1 hs hxs.le hx.2
  have κe : m / u = 1 / 2 * κ := by simp only [κ]; ring
  have cg : ContinuousOn g (Ioo 0 D) := fun s hs => (dg s hs).continuousAt.continuousWithinAt
  have ga : AntitoneOn g (Ioo 0 D ∩ Iic σ) := by
    refine antitoneOn_of_deriv_nonpos ((convex_Ioo 0 D).inter (convex_Iic σ))
      (cg.mono inter_subset_left)
      (fun s hs => (dg s (interior_subset hs).1).differentiableAt.differentiableWithinAt) fun s hs => ?_
    rw [interior_inter, interior_Iic, interior_Ioo] at hs
    rw [(dg s hs.1).deriv, κe]
    linarith [below s hs.1 hs.2]
  have gm : MonotoneOn g (Ioo 0 D ∩ Ici σ) := by
    refine monotoneOn_of_deriv_nonneg ((convex_Ioo 0 D).inter (convex_Ici σ))
      (cg.mono inter_subset_left)
      (fun s hs => (dg s (interior_subset hs).1).differentiableAt.differentiableWithinAt) fun s hs => ?_
    rw [interior_inter, interior_Ici, interior_Ioo] at hs
    rw [(dg s hs.1).deriv, κe]
    linarith [over s hs.1 hs.2]
  obtain ⟨s1, s2, h1, h12, h2, p1, p2, p3⟩ := valley hD σ0 σD ga gm
  have dh : ∀ s ∈ Ioo 0 D, HasDerivAt (fun s => G s - q s) (M s - u ^ 2 / ρ s ^ 2) s :=
    fun s hs => (hG s hs).sub (hq s hs)
  -- the sign of the derivative
  have sg : ∀ s ∈ Ioo 0 D, (0 ≤ g s → 0 ≤ M s - u ^ 2 / ρ s ^ 2) ∧
      (g s ≤ 0 → M s - u ^ 2 / ρ s ^ 2 ≤ 0) := fun s hs => by
    have pr := ρ0 s hs
    have pn := Np s hs
    have e : M s = 1 / N s ^ 2 := by rw [eq_div_iff (by positivity)]; exact N2 s hs
    have e2 : u ^ 2 / ρ s ^ 2 = 1 / (ρ s / u) ^ 2 := by field_simp
    rw [e, e2]
    refine ⟨fun h => sub_nonneg.2 ?_, fun h => sub_nonpos.2 ?_⟩
    · refine one_div_le_one_div_of_le (by positivity) ?_
      have : N s ≤ ρ s / u := sub_nonneg.1 h
      gcongr
    · refine one_div_le_one_div_of_le (by positivity) ?_
      have : ρ s / u ≤ N s := sub_nonpos.1 h
      gcongr
  have ch : ContinuousOn (fun s => G s - q s) (Ioo 0 D) := fun s hs =>
    (dh s hs).continuousAt.continuousWithinAt
  have i1 : Ioo 0 s1 ⊆ Ioo 0 D := Ioo_subset_Ioo_right (h12.trans h2)
  have i2 : Ioo s1 s2 ⊆ Ioo 0 D := Ioo_subset_Ioo h1 h2
  have i3 : Ioo s2 D ⊆ Ioo 0 D := Ioo_subset_Ioo_left (h1.trans h12)
  refine ⟨s1, s2, h1, h12, h2, ?_, ?_, ?_⟩
  · refine monotoneOn_of_deriv_nonneg (convex_Ioo _ _) (ch.mono i1)
      (fun s hs => (dh s (i1 (interior_subset hs))).differentiableAt.differentiableWithinAt)
      fun s hs => ?_
    have hs' := interior_subset hs
    rw [(dh s (i1 hs')).deriv]
    exact (sg s (i1 hs')).1 (p1 s hs')
  · refine antitoneOn_of_deriv_nonpos (convex_Ioo _ _) (ch.mono i2)
      (fun s hs => (dh s (i2 (interior_subset hs))).differentiableAt.differentiableWithinAt)
      fun s hs => ?_
    have hs' := interior_subset hs
    rw [(dh s (i2 hs')).deriv]
    exact (sg s (i2 hs')).2 (p2 s hs')
  · refine monotoneOn_of_deriv_nonneg (convex_Ioo _ _) (ch.mono i3)
      (fun s hs => (dh s (i3 (interior_subset hs))).differentiableAt.differentiableWithinAt)
      fun s hs => ?_
    have hs' := interior_subset hs
    rw [(dh s (i3 hs')).deriv]
    exact (sg s (i3 hs')).1 (p3 s hs')

end GaussianRounds

#print axioms GaussianRounds.pattern
