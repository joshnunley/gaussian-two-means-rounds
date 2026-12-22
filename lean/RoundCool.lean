import RoundUneven
import RoundSystem

/-! At low temperature some step path has nearly the reward of a given schedule. -/

open MeasureTheory ProbabilityTheory Set Filter Matrix WithLp
open Projection.Law
open scoped Topology

noncomputable section

namespace GaussianRounds

variable {r : ℕ} {S : Sched r} {ρ : Measure ℝ} [IsProbabilityMeasure ρ] {Ω : Type*}
  [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- **Cooling.** If a schedule rewards a test by at most `w` in excess of half its budget, then for
small `x` some step path has cost and recursion within `ε` of this bound at temperature `x`. -/
theorem cooled_path (Y : System S ρ μ) {α u L B w : ℝ} {H : Joint ℝ r → ℝ} (hα : 0 < α)
    (hu : u ^ 2 = α⁻¹) (hH : BL L B H)
    (hw : ∀ D : Y.Adm, Y.mean u H D.1 - u ^ 2 / 2 * Y.cost D.1 ≤ w) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ x in 𝓝[>] (0 : ℝ), ∃ p : Path r,
      x * (p.A / α + Projection.Law.value p.steps ρ fun z => x⁻¹ * H z) ≤ u ^ 2 / 2 * S.budget + w + ε := by
  wlog hL : 0 ≤ L generalizing L
  · exact this (hH.mono (le_max_left L 0) le_rfl) (le_max_right _ _)
  have hu0 : u ≠ 0 := by rintro rfl; simp at hu; exact hα.ne hu
  have hp := push_BL S.pos.posSemidef hH
  have hgc := coarse_good S.nonneg S.a S.m
  obtain ⟨D, d1, d2, d3⟩ := Y.reach hu0 hH (half_pos hε)
  have d4 : Projection.Law.value (coarse S.lam S.a S.m) ρ (push S.final H) ≤ w + ε / 2 := by
    have := hw ⟨D, d1, d2⟩
    simp only [System.mean] at this
    linarith
  have h3 := (S.path_cost_tendsto.const_mul (u ^ 2 / 2)).add ((S.errT_tendsto L B).const_add
    (Projection.Law.value (coarse S.lam S.a S.m) ρ (push S.final H)))
  rw [add_zero] at h3
  filter_upwards [S.small_eventually, h3.eventually (ge_mem_nhds (show
    u ^ 2 / 2 * S.budget + Projection.Law.value (coarse S.lam S.a S.m) ρ (push S.final H) <
      u ^ 2 / 2 * S.budget + w + ε by linarith))] with x hx h4
  refine ⟨hx.path, le_trans ?_ h4⟩
  have hxi := _root_.inv_pos.mpr hx.pos
  have a2 : x * Projection.Law.value hx.path.steps ρ (fun z => x⁻¹ * H z) =
      ∫ θ, Projection.Law.chain (hx.path.steps.map fun s => (x⁻¹ * s.1, s.2)) (fun z => H (toLp 2 (θ, z))) 0 ∂ρ := by
    rw [Projection.Law.value, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun θ => ?_)
    have := chain_scale hxi hx.path.steps (fun z => H (toLp 2 (θ, z))) 0
    rw [inv_inv] at this
    exact this.symm
  have a3 : ∫ θ, Projection.Law.chain (hx.path.steps.map fun s => (x⁻¹ * s.1, s.2)) (fun z => H (toLp 2 (θ, z))) 0 ∂ρ ≤
      Projection.Law.value (coarse S.lam S.a S.m) ρ (push S.final H) + S.errT L B x := by
    have g1 : Projection.Law.Good (hx.path.steps.map fun s => (x⁻¹ * s.1, s.2)) := fun s hs => by
      obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hs
      exact ⟨mul_nonneg hxi.le (hx.path.steps_good t ht).1, (hx.path.steps_good t ht).2⟩
    have i1 := (hH.recursion g1).integrable ρ
    have i2 := (hp.recursion hgc).integrable ρ
    calc _ ≤ ∫ θ, (Projection.Law.chain (coarse S.lam S.a S.m) (fun z => push S.final H (toLp 2 (θ, z))) 0 +
            S.errT L B x) ∂ρ :=
          integral_mono i1 (i2.add (integrable_const _)) fun θ => hx.chain_le hL hH θ
      _ = _ := by rw [integral_add i2 (integrable_const _)]; simp [Projection.Law.value]
  have a5 : x * (hx.path.A / α) = u ^ 2 / 2 * (x * (2 * hx.path.A)) := by rw [hu]; field_simp
  rw [mul_add, a2, a5, hx.path_cost]
  linarith

end GaussianRounds

#print axioms GaussianRounds.cooled_path
