import RoundAttain
import RoundMoving

/-! **Theorem 3 for the absolute score.** The best absolute score of `m` rounds is below its limit by the
leading constant over `m`. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal Topology ENNReal

noncomputable section

namespace GaussianRounds

variable {R γ : ℝ → ℝ} {u : ℝ} {m : ℕ}

/-- The best absolute score of `m` rounds. -/
def roundBest (u : ℝ) (m : ℕ) : ℝ := sSup {v | ∃ ν ∈ Access.roundRegion 1 m u, v = ∫ x, |x 0| ∂ν}

/-- Bounds for the absolute score pass to the closed region. -/
lemma region_le {B : ℝ} (h : ∀ ν ∈ Access.roundOutputs 1 m u, ∫ x, |x 0| ∂ν ≤ B)
    {ν : Measure (Fin 1 → ℝ)} (hν : ν ∈ Access.roundRegion 1 m u) : ∫ x, |x 0| ∂ν ≤ B := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨-, hν⟩ := hν
  obtain ⟨κ, hκ, near⟩ := hν (ENNReal.ofReal ε) (ENNReal.ofReal_pos.2 hε)
  obtain ⟨l, p⟩ := output_memLp hκ
  have lp : Lip 1 fun x : ℝ => -|x| := fun x y => by
    rw [show -|x| - -|y| = -(|x| - |y|) by ring, abs_neg]; exact lip_abs x y
  have a := lip_near lp l hε near
  simp only [integral_neg] at a
  linarith [h κ hκ]

/-- **Theorem 3 for the absolute score**, along an optimal price that satisfies the contact identity. -/
theorem cost_limit (h : Best u R) (hu : 0 < u)
    (hc : ∀ t, 0 ≤ t → t < 1 → Gamma R t = pay u R t) :
    0 < leading u R ∧
      Tendsto (fun m : ℕ => (m : ℝ) * (total u R - roundBest u m)) atTop (𝓝 (leading u R)) := by
  have h1 := final_pos h hu hc
  obtain ⟨γ, hγ, e⟩ := cone_tail h.1.toCone
  have I0 := lead_pos h hu h1 hγ e
  rw [lead_eq hγ e]
  set I := ∫ t in (0 : ℝ)..1, 1 / R t * √(γ t)
  have L0 : 0 < u ^ 2 / 2 * I ^ 2 := by positivity
  refine ⟨L0, tendsto_order.2 ⟨fun X hX => ?_, fun X hX => ?_⟩⟩
  · obtain ⟨Y, y1, y2⟩ := exists_between hX
    obtain ⟨m₀, m0, key⟩ := schedule_loss h h1 hγ e hc y2
    obtain ⟨m₁, m1, low⟩ := schedule_gain h hu h1 hγ e hc (lt_add_one (u ^ 2 / 2 * I ^ 2))
    filter_upwards [eventually_ge_atTop (max m₀ m₁)] with m hm
    have mp : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
    have up : roundBest u m ≤ total u R - Y / m := by
      obtain ⟨ν, hν, -, -⟩ := low m ((le_max_right _ _).trans hm)
      refine csSup_le ⟨_, ν, Access.subset_closureW2 Access.roundOutputs_prob hν, rfl⟩ ?_
      rintro v ⟨κ, hκ, rfl⟩
      exact region_le (key m ((le_max_left _ _).trans hm)) hκ
    refine y1.trans_le ?_
    have := mul_le_mul_of_nonneg_left (by linarith : Y / m ≤ total u R - roundBest u m) mp.le
    rwa [mul_div_cancel₀ _ mp.ne'] at this
  · obtain ⟨Y, y1, y2⟩ := exists_between hX
    obtain ⟨m₀, m0, key⟩ := schedule_loss h h1 hγ e hc (half_lt_self L0)
    obtain ⟨m₁, m1, low⟩ := schedule_gain h hu h1 hγ e hc y1
    filter_upwards [eventually_ge_atTop (max m₀ m₁)] with m hm
    have mp : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
    have ge : total u R - Y / m ≤ roundBest u m := by
      obtain ⟨ν, hν, val, -⟩ := low m ((le_max_right _ _).trans hm)
      refine val.trans (le_csSup ⟨total u R - (u ^ 2 / 2 * I ^ 2 / 2) / m, ?_⟩
        ⟨ν, Access.subset_closureW2 Access.roundOutputs_prob hν, rfl⟩)
      rintro v ⟨κ, hκ, rfl⟩
      exact region_le (key m ((le_max_left _ _).trans hm)) hκ
    refine lt_of_le_of_lt ?_ y2
    have := mul_le_mul_of_nonneg_left (by linarith : total u R - roundBest u m ≤ Y / m) mp.le
    rwa [mul_div_cancel₀ _ mp.ne'] at this

end GaussianRounds
