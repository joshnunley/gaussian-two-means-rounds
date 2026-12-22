import RoundSite

/-! The curvature inequality along one interval of constant slope, for value functions in the
class `Arch`. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal Topology

noncomputable section

namespace GaussianRounds

variable {p : ℕ → ℝ → ℝ} {q0 q1 q2 : ℝ → ℝ}

/-- The value function in the class satisfies the assumptions of the inequality at one time. -/
theorem Arch.site (h : Arch p) : Site (p 0) (co p 0) (co p 1) (fun x => -co p 2 x / (2 * co p 1 x))
    (fun x => (co p 2 x ^ 2 - co p 1 x * co p 3 x - 2 * co p 1 x ^ 3) / (2 * co p 1 x ^ 2))
    (fun x => (-2 * co p 1 x ^ 2 * co p 4 x + 6 * co p 1 x * co p 2 x * co p 3 x -
      4 * co p 2 x ^ 3 - 4 * co p 1 x ^ 3 * co p 2 x) / (4 * co p 1 x ^ 3)) := by
  have J := h.toJet
  have up := h.up
  have ne : ∀ x, co p 1 x ≠ 0 := fun x => (up x).ne'
  have d1 := fun x => co_deriv J x 1 (by norm_num)
  have d2 := fun x => co_deriv J x 2 (by norm_num)
  have d3 := fun x => co_deriv J x 3 (by norm_num)
  have f1 := co_flat J 1
  have f2 := co_flat J 2
  have f3 := co_flat J 3
  have f4 := co_flat J 4
  obtain ⟨k, hk, hl⟩ := h.lean
  have fz : Flat fun x => -co p 2 x / (2 * co p 1 x) := by
    refine ⟨f2.1.neg.div (measurable_const.mul f1.1), k / 2, fun x => ?_⟩
    have := up x
    rw [abs_div, abs_neg, abs_of_pos (by positivity : 0 < 2 * co p 1 x), div_le_iff₀ (by positivity)]
    linarith [hl x]
  have par := co_par J
  refine ⟨J.mild, J.pos, jet_space J, fun x => co_deriv J x 0 (by norm_num), fun x => ?_, fun x => ?_,
    fun x => ?_, co_flat J 0, f1, fz, ?_, ?_, up, fun x => ?_, fun x hx => ?_, fun x => (par x).1,
    fun x => ?_, fun x => (par x).2.1, fun x => ?_⟩
  · refine (d1 x).congr_deriv ?_
    have := ne x
    field_simp
  · refine ((d2 x).neg.div ((d1 x).const_mul 2) (mul_ne_zero two_ne_zero (ne x))).congr_deriv ?_
    have := ne x
    simp only [Pi.neg_apply]
    field_simp; ring
  · refine ((((d2 x).pow 2).sub ((d1 x).mul (d3 x))).sub (((d1 x).pow 3).const_mul 2)).div
      (((d1 x).pow 2).const_mul 2) (mul_ne_zero two_ne_zero (pow_ne_zero 2 (ne x))) |>.congr_deriv ?_
    have := ne x
    simp only [Pi.sub_apply, Pi.mul_apply, Pi.pow_apply]
    field_simp; norm_num; ring
  · have : Flat fun x => 2 * (co p 1 x * (-co p 2 x / (2 * co p 1 x)) ^ 2) - 1 / 2 * co p 3 x -
        co p 1 x ^ 2 := by flat
    refine this.of fun x => ?_
    have := ne x
    field_simp
  · have : Flat fun x => -1 / 2 * co p 4 x - 3 * (-co p 2 x / (2 * co p 1 x)) * co p 3 x +
        8 * co p 1 x * (-co p 2 x / (2 * co p 1 x)) ^ 3 - co p 1 x * co p 2 x := by flat
    refine this.of fun x => ?_
    have := ne x
    field_simp; ring
  · have := up x
    exact div_nonneg (h.conv x) (by positivity)
  · have u := up x
    have := h.drop x hx
    have e : -co p 2 x / (2 * co p 1 x) * ((co p 2 x ^ 2 - co p 1 x * co p 3 x - 2 * co p 1 x ^ 3) /
        (2 * co p 1 x ^ 2)) = (-co p 2 x * (co p 2 x ^ 2 - co p 1 x * co p 3 x -
          2 * co p 1 x ^ 3)) / (4 * co p 1 x ^ 3) := by
      field_simp; ring
    rw [e]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    linarith
  · simp only [(par x).2.1, (par x).2.2.1]; ring
  · simp only [(par x).2.1, (par x).2.2.1, (par x).2.2.2.1]; ring

/-- Bounded functions of time and position, measurable in the position. -/
def Tidy (g : ℝ → ℝ → ℝ) : Prop := (∀ t, Measurable (g t)) ∧ ∃ A, ∀ t x, |g t x| ≤ A

lemma Tidy.flat {g : ℝ → ℝ → ℝ} (h : Tidy g) (t : ℝ) : Flat (g t) :=
  ⟨h.1 t, h.2.choose, h.2.choose_spec t⟩

lemma Tidy.const (a : ℝ) : Tidy fun _ _ => a := ⟨fun _ => measurable_const, |a|, fun _ _ => le_rfl⟩

lemma Tidy.add {f g : ℝ → ℝ → ℝ} (hf : Tidy f) (hg : Tidy g) : Tidy fun t x => f t x + g t x := by
  obtain ⟨m, A, hA⟩ := hf
  obtain ⟨n, B, hB⟩ := hg
  exact ⟨fun t => (m t).add (n t), A + B, fun t x =>
    (abs_add_le _ _).trans (add_le_add (hA t x) (hB t x))⟩

lemma Tidy.mul {f g : ℝ → ℝ → ℝ} (hf : Tidy f) (hg : Tidy g) : Tidy fun t x => f t x * g t x := by
  obtain ⟨m, A, hA⟩ := hf
  obtain ⟨n, B, hB⟩ := hg
  exact ⟨fun t => (m t).mul (n t), A * B, fun t => bdd_mul (hA t) (hB t)⟩

lemma Tidy.sub {f g : ℝ → ℝ → ℝ} (hf : Tidy f) (hg : Tidy g) : Tidy fun t x => f t x - g t x := by
  have := hf.add ((Tidy.const (-1)).mul hg)
  convert this using 3; ring

lemma Tidy.pow {f : ℝ → ℝ → ℝ} (hf : Tidy f) : ∀ n : ℕ, Tidy fun t x => f t x ^ n
  | 0 => by simpa using Tidy.const 1
  | n + 1 => by simpa only [pow_succ] using (hf.pow n).mul hf

lemma bow_tidy (h : Jet p) (n : ℕ) : Tidy (bow p n) := by
  obtain ⟨C, _, hC⟩ := bow_bdd h n
  exact ⟨fun t => ((bow_cont h n).comp (Continuous.prodMk_right t)).measurable, C, hC⟩

/-- Boundedness of polynomials in time and position. -/
macro "tidy2" : tactic => `(tactic| repeat (first
  | assumption
  | exact Tidy.const _
  | apply Tidy.sub
  | apply Tidy.add
  | apply Tidy.mul
  | apply Tidy.pow))

/-- Average along the forward motion of a function of the remaining time and the position. -/
def tally (p : ℕ → ℝ → ℝ) (q0 : ℝ → ℝ) (s0 T : ℝ) (G : ℝ → ℝ → ℝ) (s : ℝ) : ℝ :=
  ∫ x, heat (s - s0).toNNReal q0 x * (tide p (T - s) x * G (T - s) x)

lemma tally_deriv (B : Bell q0 q1 q2) (J : Jet p) {T s0 : ℝ} {G Gx Gxx G' H : ℝ → ℝ → ℝ}
    (f0 : Tidy G) (f1 : Tidy Gx) (f2 : Tidy Gxx) (f' : Tidy G')
    (dG : ∀ t, 0 < t → ∀ x, HasDerivAt (fun t => G t x) (G' t x) t)
    (dx : ∀ t x, HasDerivAt (G t) (Gx t x) x) (dxx : ∀ t x, HasDerivAt (Gx t) (Gxx t x) x)
    (e : ∀ t x, 1 / 2 * Gxx t x + bow p 0 t x * Gx t x - G' t x = H t x) {s : ℝ}
    (hs : s ∈ Ioo s0 T) : HasDerivAt (tally p q0 s0 T G) (tally p q0 s0 T H s) s := by
  obtain ⟨_, A, hA⟩ := id f0
  obtain ⟨_, A', hA'⟩ := id f'
  have := flow_parts B J hs.1 hs.2 (fun t => f0.flat t) (fun t => f1.flat t) (fun t => f2.flat t)
    (fun t => f'.flat t) (A := max A A') (fun t x => (hA t x).trans (le_max_left _ _))
    (fun t x => (hA' t x).trans (le_max_right _ _)) dG dx dxx
  refine this.congr_deriv ?_
  unfold tally
  simp only [e]

/-- **Curvature along one interval of constant slope.** -/
theorem arch_curved (h : Arch p) (B : Bell q0 q1 q2) (s0 T : ℝ) : ∃ M M1 M2 : ℝ → ℝ,
    ∀ s ∈ Ioo s0 T, HasDerivAt (tally p q0 s0 T fun t x => bow p 0 t x ^ 2) (M s) s ∧
      HasDerivAt M (M1 s) s ∧ HasDerivAt M1 (M2 s) s ∧ 0 < M s ∧
      (0 ≤ M1 s → 3 / 2 * M1 s ^ 2 ≤ M s * M2 s) := by
  have J := h.toJet
  have t0 := bow_tidy J 0
  have t1 := bow_tidy J 1
  have t2 := bow_tidy J 2
  have t3 := bow_tidy J 3
  have t4 := bow_tidy J 4
  have d0 : ∀ t x, HasDerivAt (bow p 0 t) (bow p 1 t x) x := bow_deriv J (by norm_num)
  have d1 : ∀ t x, HasDerivAt (bow p 1 t) (bow p 2 t x) x := bow_deriv J (by norm_num)
  have d2 : ∀ t x, HasDerivAt (bow p 2 t) (bow p 3 t x) x := bow_deriv J (by norm_num)
  have d3 : ∀ t x, HasDerivAt (bow p 3 t) (bow p 4 t x) x := bow_deriv J (by norm_num)
  have e0 := fun t (ht : 0 < t) x => (bow_time J ht x).2.2.2.2
  have e1 := fun t (ht : 0 < t) x => (bow_time J ht x).1
  have e2 := fun t (ht : 0 < t) x => (bow_time J ht x).2.1
  refine ⟨tally p q0 s0 T fun t x => bow p 1 t x ^ 2,
    tally p q0 s0 T fun t x => bow p 2 t x ^ 2 - 2 * bow p 1 t x ^ 3,
    tally p q0 s0 T fun t x => bow p 3 t x ^ 2 - 12 * bow p 1 t x * bow p 2 t x ^ 2 +
      6 * bow p 1 t x ^ 4, fun s hs => ⟨?_, ?_, ?_, ?_⟩⟩
  · refine tally_deriv B J (Gx := fun t x => 2 * bow p 0 t x * bow p 1 t x)
      (Gxx := fun t x => 2 * bow p 1 t x ^ 2 + 2 * bow p 0 t x * bow p 2 t x)
      (G' := fun t x => 2 * bow p 0 t x * (1 / 2 * bow p 2 t x + bow p 0 t x * bow p 1 t x))
      (by tidy2) (by tidy2) (by tidy2) (by tidy2) (fun t ht x => ?_) (fun t x => ?_) (fun t x => ?_)
      (fun t x => by ring) hs
    · exact ((e0 t ht x).pow 2).congr_deriv (by simp)
    · exact ((d0 t x).pow 2).congr_deriv (by simp)
    · exact (((d0 t x).const_mul 2).mul (d1 t x)).congr_deriv (by ring)
  · refine tally_deriv B J (Gx := fun t x => 2 * bow p 1 t x * bow p 2 t x)
      (Gxx := fun t x => 2 * bow p 2 t x ^ 2 + 2 * bow p 1 t x * bow p 3 t x)
      (G' := fun t x => 2 * bow p 1 t x * (1 / 2 * bow p 3 t x + bow p 1 t x ^ 2 +
        bow p 0 t x * bow p 2 t x))
      (by tidy2) (by tidy2) (by tidy2) (by tidy2) (fun t ht x => ?_) (fun t x => ?_) (fun t x => ?_)
      (fun t x => by ring) hs
    · exact ((e1 t ht x).pow 2).congr_deriv (by simp)
    · exact ((d1 t x).pow 2).congr_deriv (by simp)
    · exact (((d1 t x).const_mul 2).mul (d2 t x)).congr_deriv (by ring)
  · refine tally_deriv B J
      (Gx := fun t x => 2 * bow p 2 t x * bow p 3 t x - 6 * bow p 1 t x ^ 2 * bow p 2 t x)
      (Gxx := fun t x => 2 * bow p 3 t x ^ 2 + 2 * bow p 2 t x * bow p 4 t x -
        12 * bow p 1 t x * bow p 2 t x ^ 2 - 6 * bow p 1 t x ^ 2 * bow p 3 t x)
      (G' := fun t x => 2 * bow p 2 t x * (1 / 2 * bow p 4 t x + 3 * bow p 1 t x * bow p 2 t x +
        bow p 0 t x * bow p 3 t x) - 6 * bow p 1 t x ^ 2 * (1 / 2 * bow p 3 t x + bow p 1 t x ^ 2 +
        bow p 0 t x * bow p 2 t x))
      (by tidy2) (by tidy2) (by tidy2) (by tidy2) (fun t ht x => ?_) (fun t x => ?_) (fun t x => ?_)
      (fun t x => by ring) hs
    · exact (((e2 t ht x).pow 2).sub (((e1 t ht x).pow 3).const_mul 2)).congr_deriv (by
        norm_num; ring)
    · exact (((d2 t x).pow 2).sub (((d1 t x).pow 3).const_mul 2)).congr_deriv (by norm_num; ring)
    · exact ((((d2 t x).const_mul 2).mul (d3 t x)).sub ((((d1 t x).pow 2).const_mul 6).mul
        (d2 t x))).congr_deriv (by simp; ring)
  · have B' := B.heat (s - s0).toNNReal
    have h' := h.heat (T - s).toNNReal
    have S := h'.site
    have u : ∀ x, bow p 1 (T - s) x ≠ 0 := fun x => (h'.up x).ne'
    have m := S.main B'
    have E1 : ∀ x, heat (s - s0).toNNReal q0 x * (heat (T - s).toNNReal (p 0) x *
        (co (fun j => heat (T - s).toNNReal (p j)) 1 x ^ 2 * (2 *
          (-co (fun j => heat (T - s).toNNReal (p j)) 2 x /
            (2 * co (fun j => heat (T - s).toNNReal (p j)) 1 x)) ^ 2 -
              co (fun j => heat (T - s).toNNReal (p j)) 1 x))) =
        1 / 2 * (heat (s - s0).toNNReal q0 x * (tide p (T - s) x * (bow p 2 (T - s) x ^ 2 -
          2 * bow p 1 (T - s) x ^ 3))) := fun x => by
      have := u x
      change heat (s - s0).toNNReal q0 x * (tide p (T - s) x * (bow p 1 (T - s) x ^ 2 * (2 *
        (-bow p 2 (T - s) x / (2 * bow p 1 (T - s) x)) ^ 2 - bow p 1 (T - s) x))) = _
      field_simp
    have E2 : ∀ x, heat (s - s0).toNNReal q0 x * (heat (T - s).toNNReal (p 0) x *
        (4 * co (fun j => heat (T - s).toNNReal (p j)) 1 x ^ 2 * (2 *
          (-co (fun j => heat (T - s).toNNReal (p j)) 2 x /
            (2 * co (fun j => heat (T - s).toNNReal (p j)) 1 x)) ^ 2 -
          (co (fun j => heat (T - s).toNNReal (p j)) 2 x ^ 2 -
            co (fun j => heat (T - s).toNNReal (p j)) 1 x *
              co (fun j => heat (T - s).toNNReal (p j)) 3 x -
                2 * co (fun j => heat (T - s).toNNReal (p j)) 1 x ^ 3) /
                  (2 * co (fun j => heat (T - s).toNNReal (p j)) 1 x ^ 2) -
              co (fun j => heat (T - s).toNNReal (p j)) 1 x) ^ 2 - 48 *
          (-co (fun j => heat (T - s).toNNReal (p j)) 2 x /
            (2 * co (fun j => heat (T - s).toNNReal (p j)) 1 x)) ^ 2 *
              co (fun j => heat (T - s).toNNReal (p j)) 1 x ^ 3 +
                6 * co (fun j => heat (T - s).toNNReal (p j)) 1 x ^ 4)) =
        heat (s - s0).toNNReal q0 x * (tide p (T - s) x * (bow p 3 (T - s) x ^ 2 -
          12 * bow p 1 (T - s) x * bow p 2 (T - s) x ^ 2 + 6 * bow p 1 (T - s) x ^ 4)) := fun x => by
      have := u x
      change heat (s - s0).toNNReal q0 x * (tide p (T - s) x * (4 * bow p 1 (T - s) x ^ 2 * (2 *
        (-bow p 2 (T - s) x / (2 * bow p 1 (T - s) x)) ^ 2 - (bow p 2 (T - s) x ^ 2 -
          bow p 1 (T - s) x * bow p 3 (T - s) x - 2 * bow p 1 (T - s) x ^ 3) /
            (2 * bow p 1 (T - s) x ^ 2) - bow p 1 (T - s) x) ^ 2 - 48 *
          (-bow p 2 (T - s) x / (2 * bow p 1 (T - s) x)) ^ 2 * bow p 1 (T - s) x ^ 3 +
            6 * bow p 1 (T - s) x ^ 4)) = _
      field_simp; ring
    simp only [E1, E2, integral_const_mul] at m
    have pos : 0 < tally p q0 s0 T (fun t x => bow p 1 t x ^ 2) s := by
      have i : Integrable fun x => heat (s - s0).toNNReal q0 x * (tide p (T - s) x *
          bow p 1 (T - s) x ^ 2) := (B'.t0.mul (h'.mild.mul ((t1.flat (T - s)).pow 2).mild)).int
      refine (integral_pos_iff_support_of_nonneg (fun x => ?_) i).2 ?_
      · exact mul_nonneg (B'.pos x).le (mul_nonneg (h'.pos x).le (sq_nonneg _))
      · have : Function.support (fun x => heat (s - s0).toNNReal q0 x * (tide p (T - s) x *
            bow p 1 (T - s) x ^ 2)) = univ := eq_univ_of_forall fun x =>
          (mul_pos (B'.pos x) (mul_pos (h'.pos x) (by have := u x; positivity))).ne'
        rw [this]; simp
    refine ⟨pos, fun hM => ?_⟩
    have := m (by
      have : 0 ≤ ∫ x, heat (s - s0).toNNReal q0 x * (tide p (T - s) x * (bow p 2 (T - s) x ^ 2 -
        2 * bow p 1 (T - s) x ^ 3)) := hM
      positivity)
    refine le_trans (le_of_eq ?_) this
    unfold tally; ring

end GaussianRounds

#print axioms GaussianRounds.arch_curved
