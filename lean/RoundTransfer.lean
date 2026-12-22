import RoundCoarse

/-! **Lower bound on the loss of every schedule.** Any law of the round problem comes from a delayed
displacement on a fine grid, up to an error that vanishes with the grid. -/

open MeasureTheory ProbabilityTheory Set Filter Matrix
open scoped NNReal Topology ENNReal

noncomputable section

namespace GaussianRounds

variable {J n : ℕ} {S : ℕ → Matrix (Fin 1) (Fin 1) ℝ} {R γ : ℝ → ℝ} {u : ℝ}

/-- Times of a schedule in rank one. -/
lemma times_mono (hS : Access.Schedule J S) : ∀ i j, i ≤ j → j ≤ J → S i 0 0 ≤ S j 0 0 := by
  intro i j hij
  induction j, hij using Nat.le_induction with
  | base => exact fun _ => le_rfl
  | succ j hij ih =>
    intro hj
    have a := (hS.mono j hj).diag_nonneg (i := 0)
    rw [Matrix.sub_apply] at a
    linarith [ih (by omega)]

/-- Times rounded up to a fine enough grid. -/
lemma exists_fits (hS : Access.Schedule J S) :
    ∃ n₁ : ℕ, ∀ n ≥ n₁, 0 < n → Fits (fun j => S j 0 0) J n fun j => ⌈(n : ℝ) * S j 0 0⌉₊ := by
  have mono := times_mono hS
  have s0 : S 0 0 0 = 0 := by rw [hS.zero]; rfl
  have s1 : S J 0 0 = 1 := by rw [hS.one]; exact one_apply_eq 0
  have ev : ∀ᶠ n : ℕ in atTop, ∀ j ∈ Finset.range J,
      S (j + 1) 0 0 - S j 0 0 = 0 ∨ 1 ≤ (n : ℝ) * (S (j + 1) 0 0 - S j 0 0) := by
    rw [Filter.eventually_all_finset]
    intro j hj
    rcases (sub_nonneg.2 (mono j (j + 1) j.le_succ (Finset.mem_range.1 hj))).eq_or_lt with h | h
    · exact Eventually.of_forall fun _ => Or.inl h.symm
    · filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop
        (1 / (S (j + 1) 0 0 - S j 0 0))] with n hn
      right
      rwa [div_le_iff₀ h] at hn
  obtain ⟨n₁, h₁⟩ := eventually_atTop.1 ev
  refine ⟨n₁, fun n hn n0 => ?_⟩
  have n0' : (0 : ℝ) < n := by exact_mod_cast n0
  have nn : ∀ j ≤ J, 0 ≤ S j 0 0 := fun j hj => s0 ▸ mono 0 j (Nat.zero_le _) hj
  have lo : ∀ j, (n : ℝ) * S j 0 0 ≤ (⌈(n : ℝ) * S j 0 0⌉₊ : ℝ) := fun j => Nat.le_ceil _
  have hi : ∀ j ≤ J, (⌈(n : ℝ) * S j 0 0⌉₊ : ℝ) < n * S j 0 0 + 1 := fun j hj =>
    Nat.ceil_lt_add_one (mul_nonneg n0'.le (nn j hj))
  refine ⟨by simp [s0], by simp [s1], fun i j hij hj => Nat.ceil_mono (by gcongr; exact mono i j hij hj),
    mono, fun j hj => ?_, fun j hj h => ?_, fun j hj => (hi j hj).le⟩
  · have a := lo j
    have b := hi j hj.le
    have c := lo (j + 1)
    have d := hi (j + 1) hj
    have e : ((⌈(n : ℝ) * S (j + 1) 0 0⌉₊ : ℝ) - ⌈(n : ℝ) * S j 0 0⌉₊) / n -
        (S (j + 1) 0 0 - S j 0 0) = (((⌈(n : ℝ) * S (j + 1) 0 0⌉₊ : ℝ) - n * S (j + 1) 0 0) -
          (⌈(n : ℝ) * S j 0 0⌉₊ - n * S j 0 0)) / n := by field_simp; ring
    rw [e, abs_div, abs_of_pos n0']
    gcongr
    exact abs_le.2 ⟨by linarith, by linarith⟩
  · refine (h₁ n hn j (Finset.mem_range.2 hj)).resolve_right fun h2 => ?_
    have a := lo (j + 1)
    have b := hi j hj.le
    rw [h] at a
    linarith

/-- **A delayed displacement on the fine grid.** -/
theorem coarse_paced (hn : 0 < n) {q : ℕ → ℕ} (hS : Access.Schedule J S)
    (F : Fits (fun j => S j 0 0) J n q) {D : Access.Input 1 J → Fin 1 → ℝ}
    (hD : Access.Delayed J S (1 - S 1) D) (hJ : 0 < J) :
    Paced (seeded n) ((Finset.range (J + 1)).image q) u (u ^ 2 / n)
      fun p => u * D (shrink (fun j => S j 0 0) J n q p) 0 := by
  set ψ := shrink (fun j => S j 0 0) J n q
  have mp : MeasurePreserving ψ (Access.inputs n (even n)) (Access.inputs J S) :=
    shrink_law F hn hS fun _ => rfl
  have n0 : (0 : ℝ) < n := by exact_mod_cast hn
  have cut : ∀ j ≤ J, q j ∈ (Finset.range (J + 1)).image q := fun j hj =>
    Finset.mem_image_of_mem _ (Finset.mem_range.2 (by omega))
  have l0 : MemLp (fun x => D x 0) 2 (Access.inputs J S) :=
    (memLp_pi_iff.1 hD.sq) 0
  have lD : MemLp (fun p => D (ψ p) 0) 2 (Access.inputs n (even n)) := l0.comp_measurePreserving mp
  have dot : ∀ x : Fin 1 → ℝ, (fun _ : Fin 1 => (1 : ℝ)) ⬝ᵥ x = x 0 := fun x => by simp [dotProduct]
  have quad : ∀ A : Matrix (Fin 1) (Fin 1) ℝ, (A *ᵥ fun _ => 1) 0 = A 0 0 :=
    fun A => by simp [dotProduct, Matrix.mulVec]
  have push : ∀ f : Access.Input 1 J → ℝ, AEStronglyMeasurable f (Access.inputs J S) →
      ∫ p, f (ψ p) ∂(Access.inputs n (even n)) = ∫ x, f x ∂(Access.inputs J S) := fun f hf => by
    rw [← mp.map_eq] at hf ⊢
    exact (integral_map mp.measurable.aemeasurable hf).symm
  have sq : ∀ f : Access.Input 1 J → ℝ, AEStronglyMeasurable f (Access.inputs J S) →
      ∫ p, (u * f (ψ p)) ^ 2 ∂(Access.inputs n (even n)) =
        u ^ 2 * ∫ x, f x ^ 2 ∂(Access.inputs J S) := fun f hf => by
    simp_rw [mul_pow]
    rw [integral_const_mul, push (fun x => f x ^ 2) (hf.pow 2)]
  refine ⟨F.zero ▸ cut 0 (Nat.zero_le _), F.last ▸ cut J le_rfl, ?_, lD.const_mul u, ?_, ?_, ?_⟩
  · intro p hp
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hp
    exact F.le (by have := Finset.mem_range.1 hj; omega)
  · have m : Measurable fun p => u * D (ψ p) 0 :=
      (((measurable_pi_apply 0).comp hD.meas).comp mp.measurable).const_mul u
    exact m.mono (before_all n) le_rfl
  · have a := hD.total fun _ => 1
    simp only [dot, quad, Matrix.sub_apply, Matrix.one_apply_eq] at a
    have s1 : 0 ≤ S 1 0 0 := by
      have := F.up 0 1 (Nat.zero_le _) hJ
      simp only [hS.zero, Matrix.zero_apply] at this
      exact this
    rw [sq (fun x => D x 0) l0.1]
    nlinarith [sq_nonneg u]
  · intro i hi hin
    -- the last coarse time at or before the cut
    obtain ⟨j, jJ, qj, qj'⟩ : ∃ j < J, q j = i ∧ i < q (j + 1) := by
      have a := Nat.findGreatest_spec (P := fun j => q j ≤ i) (Nat.zero_le J)
        (by rw [F.zero]; exact Nat.zero_le _)
      have b := Nat.findGreatest_le (P := fun j => q j ≤ i) J
      set j := Nat.findGreatest (fun j => q j ≤ i) J
      have jJ : j < J := by
        refine b.lt_of_ne fun c => ?_
        rw [c, F.last] at a; omega
      obtain ⟨l, hl, e⟩ := Finset.mem_image.1 hi
      have lJ : l ≤ J := by have := Finset.mem_range.1 hl; omega
      have lj : l ≤ j := Nat.le_findGreatest lJ e.le
      refine ⟨j, jJ, le_antisymm a (e ▸ F.mono l j lj b), ?_⟩
      by_contra c
      have := Nat.le_findGreatest (P := fun j => q j ≤ i) jJ (not_lt.1 c)
      exact absurd this (Nat.not_succ_le_self j)
    -- the coarse prediction
    set g := (Access.inputs J S)[fun x => D x 0 | Access.before 1 J j] with hg
    have lg : MemLp g 2 (Access.inputs J S) := l0.condExp (by norm_num)
    have mg : StronglyMeasurable[Access.before 1 J j] g := stronglyMeasurable_condExp
    have err : ∫ x, (D x 0 - g x) ^ 2 ∂(Access.inputs J S) ≤ 1 - S (j + 1) 0 0 := by
      have a := hD.delay j jJ fun _ => 1
      simp only [dot, quad, Pi.sub_apply, Matrix.sub_apply, Matrix.one_apply_eq] at a
      refine le_trans (le_of_eq (integral_congr_ae ?_)) a
      have c := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 => ℝ) 0).comp_condExp_comm
        (m := Access.before 1 J j) (hD.sq.integrable (by norm_num))
      filter_upwards [c] with x hx
      have hx' : ((Access.inputs J S)[D | Access.before 1 J j]) x 0 = g x := hx
      rw [hx']
    have best := Access.condExp_best (Access.before_le 1 n i) (lD.const_mul u)
      ((lg.comp_measurePreserving mp).const_mul u) (by
        have a : Measurable[(Access.before 1 J j).comap ψ] (g ∘ ψ) :=
          mg.measurable.comp (comap_measurable ψ)
        have b := a.mono (shrink_info F jJ.le) le_rfl
        rw [qj] at b
        exact (b.const_mul u).stronglyMeasurable)
    refine best.trans ?_
    have c : ∀ p, u * D (ψ p) 0 - u * (g ∘ ψ) p = u * (fun x => D x 0 - g x) (ψ p) := fun p => by
      simp only [Function.comp]; ring
    simp_rw [c]
    refine (le_of_eq (sq (fun x => D x 0 - g x) (l0.1.sub lg.1))).trans ?_
    have cutle := aft_le hin (cut (j + 1) jJ) qj'
    have cutle' : (aft ((Finset.range (J + 1)).image q) n i : ℝ) ≤ q (j + 1) := by exact_mod_cast cutle
    have late := F.late (j + 1) jJ
    have fin : 1 - S (j + 1) 0 0 ≤ (n - aft ((Finset.range (J + 1)).image q) n i + 1) / n := by
      rw [le_div_iff₀ n0]; linarith
    calc _ ≤ u ^ 2 * ((n - aft ((Finset.range (J + 1)).image q) n i + 1) / n) :=
          mul_le_mul_of_nonneg_left (err.trans fin) (sq_nonneg u)
      _ = _ := by ring

/-- Outputs have a second moment. -/
lemma output_memLp {ν : Measure (Fin 1 → ℝ)} (h : ν ∈ Access.roundOutputs 1 m u) :
    MemLp (fun x : Fin 1 → ℝ => x 0) 2 ν ∧ IsProbabilityMeasure ν := by
  refine ⟨?_, Access.roundOutputs_prob ν h⟩
  obtain ⟨S, D, hS, hD, rfl⟩ := h
  have mo : Measurable fun x : Access.Input 1 (m + 1) => ∑ j, x.2 j + u • D x := by
    have := hD.meas; fun_prop
  unfold Access.outputLaw
  rw [memLp_map_measure_iff (measurable_pi_apply 0).aestronglyMeasurable mo.aemeasurable]
  have a : ∀ j : Fin (m + 1), MemLp (fun x : Access.Input 1 (m + 1) => x.2 j 0) 2
      (Access.inputs (m + 1) S) := by
    intro j
    have mp : MeasurePreserving (fun x : Access.Input 1 (m + 1) => x.2 j)
        (Access.inputs (m + 1) S) (Access.gauss (S (j + 1) - S j)) :=
      (measurePreserving_eval (fun j : Fin (m + 1) => Access.gauss (S (j + 1) - S j)) j).comp
        measurePreserving_snd
    have g := gauss_lift (hS.mono j j.2)
    have l : MemLp (fun x : Fin 1 → ℝ => x 0) 2 (Access.gauss (S (j + 1) - S j)) := by
      rw [← g.map_eq, memLp_map_measure_iff (measurable_pi_apply 0).aestronglyMeasurable
        g.measurable.aemeasurable]
      exact memLp_id_gaussianReal 2
    exact l.comp_measurePreserving mp
  have b := (memLp_finsetSum' Finset.univ fun j _ => a j).add
    (((memLp_pi_iff.1 hD.sq) 0).const_mul u)
  refine (memLp_congr_ae (Eventually.of_forall fun x => ?_)).2 b
  simp [Function.comp]

/-- **Schedules on fine grids.** Lipschitz scores of `m` rounds are approached by displacements on
fine grids with at most `m + 2` cuts, with the same grid for every score. -/
theorem schedule_near {m N₀ : ℕ} (hN₀ : 0 < N₀) {ν : Measure (Fin 1 → ℝ)}
    (hν : ν ∈ Access.roundOutputs 1 m u) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ p : ℕ in atTop, 0 < p ∧ ∃ (P : Finset ℕ) (D : Access.Input 1 (N₀ * p) → ℝ),
      Paced (seeded (N₀ * p)) P u (u ^ 2 / (N₀ * p : ℕ)) D ∧ P.card ≤ m + 2 ∧
      ∀ (L : ℝ) (f : ℝ → ℝ), Lip L f → ∫ x, f (x 0) ∂ν ≤
        ∫ x, f ((seeded (N₀ * p)).pos (N₀ * p) x + D x) ∂(Access.inputs (N₀ * p) (even (N₀ * p))) +
          L * ε := by
  obtain ⟨S, D, hS, hD, rfl⟩ := hν
  obtain ⟨n₁, fits⟩ := exists_fits hS
  have lim : Tendsto (fun p : ℕ => ((m + 1 : ℕ) : ℝ) * √(1 / (N₀ * p : ℕ)))
      atTop (𝓝 (((m + 1 : ℕ) : ℝ) * √0)) := by
    refine Tendsto.const_mul _ ((Real.continuous_sqrt.tendsto 0).comp ?_)
    exact tendsto_one_div_atTop_nhds_zero_nat.comp (tendsto_id.const_mul_atTop' hN₀)
  rw [Real.sqrt_zero, mul_zero] at lim
  filter_upwards [eventually_ge_atTop (n₁ + 1), lim.eventually (ge_mem_nhds hε)] with p p2 hp
  have pn : p ≤ N₀ * p := Nat.le_mul_of_pos_left _ hN₀
  refine ⟨by omega, ?_⟩
  set n := N₀ * p with hn
  have n0 : 0 < n := by omega
  have F := fits n (by omega) n0
  set q : ℕ → ℕ := fun j => ⌈(n : ℝ) * S j 0 0⌉₊
  have mp : MeasurePreserving (shrink (fun j => S j 0 0) (m + 1) n q) (Access.inputs n (even n))
      (Access.inputs (m + 1) S) := shrink_law F n0 hS fun _ => rfl
  have pc := coarse_paced (u := u) n0 hS F hD m.succ_pos
  have card : ((Finset.range (m + 1 + 1)).image q).card ≤ m + 2 :=
    Finset.card_image_le.trans (Finset.card_range _).le
  obtain ⟨i1, near⟩ := shrink_near F n0
  set ψ := shrink (fun j => S j 0 0) (m + 1) n q
  refine ⟨_, _, pc, card, fun L f hf => ?_⟩
  have L0 : 0 ≤ L := by have := (abs_nonneg _).trans (hf 1 0); simpa using this
  have cf : Continuous fun x : Fin 1 → ℝ => f (x 0) := hf.short.cont.comp (continuous_apply 0)
  have mo : Measurable fun x : Access.Input 1 (m + 1) => ∑ j, x.2 j + u • D x := by
    have := hD.meas; fun_prop
  have val : ∫ x, f (x 0) ∂(Access.outputLaw (m + 1) S u D) =
      ∫ p, f (∑ j, (ψ p).2 j 0 + u * D (ψ p) 0) ∂(Access.inputs n (even n)) := by
    unfold Access.outputLaw
    rw [← mp.map_eq, Measure.map_map mo mp.measurable, integral_map (mo.comp mp.measurable).aemeasurable
      cf.aestronglyMeasurable]
    refine integral_congr_ae (Eventually.of_forall fun p => ?_)
    simp only [Function.comp, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  obtain ⟨a, pa⟩ := output_memLp (u := u) ⟨S, D, hS, hD, rfl⟩
  have i0 : Integrable (fun p => f (∑ j, (ψ p).2 j 0 + u * D (ψ p) 0)) (Access.inputs n (even n)) := by
    have b := Walk.short_int hf.short a
    unfold Access.outputLaw at b
    rw [← mp.map_eq, Measure.map_map mo mp.measurable, integrable_map_measure
      cf.aestronglyMeasurable (mo.comp mp.measurable).aemeasurable] at b
    refine b.congr (Eventually.of_forall fun p => ?_)
    simp only [Function.comp, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [val]
  have i2 : Integrable (fun p => f ((seeded n).pos n p + u * D (ψ p) 0)) (Access.inputs n (even n)) :=
    Walk.short_int hf.short ((Walk.pos_memLp le_rfl).add pc.lp)
  calc _ ≤ ∫ p, (f ((seeded n).pos n p + u * D (ψ p) 0) +
        L * |(seeded n).pos n p - ∑ j, (ψ p).2 j 0|) ∂(Access.inputs n (even n)) := by
        refine integral_mono i0 (i2.add (i1.abs.const_mul L)) fun p => ?_
        have b := (le_abs_self _).trans (hf (∑ j, (ψ p).2 j 0 + u * D (ψ p) 0)
          ((seeded n).pos n p + u * D (ψ p) 0))
        rw [add_sub_add_right_eq_sub, abs_sub_comm] at b
        simp only
        linarith
    _ = _ := by rw [integral_add i2 (i1.abs.const_mul L), integral_const_mul]
    _ ≤ _ := add_le_add le_rfl (mul_le_mul_of_nonneg_left (near.trans hp) L0)

/-- **Every schedule with `m` rounds loses at least the leading constant over `m`.** -/
theorem schedule_loss (h : Best u R) (h1 : 0 < R 1) (hγ : Wedge γ)
    (e : ∀ t ∈ Icc (0 : ℝ) 1, R t = tail (R 1) γ t)
    (hc : ∀ t, 0 ≤ t → t < 1 → Gamma R t = pay u R t) {X : ℝ}
    (hX : X < u ^ 2 / 2 * (∫ t in (0 : ℝ)..1, 1 / R t * √(γ t)) ^ 2) :
    ∃ m₀ : ℕ, 0 < m₀ ∧ ∀ m ≥ m₀, ∀ ν ∈ Access.roundOutputs 1 m u,
      ∫ x, |x 0| ∂ν ≤ total u R - X / m := by
  obtain ⟨m₀, m0, key⟩ := paced_rate h h1 hγ e hc hX
  refine ⟨m₀, m0, fun m hm ν hν => ?_⟩
  obtain ⟨N₀, hN₀, p₀, hp₀⟩ := key m hm
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨p, hp, p0, P, D, hD, card, near⟩ :=
    ((eventually_ge_atTop p₀).and (schedule_near hN₀ hν hε)).exists
  have a := near 1 _ lip_abs
  linarith [hp₀ p hp p0 _ rfl (seeded _) P D hD card]

end GaussianRounds
