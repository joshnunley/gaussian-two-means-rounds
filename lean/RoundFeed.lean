import RoundReach

/-! Feedback controls on a fine grid nearly attain the recursion, and their paths are spread out. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal Topology

set_option linter.unusedSectionVars false

noncomputable section

namespace GaussianRounds

lemma Fine.unique {f s c s' c' : ℝ → ℝ} (h : Fine f s c) (h' : Fine f s' c') : s = s' ∧ c = c' := by
  have e : s = s' := funext fun x => (h.ders x).unique (h'.ders x)
  subst e
  exact ⟨rfl, funext fun x => (h.derc x).unique (h'.derc x)⟩

/-- Value left after step `k` on a uniform grid, with slopes at most `L` in the next `n` steps. -/
theorem left_fine {l : ℕ → ℝ} {d : ℝ≥0} (hl : ∀ k, 0 ≤ l k) (hd : d ≠ 0) {L : ℝ} {k n : ℕ}
    (hL : ∀ i, k ≤ i → i < k + n → l i ≤ L) (hn : 0 < n) (r : ℕ) : ∃ c,
      Fine (Walk.left l (fun _ => d) k (n + (r + 1)))
        (pull l (fun _ => d) (fun x => |x|) sgn k (n + (r + 1))) c ∧
        ∀ x, c x ≤ L + 1 / √(n * d) := by
  have hd' : ∀ _ : ℕ, d ≠ 0 := fun _ => hd
  have h1 := run_fine (c := 0) hl hd' nice_abs k (n + r)
  have h2 := run_fine (c := 0) hl hd' nice_abs (k + n) r
  have h3 := run_fine' hl hd' h2 k n
  have e : Walk.left l (fun _ => d) k (n + (r + 1)) =
      run l (fun _ => d) (run l (fun _ => d) (fun x => |x|) (k + n) (r + 1)) k n := by
    rw [← run_add]
  rw [← e] at h3
  have h4 := h1.unique h3
  refine ⟨_, h1, fun x => ?_⟩
  rw [h4.2]
  have hL0 : 0 ≤ L := (hl k).trans (hL k le_rfl (by omega))
  refine bend_le hl hd' h2 hL0 hL (τ := n * d) ?_ ?_ x
  · have := d_pos hd; positivity
  · simp

namespace Walk
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} {N : ℕ} {d : ℕ → ℝ≥0}
  (W : Walk μ N d) (l : ℕ → ℝ) (p : ℕ → ℝ → ℝ)

/-- Path under feedback `p`. -/
def feed : ℕ → Ω → ℝ
  | 0 => fun _ => 0
  | k + 1 => fun ω => feed k ω + l k * d k * p k (feed k ω) + W.g k ω

variable {W l p}

lemma feed_path (k : ℕ) (ω : Ω) :
    W.path l 0 (fun k ω => p k (W.feed l p k ω)) k ω = W.feed l p k ω := by
  induction k with
  | zero => rfl
  | succ k ih => rw [path_succ, ih]; rfl

lemma feed_meas (hp : ∀ k, Measurable (p k)) {k : ℕ} (hk : k ≤ N) :
    Measurable[W.G k] (W.feed l p k) := by
  induction k with
  | zero => exact measurable_const
  | succ k ih =>
    have h1 := (ih (by omega)).mono (W.mono k.le_succ) le_rfl
    exact (h1.add (((hp k).comp h1).const_mul _)).add (W.gm k (by omega))

lemma feed_control (hp : ∀ k, Measurable (p k)) (hb : ∀ k x, |p k x| ≤ 1) :
    W.Control fun k ω => p k (W.feed l p k ω) :=
  ⟨fun k hk => (hp k).comp (feed_meas hp hk.le), 1, fun k _ _ => hb k _⟩

variable [IsProbabilityMeasure μ]

/-- Feedback with small one-step losses nearly attains the recursion. -/
theorem reward_ge (hl : ∀ k, 0 ≤ l k) (hp : ∀ k, Measurable (p k)) (hb : ∀ k x, |p k x| ≤ 1)
    {e : ℕ → ℝ} (he : ∀ k n, k + (n + 1) = N → ∀ x, left l d k (n + 1) x ≤
      heat (d k) (left l d (k + 1) n) (x + l k * d k * p k x) - l k * d k / 2 * p k x ^ 2 + e k) :
    run l d (fun x => |x|) 0 N 0 ≤
      W.reward l (fun x => |x|) 0 (fun k ω => p k (W.feed l p k ω)) + ∑ k ∈ Finset.range N, e k := by
  have hw := feed_control (W := W) (l := l) hp hb
  have key : ∀ k n, k + n = N → run l d (fun x => |x|) 0 N 0 ≤
      ∫ ω, left l d k n (W.feed l p k ω) ∂μ -
        ∑ i ∈ Finset.range k, l i * d i / 2 * ∫ ω, p i (W.feed l p i ω) ^ 2 ∂μ +
        ∑ i ∈ Finset.range k, e i := by
    intro k
    induction k with
    | zero => intro n hn; rw [zero_add] at hn; subst hn; simp [feed]
    | succ k ih =>
      intro n hn
      have h1 := ih (n + 1) (by omega)
      have hk : k < N := by omega
      have hF : Short (left l d (k + 1) n) := run_short hl d lip_abs.short n (k + 1)
      have hG : Short (left l d k (n + 1)) := run_short hl d lip_abs.short (n + 1) k
      have hm := feed_meas (W := W) (l := l) hp hk.le
      have hZ : ∀ j ≤ N, MemLp (W.feed l p j) 2 μ := fun j hj =>
        (path_memLp (l := l) (y := 0) hw hj).ae_eq (Eventually.of_forall (feed_path j))
      have hsq : Integrable (fun ω => p k (W.feed l p k ω) ^ 2) μ := (control_memLp hw hk).integrable_sq
      have hY : MemLp (fun ω => W.feed l p k ω + l k * d k * p k (W.feed l p k ω)) 2 μ :=
        (hZ k hk.le).add ((control_memLp hw hk).const_mul _)
      have hF' : Short (heat (d k) (left l d (k + 1) n)) := by
        obtain ⟨L, _, h⟩ := hF; exact (heat_lip h _).short
      have mF := hF.cont.measurable
      have mp := hp k
      have a := (fresh (W.le k) hm (g_meas hk) (W.gi k hk) (W.gl k hk)
        (Ψ := fun q : ℝ × ℝ => left l d (k + 1) n (q.1 + l k * d k * p k q.1 + q.2))
        (mF.comp (by fun_prop)) (short_int hF (hZ (k + 1) (by omega)))).1
      have a' : ∫ ω, left l d (k + 1) n (W.feed l p (k + 1) ω) ∂μ =
          ∫ ω, heat (d k) (left l d (k + 1) n)
            (W.feed l p k ω + l k * d k * p k (W.feed l p k ω)) ∂μ := a
      have i1 := short_int hF' hY
      have i2 := hsq.const_mul (l k * d k / 2)
      have b := integral_mono (short_int hG (hZ k hk.le)) ((i1.sub i2).add (integrable_const (e k)))
        fun ω => he k n (by omega) (W.feed l p k ω)
      simp only [Pi.add_apply, Pi.sub_apply] at b
      have i3 : Integrable (fun ω => heat (d k) (left l d (k + 1) n)
          (W.feed l p k ω + l k * d k * p k (W.feed l p k ω)) -
          l k * d k / 2 * p k (W.feed l p k ω) ^ 2) μ := i1.sub i2
      rw [integral_add i3 (integrable_const _), integral_sub i1 i2, integral_const_mul, ← a'] at b
      simp only [integral_const, probReal_univ, one_smul] at b
      rw [Finset.sum_range_succ, Finset.sum_range_succ]
      linarith
  have h := key N 0 (by omega)
  have e1 : ∫ ω, |W.path l 0 (fun k ω => p k (W.feed l p k ω)) N ω| ∂μ =
      ∫ ω, left l d N 0 (W.feed l p N ω) ∂μ :=
    integral_congr_ae (Eventually.of_forall fun ω => by simp only [feed_path]; rfl)
  rw [reward, e1]
  exact h

/-- Feedback that increases with the position leaves the path as spread out as the walk. -/
theorem feed_spread (hl : ∀ k, 0 ≤ l k) (hd : ∀ k, d k ≠ 0) (hp : ∀ k, Monotone (p k)) {k : ℕ}
    (hk : k ≤ N) : Spread μ (W.feed l p k) (∑ i ∈ Finset.range k, d i) := by
  induction k with
  | zero =>
    intro m h
    have hz : gau 0 = Measure.dirac 0 := gaussianReal_zero_var 0
    rw [Finset.range_zero, Finset.sum_empty, hz]
    by_cases h0 : 0 ≤ h
    · have : (Measure.dirac (0 : ℝ)).real {x | |x| ≤ h} = 1 := by
        rw [measureReal_def, Measure.dirac_apply_of_mem (by simpa using h0)]; simp
      rw [this]; exact measureReal_le_one
    · have : {ω | |W.feed l p 0 ω - m| ≤ h} = ∅ := by
        ext ω; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]
        intro hc; exact h0 ((abs_nonneg _).trans hc)
      rw [this]; simp
  | succ k ih =>
    rw [Finset.sum_range_succ]
    have h1 := (ih (by omega)).expand (T := fun x => x + l k * d k * p k x) fun x y hxy => by
      have : 0 ≤ l k * d k := mul_nonneg (hl k) (d k).2
      have := mul_le_mul_of_nonneg_left (hp k hxy) this
      linarith
    have hm := feed_meas (W := W) (l := l) (fun k => (hp k).measurable) (by omega : k ≤ N)
    exact h1.noise (W.le k) (hm.add (((hp k).measurable.comp hm).const_mul _)) (g_meas (by omega))
      (W.gi k (by omega)) (hd k) (W.gl k (by omega))

end Walk

/-- **Feedback nearly attains the recursion on fine grids**, with controls that increase with the
position. -/
theorem reach {K : ℕ} (hK : 0 < K) {l : ℕ → ℝ} (hl : ∀ k, 0 ≤ l k) {ε : ℝ} (hε : 0 < ε) :
    ∃ M0 : ℕ, ∀ M ≥ M0, 0 < M → ∃ p : ℕ → ℝ → ℝ, (∀ k, Monotone (p k)) ∧ (∀ k x, |p k x| ≤ 1) ∧
      ∀ {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
        (W : Walk μ (K * M) fun _ => 1 / (K * M : ℕ)),
        run l (fun _ => 1 / K) (fun x => |x|) 0 K 0 ≤ W.reward (fun j => l (j / M)) (fun x => |x|) 0
          (fun k ω => p k (W.feed (fun j => l (j / M)) p k ω)) + ε := by
  set L := ∑ i ∈ Finset.range K, l i
  have hL0 : 0 ≤ L := Finset.sum_nonneg fun i _ => hl i
  have hR := room_nonneg L
  set B := L * room L with hB
  have hB0 : 0 ≤ B := mul_nonneg hL0 hR
  set η := ε / (4 * (B + 1)) with hη
  have hη0 : 0 < η := by positivity
  set C := L + 1 / √η
  have hC0 : 0 ≤ C := by positivity
  set Q := toll L C
  have hQ0 : 0 ≤ Q := by
    change 0 ≤ (L * (2 * C + C ^ 2) / 2 + L ^ 2 + L * C) * room L; positivity
  obtain ⟨M0, hM0⟩ := exists_nat_gt ((4 * Q / ε) ^ 2 + 12 * (B + 1) / ε)
  refine ⟨M0, fun M hM hM1 => ?_⟩
  set N := K * M with hN
  have hN1 : 0 < N := Nat.mul_pos hK hM1
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN1
  have hNM : (M0 : ℝ) ≤ N := by
    have : M ≤ N := Nat.le_mul_of_pos_left M hK
    exact_mod_cast hM.trans this
  set l' : ℕ → ℝ := fun j => l (j / M) with hl'
  have hl0 : ∀ k, 0 ≤ l' k := fun k => hl _
  have hlL : ∀ i, i < N → l' i ≤ L := fun i hi => by
    refine Finset.single_le_sum (f := l) (fun i _ => hl i) (Finset.mem_range.2 ?_)
    exact Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact hi)
  set d : ℝ≥0 := 1 / (N : ℕ) with hd
  have hdr : (d : ℝ) = 1 / N := by rw [hd]; push_cast; rfl
  have hd0 : d ≠ 0 := by
    have : (N : ℝ≥0) ≠ 0 := by exact_mod_cast hN1.ne'
    rw [hd]; exact div_ne_zero one_ne_zero this
  have hd1 : d ≤ 1 := by
    rw [← NNReal.coe_le_coe, hdr, NNReal.coe_one, div_le_one hNr]; exact_mod_cast hN1
  have hNd : (N : ℝ) * d = 1 := by rw [hdr]; field_simp
  set m := ⌈η * N⌉₊ + 2 with hm
  have hm1 : η * N + 1 ≤ ((m - 1 : ℕ) : ℝ) := by
    have h1 := Nat.le_ceil (η * N)
    have h2 : m - 1 = ⌈η * N⌉₊ + 1 := by omega
    rw [h2]; push_cast; linarith
  have hm2 : (m : ℝ) ≤ η * N + 3 := by
    have h1 := (Nat.ceil_lt_add_one (by positivity : 0 ≤ η * N)).le
    rw [hm]; push_cast; linarith
  set σ : ℕ → ℝ → ℝ := fun k => pull l' (fun _ => d) (fun x => |x|) sgn (k + 1) (N - k - 1)
  have hσ : ∀ k, Nice (Walk.left l' (fun _ => d) (k + 1) (N - k - 1)) (σ k) := fun k =>
    run_nice hl0 (fun _ => hd0) nice_abs _ _
  set p : ℕ → ℝ → ℝ := fun k => if k + m < N then heat d (σ k) else fun _ => 0 with hp
  have hhs : ∀ k, heat d (σ k) = tilt 0 d (fun _ => 0) (σ k) := fun k => by
    ext x; simp [tilt, heat_const]
  have hpm : ∀ k, Monotone (p k) := fun k => by
    rw [hp]; simp only
    split_ifs
    · intro x y hxy
      exact integral_mono ((hσ k).mild.int_shift d x) ((hσ k).mild.int_shift d y)
        fun z => (hσ k).mono (by linarith)
    · exact monotone_const
  have hpb : ∀ k x, |p k x| ≤ 1 := fun k x => by
    rw [hp]; simp only
    split_ifs
    · rw [hhs]
      exact tilt_abs (Lip.short (L := 0) fun x y => by simp) (hσ k).mild (hσ k).bdd x
    · simp
  refine ⟨p, hpm, hpb, fun {Ω} _ {μ} _ W => ?_⟩
  have base : run l' (fun _ => d) (fun x => |x|) 0 N = run l (fun _ => 1 / K) (fun x => |x|) 0 K := by
    have h1 := run_split (l := l) (d := fun _ => 1 / K) hl lip_abs.short hM1 K 0
    rw [zero_mul] at h1
    rw [← h1]
    congr 1
    ext j; rw [hd, hN]; push_cast; rw [div_div]
  have key := Walk.reward_ge (W := W) (l := l') (p := p) hl0 (fun k => (hpm k).measurable) hpb
    (e := fun k => if k + m < N then Q * (d * √d) else B * d) fun k n hkn x => by
      have hln := hlL k (by omega)
      have hn : N - k - 1 = n := by omega
      by_cases hg : k + m < N
      · simp only [hp, hg, if_true]
        obtain ⟨c, hc, hcC⟩ := left_fine (l := l') (d := d) (k := k + 1) (n := n - 1) hl0 hd0
          (L := L) (fun i _ hi => hlL i (by omega)) (by omega) 0
        rw [show n - 1 + (0 + 1) = n by omega] at hc
        have hσn : σ k = pull l' (fun _ => d) (fun x => |x|) sgn (k + 1) n := by
          change pull l' (fun _ => d) (fun x => |x|) sgn (k + 1) (N - k - 1) = _; rw [hn]
        rw [hσn]
        have hτ : η ≤ ((n - 1 : ℕ) : ℝ) * d := by
          have h1 : ((m - 1 : ℕ) : ℝ) ≤ ((n - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega)
          calc η = η * N * d := by rw [mul_assoc, hNd, mul_one]
            _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) d.2
        have hc' : ∀ x, c x ≤ C := fun x => (hcC x).trans (add_le_add le_rfl
          (one_div_le_one_div_of_le (Real.sqrt_pos.2 hη0) (Real.sqrt_le_sqrt hτ)))
        exact feed_loss (hl0 k) hln hd1 hc hc' x
      · simp only [hp, hg, if_false]
        have := rest_loss (hl0 k) hln hd1 (run_nice hl0 (fun _ => hd0) nice_abs n (k + 1)).lip x
        simp only [mul_zero, add_zero]
        change back (l' k) d (Walk.left l' (fun _ => d) (k + 1) n) x ≤ _
        simpa using this
  rw [base] at key
  refine key.trans (add_le_add le_rfl ?_)
  have h1 : ∑ k ∈ Finset.range N, (if k + m < N then Q * (d * √d) else B * d) ≤
      N * (Q * (d * √d)) + m * (B * d) := by
    have hdd : 0 ≤ Q * (d * √(d : ℝ)) := by positivity
    calc _ ≤ ∑ k ∈ Finset.range N, (Q * (d * √d) + if k ∈ Finset.Ico (N - m) N then B * d else 0) := by
          refine Finset.sum_le_sum fun k hk => ?_
          have hk' := Finset.mem_range.1 hk
          have hBd : 0 ≤ B * (d : ℝ) := by positivity
          split_ifs with a b b
          · linarith
          · linarith
          · linarith
          · exact absurd (Finset.mem_Ico.2 ⟨by omega, hk'⟩) b
      _ = N * (Q * (d * √d)) + ∑ k ∈ Finset.range N, if k ∈ Finset.Ico (N - m) N then B * (d : ℝ) else 0 := by
          rw [Finset.sum_add_distrib]; simp
      _ ≤ _ := by
          refine add_le_add le_rfl ?_
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          have : (Finset.range N).filter (fun k => k ∈ Finset.Ico (N - m) N) ⊆ Finset.Ico (N - m) N :=
            fun k hk => (Finset.mem_filter.1 hk).2
          have := Finset.card_le_card this
          rw [Nat.card_Ico] at this
          exact_mod_cast this.trans (by omega)
  refine h1.trans ?_
  have hN2 : (4 * Q / ε) ^ 2 + 12 * (B + 1) / ε < N := hM0.trans_le hNM
  have a1 : N * (Q * (d * √d)) ≤ ε / 4 := by
    have e1 : N * (Q * (d * √(d : ℝ))) = Q * √d := by
      calc _ = N * d * (Q * √(d : ℝ)) := by ring
        _ = _ := by rw [hNd, one_mul]
    rw [e1, hdr, Real.sqrt_div zero_le_one, Real.sqrt_one, mul_one_div,
      div_le_iff₀ (Real.sqrt_pos.2 hNr)]
    have h2 : 4 * Q / ε ≤ √N := Real.le_sqrt_of_sq_le (by
      have : 0 ≤ 12 * (B + 1) / ε := by positivity
      linarith)
    rw [div_le_iff₀ hε] at h2
    linarith
  have a2 : m * (B * d) ≤ ε / 2 := by
    have h2 : m * (B * d) ≤ (η * N + 3) * (B * d) :=
      mul_le_mul_of_nonneg_right hm2 (by positivity)
    have h3 : (η * N + 3) * (B * d) = η * B + 3 * B / N := by
      calc _ = η * B * (N * d) + 3 * B * d := by ring
        _ = _ := by rw [hNd, hdr]; ring
    have h4 : η * B ≤ ε / 4 := by
      rw [hη, div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith
    have h5 : 3 * B / N ≤ ε / 4 := by
      rw [div_le_iff₀ hNr]
      have h6 : 12 * (B + 1) / ε ≤ N := by
        have : 0 ≤ (4 * Q / ε) ^ 2 := by positivity
        linarith
      rw [div_le_iff₀ hε] at h6
      linarith
    linarith
  linarith

end GaussianRounds

#print axioms GaussianRounds.reach
#print axioms GaussianRounds.Walk.feed_spread
