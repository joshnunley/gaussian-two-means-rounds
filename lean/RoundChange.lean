import RoundFeed
import RoundShape

/-! The backward recursion depends continuously on its weights: a change of the weights changes it by
at most twice their distance in mean. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal Topology

noncomputable section

namespace GaussianRounds

section step
variable {l l' L C : ℝ} {d : ℝ≥0} {f s c : ℝ → ℝ}

lemma heat_near (hf : Lip 1 f) (e : ℝ≥0) (x : ℝ) : |heat e f x - f x| ≤ √e := by
  rcases eq_or_ne e 0 with rfl | he
  · simp [heat, gau, gaussianReal_zero_var]
  have e0 : 0 < (e : ℝ) := by exact_mod_cast pos_of_ne_zero he
  have r0 : 0 < √(e : ℝ) := Real.sqrt_pos.2 e0
  have rr : √(e : ℝ) * √(e : ℝ) = e := Real.mul_self_sqrt e0.le
  have v : ∫ z, z ^ 2 ∂(gau e) = e := by
    have := variance_id_gaussianReal (μ := 0) (v := e)
    rw [variance_eq_integral (by fun_prop)] at this
    simpa using this
  have sq : Integrable (fun z : ℝ => z ^ 2) (gau e) := Mild.id.sq.int e
  have i1 := hf.short.mild.int_shift e x
  have a : heat e f x - f x = ∫ z, (f (x + z) - f x) ∂(gau e) := by
    rw [integral_sub i1 (integrable_const _)]; simp [heat]
  rw [a]
  refine abs_integral_le_integral_abs.trans ?_
  have b : ∫ z, |f (x + z) - f x| ∂(gau e) ≤ ∫ z, (√(e : ℝ) / 2 + 1 / (2 * √(e : ℝ)) * z ^ 2) ∂(gau e) := by
    refine integral_mono (i1.sub (integrable_const _)).abs
      ((integrable_const _).add (sq.const_mul _)) fun z => ?_
    have h1 : |f (x + z) - f x| ≤ |z| := by simpa using hf (x + z) x
    refine h1.trans ?_
    have h2 : √(e : ℝ) / 2 + 1 / (2 * √(e : ℝ)) * z ^ 2 - |z| =
        1 / (2 * √(e : ℝ)) * (√(e : ℝ) - |z|) ^ 2 := by
      rw [← sq_abs z]; field_simp; ring
    have h3 : 0 ≤ 1 / (2 * √(e : ℝ)) * (√(e : ℝ) - |z|) ^ 2 := by positivity
    linarith
  refine b.trans (le_of_eq ?_)
  rw [integral_add (integrable_const _) (sq.const_mul _), integral_const_mul, v]
  simp only [integral_const, probReal_univ, one_smul]
  field_simp
  nlinarith

lemma heat_unit' (h : Mild s) (hb : ∀ x, |s x| ≤ 1) (x : ℝ) : |heat d s x| ≤ 1 := by
  refine abs_integral_le_integral_abs.trans ?_
  refine (integral_mono (h.int_shift d x).abs (integrable_const (1 : ℝ)) fun z => hb _).trans ?_
  simp

/-- Changing the weight of one step. -/
lemma swap_step (hl : 0 ≤ l) (hl' : 0 ≤ l') (hL : l' ≤ L) (hd : d ≤ 1) (h : Fine f s c)
    (hC : ∀ x, c x ≤ C) (x : ℝ) :
    back l' d f x ≤ back l d f x + 2 * (|l' - l| * d) + toll L C * (d * √d) := by
  have a := feed_loss hl' hL hd h hC x
  have hp := heat_unit' (d := d) h.mild h.bdd x
  set p := heat d s x
  have d0 : (0 : ℝ) ≤ d := d.2
  have b := steer_le h.short hl d x p
  have c1 := (abs_le.1 (heat_lip h.lip d (x + l' * d * p) (x + l * d * p))).2
  have e : x + l' * d * p - (x + l * d * p) = (l' - l) * d * p := by ring
  rw [e, abs_mul, abs_mul, abs_of_nonneg d0, one_mul] at c1
  have q0 : 0 ≤ |l' - l| * d := by positivity
  have c2 : |l' - l| * d * |p| ≤ |l' - l| * d := mul_le_of_le_one_right q0 hp
  have p2 : p ^ 2 ≤ 1 := by rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg _) hp
  have c3 : (l - l') * d * p ^ 2 ≤ |l' - l| * d := by
    have h1 : (l - l') * d ≤ |l' - l| * d :=
      mul_le_mul_of_nonneg_right (by rw [abs_sub_comm]; exact le_abs_self _) d0
    exact (mul_le_mul_of_nonneg_right h1 (sq_nonneg p)).trans (mul_le_of_le_one_right q0 p2)
  have c4 : l * d * p ^ 2 / 2 - l' * d / 2 * p ^ 2 = (l - l') * d * p ^ 2 / 2 := by ring
  linarith

lemma swap_rest (hl : 0 ≤ l) (hl' : 0 ≤ l') (hL : l' ≤ L) (hd : d ≤ 1) (hf : Lip 1 f) (x : ℝ) :
    back l' d f x ≤ back l d f x + L * room L * d := by
  have a := rest_loss hl' hL hd hf x
  have b := steer_le hf.short hl d x 0
  simp only [mul_zero, add_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    zero_div] at b
  linarith

end step

/-- The one-step losses on a fine grid add up to little. -/
lemma small_sum {K : ℕ} (hK : 0 < K) {Q : ℝ → ℝ} (hQ : ∀ η > 0, 0 ≤ Q η) {B : ℝ} (hB : 0 ≤ B)
    {ε : ℝ} (hε : 0 < ε) : ∃ η > 0, η ≤ ε ∧ ∃ M0 : ℕ, ∀ M ≥ M0, 0 < M → ∃ m : ℕ, 2 ≤ m ∧
      η * (K * M : ℕ) + 1 ≤ ((m - 1 : ℕ) : ℝ) ∧ (m : ℝ) ≤ η * (K * M : ℕ) + 3 ∧ ∑ i ∈ Finset.range (K * M), (if i + m < K * M then
        Q η * (1 / (K * M : ℕ) * √(1 / (K * M : ℕ))) else B * (1 / (K * M : ℕ))) ≤ ε := by
  set η := ε / (4 * (B + 1)) with hη
  have hη0 : 0 < η := by positivity
  have hQ0 := hQ η hη0
  obtain ⟨M0, hM0⟩ := exists_nat_gt ((4 * Q η / ε) ^ 2 + 12 * (B + 1) / ε)
  have hηε : η ≤ ε := by
    rw [hη, div_le_iff₀ (by positivity)]
    nlinarith
  refine ⟨η, hη0, hηε, M0, fun M hM hM1 => ?_⟩
  set N := K * M with hN
  have hN1 : 0 < N := Nat.mul_pos hK hM1
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN1
  have hNM : (M0 : ℝ) ≤ N := by
    have : M ≤ N := Nat.le_mul_of_pos_left M hK
    exact_mod_cast hM.trans this
  set d : ℝ := 1 / (N : ℕ) with hd
  have hd0 : 0 < d := by positivity
  have hNd : (N : ℝ) * d = 1 := by rw [hd]; field_simp
  set m := ⌈η * N⌉₊ + 2 with hm
  have hm2 : (m : ℝ) ≤ η * N + 3 := by
    have h1 := (Nat.ceil_lt_add_one (by positivity : 0 ≤ η * N)).le
    rw [hm]; push_cast; linarith
  refine ⟨m, by omega, ?_, hm2, ?_⟩
  · have h1 := Nat.le_ceil (η * N)
    have h2 : m - 1 = ⌈η * N⌉₊ + 1 := by omega
    rw [h2]; push_cast; linarith
  have hdd : 0 ≤ Q η * (d * √d) := by positivity
  have hBd : 0 ≤ B * d := by positivity
  have h1 : ∑ k ∈ Finset.range N, (if k + m < N then Q η * (d * √d) else B * d) ≤
      N * (Q η * (d * √d)) + m * (B * d) := by
    calc _ ≤ ∑ k ∈ Finset.range N,
          (Q η * (d * √d) + if k ∈ Finset.Ico (N - m) N then B * d else 0) := by
          refine Finset.sum_le_sum fun k hk => ?_
          have hk' := Finset.mem_range.1 hk
          split_ifs with a b b
          · linarith
          · linarith
          · linarith
          · exact absurd (Finset.mem_Ico.2 ⟨by omega, hk'⟩) b
      _ = N * (Q η * (d * √d)) +
          ∑ k ∈ Finset.range N, if k ∈ Finset.Ico (N - m) N then B * d else 0 := by
          rw [Finset.sum_add_distrib]; simp
      _ ≤ _ := by
          refine add_le_add le_rfl ?_
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
          refine mul_le_mul_of_nonneg_right ?_ hBd
          have : (Finset.range N).filter (fun k => k ∈ Finset.Ico (N - m) N) ⊆
              Finset.Ico (N - m) N := fun k hk => (Finset.mem_filter.1 hk).2
          have := Finset.card_le_card this
          rw [Nat.card_Ico] at this
          exact_mod_cast this.trans (by omega)
  refine h1.trans ?_
  have hN2 : (4 * Q η / ε) ^ 2 + 12 * (B + 1) / ε < N := hM0.trans_le hNM
  have a1 : N * (Q η * (d * √d)) ≤ ε / 4 := by
    have e1 : N * (Q η * (d * √d)) = Q η * √d := by
      calc _ = N * d * (Q η * √d) := by ring
        _ = _ := by rw [hNd, one_mul]
    rw [e1, hd, Real.sqrt_div zero_le_one, Real.sqrt_one, mul_one_div,
      div_le_iff₀ (Real.sqrt_pos.2 hNr)]
    have h2 : 4 * Q η / ε ≤ √N := Real.le_sqrt_of_sq_le (by
      have : 0 ≤ 12 * (B + 1) / ε := by positivity
      linarith)
    rw [div_le_iff₀ hε] at h2
    linarith
  have a2 : m * (B * d) ≤ ε / 2 := by
    have h2 : m * (B * d) ≤ (η * N + 3) * (B * d) := mul_le_mul_of_nonneg_right hm2 hBd
    have h3 : (η * N + 3) * (B * d) = η * B + 3 * B / N := by
      calc _ = η * B * (N * d) + 3 * B * d := by ring
        _ = _ := by rw [hNd, hd]; ring
    have h4 : η * B ≤ ε / 4 := by
      rw [hη, div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith
    have h5 : 3 * B / N ≤ ε / 4 := by
      rw [div_le_iff₀ hNr]
      have h6 : 12 * (B + 1) / ε ≤ N := by
        have : 0 ≤ (4 * Q η / ε) ^ 2 := by positivity
        linarith
      rw [div_le_iff₀ hε] at h6
      linarith
    linarith
  linarith

/-- Sums over a refined grid. -/
lemma sum_refine (g : ℕ → ℝ) {M : ℕ} (hM : 0 < M) (k n : ℕ) :
    ∑ i ∈ Finset.Ico (k * M) ((k + n) * M), g (i / M) = M * ∑ i ∈ Finset.Ico k (k + n), g i := by
  induction n with
  | zero => simp
  | succ n ih =>
    have e : (k + (n + 1)) * M = (k + n) * M + M := by ring
    rw [← Finset.sum_Ico_consecutive (n := (k + n) * M) _ (Nat.mul_le_mul_right M (by omega))
      (by rw [e]; omega), ih, ← add_assoc, Finset.sum_Ico_succ_top (by omega), mul_add]
    congr 1
    have : ∀ i ∈ Finset.Ico ((k + n) * M) ((k + n + 1) * M), g (i / M) = g (k + n) := fun i hi => by
      obtain ⟨a, b⟩ := Finset.mem_Ico.1 hi
      rw [Nat.div_eq_of_lt_le a b]
    rw [Finset.sum_congr rfl this, Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, ← Nat.sub_mul]
    congr 2
    simp

/-- **Change of the weights.** -/
theorem run_change {K : ℕ} (hK : 0 < K) {l l' : ℕ → ℝ} (hl : ∀ k, 0 ≤ l k) (hl' : ∀ k, 0 ≤ l' k)
    {k n : ℕ} (hk : k + n = K) (x : ℝ) :
    run l' (mesh K) (fun x => |x|) k n x ≤ run l (mesh K) (fun x => |x|) k n x +
      2 * ∑ i ∈ Finset.Ico k K, |l' i - l i| * (1 / K) := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  set L := ∑ i ∈ Finset.range K, (l i + l' i) with hLd
  have hL0 : 0 ≤ L := Finset.sum_nonneg fun i _ => add_nonneg (hl i) (hl' i)
  have hR := room_nonneg L
  have lL : ∀ i < K, l i ≤ L ∧ l' i ≤ L := fun i hi => by
    have := Finset.single_le_sum (f := fun i => l i + l' i)
      (fun i _ => add_nonneg (hl i) (hl' i)) (Finset.mem_range.2 hi)
    exact ⟨by linarith [hl' i], by linarith [hl i]⟩
  obtain ⟨η, hη, -, M0, hM0⟩ := small_sum hK (Q := fun η => toll L (L + 1 / √η)) (fun η _ => by
    unfold toll; positivity) (mul_nonneg hL0 hR) hε
  set M := max M0 1
  have hM : 0 < M := lt_of_lt_of_le one_pos (le_max_right _ _)
  obtain ⟨m, hm2, hm1, -, hs⟩ := hM0 M (le_max_left _ _) hM
  set N := K * M with hN
  have hN1 : 0 < N := Nat.mul_pos hK hM
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN1
  set d : ℝ≥0 := 1 / (N : ℝ≥0) with hd
  have hdr : (d : ℝ) = 1 / N := by rw [hd]; push_cast; rfl
  have hd0 : d ≠ 0 := by
    have : (N : ℝ≥0) ≠ 0 := by exact_mod_cast hN1.ne'
    rw [hd]; exact div_ne_zero one_ne_zero this
  have hd1 : d ≤ 1 := by
    rw [← NNReal.coe_le_coe, hdr, NNReal.coe_one, div_le_one hNr]; exact_mod_cast hN1
  have hNd : (N : ℝ) * d = 1 := by rw [hdr]; field_simp
  set e : ℕ → ℝ := fun i => if i + m < N then
    toll L (L + 1 / √η) * (1 / (N : ℕ) * √(1 / (N : ℕ))) else L * room L * (1 / (N : ℕ)) with he
  have e0 : ∀ i, 0 ≤ e i := fun i => by
    simp only [he, toll]; split_ifs <;> positivity
  have dl : ∀ j < N, j / M < K := fun j hj => Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact hj)
  have claim : ∀ n j, j + n = N → ∀ x,
      run (fun j => l' (j / M)) (fun _ => d) (fun x => |x|) j n x ≤
        run (fun j => l (j / M)) (fun _ => d) (fun x => |x|) j n x +
          ∑ i ∈ Finset.Ico j N, (2 * (|l' (i / M) - l (i / M)| * d) + e i) := by
    intro n
    induction n with
    | zero => intro j hj x; simp [run, ← hj]
    | succ n ih =>
      intro j hj x
      have jN : j < N := by omega
      rw [run_succ, run_succ, Finset.sum_eq_sum_Ico_succ_bot jN]
      have a := back_mono (hl' (j / M)) d (run_short (fun i => hl' _) (fun _ => d) lip_abs.short n (j + 1))
        (run_short (fun i => hl _) (fun _ => d) lip_abs.short n (j + 1)) (x := x) (y := x)
        fun z => ih (j + 1) (by omega) (x + z)
      have b : back (l' (j / M)) d (run (fun j => l (j / M)) (fun _ => d) (fun x => |x|) (j + 1) n) x ≤
          back (l (j / M)) d (run (fun j => l (j / M)) (fun _ => d) (fun x => |x|) (j + 1) n) x +
            (2 * (|l' (j / M) - l (j / M)| * d) + e j) := by
        by_cases g : j + m < N
        · obtain ⟨c, hc, hcC⟩ := left_fine (l := fun j => l (j / M)) (d := d) (k := j + 1) (n := n - 1)
            (fun i => hl _) hd0 (L := L) (fun i _ hi => (lL _ (dl i (by omega))).1) (by omega) 0
          rw [show n - 1 + (0 + 1) = n by omega] at hc
          have hτ : η ≤ ((n - 1 : ℕ) : ℝ) * d := by
            have h1 : ((m - 1 : ℕ) : ℝ) ≤ ((n - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega)
            calc η = η * N * d := by rw [mul_assoc, hNd, mul_one]
              _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) d.2
          have hc' : ∀ x, c x ≤ L + 1 / √η := fun x => (hcC x).trans (add_le_add le_rfl
            (one_div_le_one_div_of_le (Real.sqrt_pos.2 hη) (Real.sqrt_le_sqrt hτ)))
          have := swap_step (hl (j / M)) (hl' (j / M)) (lL _ (dl j jN)).2 hd1 hc hc' x
          simp only [he, g, if_true, ← hdr]
          rw [← add_assoc]; exact this
        · have := swap_rest (hl (j / M)) (hl' (j / M)) (lL _ (dl j jN)).2 hd1
            (run_nice (l := fun j => l (j / M)) (fun i => hl _) (fun _ => hd0) nice_abs n (j + 1)).lip x
          simp only [he, g, if_false, ← hdr]
          have q : 0 ≤ 2 * (|l' (j / M) - l (j / M)| * (d : ℝ)) := by positivity
          linarith
      linarith
  have base : ∀ l : ℕ → ℝ, (∀ k, 0 ≤ l k) → run (fun j => l (j / M)) (fun _ => d) (fun x => |x|)
      (k * M) (n * M) = run l (mesh K) (fun x => |x|) k n := fun l hl => by
    rw [← run_split (l := l) (d := mesh K) hl lip_abs.short hM n k]
    congr 1
    ext j; rw [hd, hN]; push_cast; rw [div_div]
  have fin := claim (n * M) (k * M) (by rw [← add_mul, hk]) x
  rw [base l hl, base l' hl'] at fin
  refine fin.trans ?_
  rw [add_assoc]
  refine add_le_add le_rfl ?_
  rw [Finset.sum_add_distrib]
  refine add_le_add (le_of_eq ?_) (le_trans ?_ hs)
  · rw [← Finset.mul_sum, ← Finset.sum_mul, ← Finset.sum_mul]
    have := sum_refine (fun i => |l' i - l i|) hM k n
    rw [hk] at this
    rw [this, hdr, hN]
    have hK' : (K : ℝ) ≠ 0 := by exact_mod_cast hK.ne'
    have hM' : (M : ℝ) ≠ 0 := by exact_mod_cast hM.ne'
    push_cast; field_simp
  · refine Finset.sum_le_sum_of_subset_of_nonneg (fun i hi => ?_) fun i _ _ => e0 i
    exact Finset.mem_range.2 (Finset.mem_Ico.1 hi).2

/-- The recursion changes little in a short time. -/
theorem run_move {N : ℕ} (hN : 0 < N) {l : ℕ → ℝ} (hl : ∀ k, 0 ≤ l k) {j n m : ℕ}
    (h : j + (n + m) = N) (x : ℝ) :
    |run l (mesh N) (fun x => |x|) j (n + m) x - run l (mesh N) (fun x => |x|) (j + n) m x| ≤
      2 * ∑ i ∈ Finset.Ico j (j + n), l i * (1 / N) + √(n / N) := by
  set l0 : ℕ → ℝ := fun i => if i < j + n then 0 else l i with hl0d
  have hl0 : ∀ k, 0 ≤ l0 k := fun k => by simp only [hl0d]; split_ifs; exacts [le_rfl, hl k]
  have tail : ∀ m k, j + n ≤ k → run l0 (mesh N) (fun x => |x|) k m =
      run l (mesh N) (fun x => |x|) k m := by
    intro m
    induction m with
    | zero => intro k _; rfl
    | succ m ih =>
      intro k hk
      rw [run_succ, run_succ, ih (k + 1) (by omega)]
      simp only [hl0d, not_lt.2 hk, if_false]
  have e1 : run l0 (mesh N) (fun x => |x|) j (n + m) =
      heat (n * (1 / (N : ℝ≥0))) (run l (mesh N) (fun x => |x|) (j + n) m) := by
    rw [run_add, tail m (j + n) le_rfl, run_merge (run_short hl _ lip_abs.short m _) (a := 0)
      (b := 1 / (N : ℝ≥0)) n j fun i _ hi => ⟨by simp only [hl0d, hi, if_true], rfl⟩]
    unfold back; simp
  have sm : ∑ i ∈ Finset.Ico j N, |l i - l0 i| * (1 / N) = ∑ i ∈ Finset.Ico j (j + n), l i * (1 / (N : ℝ)) := by
    rw [← Finset.sum_Ico_consecutive (n := j + n) _ (by omega) (by omega)]
    have z : ∑ i ∈ Finset.Ico (j + n) N, |l i - l0 i| * (1 / (N : ℝ)) = 0 :=
      Finset.sum_eq_zero fun i hi => by
        have := (Finset.mem_Ico.1 hi).1
        simp only [hl0d, not_lt.2 this, if_false, sub_self, abs_zero, zero_mul]
    rw [z, add_zero]
    refine Finset.sum_congr rfl fun i hi => ?_
    simp only [hl0d, (Finset.mem_Ico.1 hi).2, if_true, sub_zero, abs_of_nonneg (hl i)]
  have a := run_change hN hl0 hl h x
  have b := run_change hN hl hl0 h x
  simp only [abs_sub_comm (l0 _) (l _)] at b
  rw [sm] at a b
  have c := heat_near (run_nice hl (mesh_ne hN) nice_abs m (j + n)).lip (n * (1 / (N : ℝ≥0))) x
  rw [← e1] at c
  have r : √((n * (1 / (N : ℝ≥0)) : ℝ≥0) : ℝ) = √(n / N) := by push_cast; rw [mul_one_div]
  rw [r] at c
  have c' := abs_le.1 c
  rw [abs_le]; constructor <;> linarith [c'.1, c'.2]

end GaussianRounds

#print axioms GaussianRounds.run_change
#print axioms GaussianRounds.run_move
