import RoundWork

/-! The algorithm of a plan uses a number of operations of the order of the number of entries of the
matrix. The functions of the plan count as single operations. -/

open Matrix Set

noncomputable section

namespace Access

namespace Plan
variable {r m w : ℕ} (p : Plan r m w)

/-- Function `k` of the plan as an operation on the seed and the coordinates of one row. -/
def oper (k : ℕ) : Op :=
  ⟨(m + 1) * w + 1, fun x => p.φ k (projIcc 0 1 zero_le_one (x 0), fun l => x l.succ)⟩

lemma oper_cont (k : ℕ) : UniformContinuous (p.oper k).2 := by
  refine (p.cont k).comp (UniformContinuous.prodMk ?_ ?_)
  · exact (LipschitzWith.projIcc zero_le_one).uniformContinuous.comp (Pi.uniformContinuous_proj (fun _ : Fin ((m + 1) * w + 1) => ℝ) 0)
  · exact uniformContinuous_pi.2 fun l => Pi.uniformContinuous_proj (fun _ : Fin ((m + 1) * w + 1) => ℝ) l.succ

section count
variable {n d : ℕ} (ω : Fin n → unitInterval)

/-- The numbers found in step `k`, which are the two directions, the image of the second one, and the
part of the image that is orthogonal to the first. -/
def found (k : ℕ) : Set (Matrix (Fin n) (Fin d) ℝ → ℝ) :=
  coords (fun X => (p.dirs ω X k).1) ∪ coords (fun X => (p.dirs ω X k).2) ∪
    coords (fun X => X *ᵥ (p.dirs ω X k).2) ∪
      coords fun X => X *ᵥ (p.dirs ω X k).2 - √d • (p.dirs ω X k).1

/-- Everything found before step `k`. -/
def known (k : ℕ) : Set (Matrix (Fin n) (Fin d) ℝ → ℝ) := given n d ∪ ⋃ l ∈ Finset.range k, p.found ω l

lemma known_const (k : ℕ) (c : ℝ) : (fun _ => c) ∈ p.known (d := d) ω k := Or.inl (Or.inr ⟨c, rfl⟩)

lemma known_entry (k : ℕ) (i : Fin n) (j : Fin d) : (fun X => X i j) ∈ p.known ω k :=
  Or.inl (Or.inl ⟨i, j, rfl⟩)

lemma known_found {k l : ℕ} (h : l < k) : p.found (d := d) ω l ⊆ p.known ω k := fun _ hg =>
  Or.inr (mem_iUnion₂.2 ⟨l, Finset.mem_range.2 h, hg⟩)

lemma known_succ (k : ℕ) : p.known (d := d) ω (k + 1) = p.known ω k ∪ p.found ω k := by
  unfold known
  rw [Finset.range_add_one, Finset.set_biUnion_insert, union_assoc, union_comm (p.found ω k)]

variable {O : Set Op} (hO : ∀ k < (m + 1) * w, p.oper k ∈ O)
include hO

/-- The values of a function of the plan on all rows. -/
lemma gets_rows {k : ℕ} (hk : k < (m + 1) * w) : Gets O (p.known (d := d) ω k) n (coords fun X =>
    p.rows ω (fun l => X *ᵥ (p.dirs ω X l).2 - √d • (p.dirs ω X l).1) k) := by
  have a := gets_coords (O := O) (S := p.known (d := d) ω k) (N := 1) (v := fun X =>
    p.rows ω (fun l => X *ᵥ (p.dirs ω X l).2 - √d • (p.dirs ω X l).1) k) fun a => by
      let x : Fin ((m + 1) * w + 1) → Matrix (Fin n) (Fin d) ℝ → ℝ :=
        Fin.cons (fun _ => (ω a : ℝ)) fun l X => trim (k / w * w)
          (fun l => (X *ᵥ (p.dirs ω X l).2 - √d • (p.dirs ω X l).1) a) l
      have hx : ∀ i, x i ∈ p.known ω k := by
        intro i
        refine Fin.cases ?_ (fun l => ?_) i
        · exact p.known_const ω k _
        · simp only [x, Fin.cons_succ, trim]
          split_ifs with q
          · exact p.known_found ω (q.trans_le (block_le w k)) (Or.inr ⟨a, rfl⟩)
          · exact p.known_const ω k 0
      have e : (fun X => p.rows ω (fun l => X *ᵥ (p.dirs ω X l).2 - √d • (p.dirs ω X l).1) k a) =
          fun X => (p.oper k).2 fun i => x i X := by
        funext X
        simp only [rows, oper, x, Fin.cons_zero, Fin.cons_succ, projIcc_val]
      rw [e]
      exact Gets.op (Or.inr (hO k hk)) x hx
  exact a.le (by simp)

/-- One step of the algorithm. -/
lemma gets_found {k : ℕ} (hk : k < (m + 1) * w) (hn : 1 ≤ n) (hd : 1 ≤ d) :
    Gets O (p.known (d := d) ω k) ((8 * k + 20) * (n * d)) (p.found ω k) := by
  have nD : n ≤ n * d := Nat.le_mul_of_pos_right n hd
  have dD : d ≤ n * d := Nat.le_mul_of_pos_left d hn
  have D1 : 1 ≤ n * d := Nat.mul_pos hn hd
  set S := p.known (d := d) ω k with hS
  have c0 := p.known_const (d := d) ω k
  set L := coords fun X : Matrix (Fin n) (Fin d) ℝ => (p.dirs ω X k).1 with hL
  set R := coords fun X : Matrix (Fin n) (Fin d) ℝ => (p.dirs ω X k).2 with hR
  set I := coords fun X : Matrix (Fin n) (Fin d) ℝ => X *ᵥ (p.dirs ω X k).2 with hI
  have left : Gets O S (n + (4 * k * n + 3 * n + 2)) L := by
    by_cases hw : k < w
    · refine .of_sub (coords_sub.2 fun i => ?_)
      have : (fun X : Matrix (Fin n) (Fin d) ℝ => (p.dirs ω X k).1 i) = fun _ => 0 := by
        funext X; rw [p.dirs_left, if_pos hw]; rfl
      rw [this]; exact c0 0
    · have a := p.gets_rows (d := d) ω hO hk
      have b := gets_gs (O := O) (S := S ∪ coords fun X : Matrix (Fin n) (Fin d) ℝ =>
        p.rows ω (fun l => X *ᵥ (p.dirs ω X l).2 - √d • (p.dirs ω X l).1) k)
        (fun c => Or.inl (c0 c)) k (v := fun l X => (p.dirs ω X l).1)
        (fun l hl => ((subset_union_left.trans (subset_union_left.trans subset_union_left)).trans
          (p.known_found ω hl)).trans subset_union_left) subset_union_right
      have e : L = coords fun X : Matrix (Fin n) (Fin d) ℝ => gs k (fun l => (p.dirs ω X l).1)
          (p.rows ω (fun l => X *ᵥ (p.dirs ω X l).2 - √d • (p.dirs ω X l).1) k) := by
        rw [hL]; congr 1; funext X; rw [p.dirs_left, if_neg hw]
      rw [e]
      simpa only [Fintype.card_fin] using a.then b
  have right : Gets O (S ∪ L) (2 * (d * n) + (4 * k * d + 3 * d + 2)) R := by
    have back : Gets O (S ∪ L) (2 * (d * n)) (coords fun X : Matrix (Fin n) (Fin d) ℝ =>
        if k < w then axis d k else Xᵀ *ᵥ (p.dirs ω X k).1) := by
      split_ifs with hw
      · exact .of_sub (coords_sub.2 fun i => Or.inl (c0 _))
      · have := gets_mulVec (O := O) (S := S ∪ L) (fun c => Or.inl (c0 c))
          (M := fun X : Matrix (Fin n) (Fin d) ℝ => Xᵀ) (x := fun X => (p.dirs ω X k).1)
          (fun i => coords_sub.2 fun j => Or.inl (p.known_entry ω k j i)) subset_union_right
        simpa only [Fintype.card_fin] using this
    have b := gets_gs (O := O) (S := S ∪ L ∪ coords fun X : Matrix (Fin n) (Fin d) ℝ =>
        if k < w then axis d k else Xᵀ *ᵥ (p.dirs ω X k).1)
      (fun c => Or.inl (Or.inl (c0 c))) k (v := fun l X => (p.dirs ω X l).2)
      (fun l hl => ((subset_union_right.trans (subset_union_left.trans subset_union_left)).trans
        (p.known_found ω hl)).trans (subset_union_left.trans subset_union_left)) subset_union_right
    have e : R = coords fun X : Matrix (Fin n) (Fin d) ℝ => gs k (fun l => (p.dirs ω X l).2)
        (if k < w then axis d k else Xᵀ *ᵥ (p.dirs ω X k).1) := by
      rw [hR]; congr 1; funext X; rw [p.dirs_right]
    rw [e]
    simpa only [Fintype.card_fin] using back.then b
  have image : Gets O (S ∪ L ∪ R) (2 * (n * d)) I := by
    have := gets_mulVec (O := O) (S := S ∪ L ∪ R) (fun c => Or.inl (Or.inl (c0 c)))
      (M := fun X : Matrix (Fin n) (Fin d) ℝ => X) (x := fun X => (p.dirs ω X k).2)
      (fun i => coords_sub.2 fun j => Or.inl (Or.inl (p.known_entry ω k i j))) subset_union_right
    simpa only [Fintype.card_fin] using this
  have noise := gets_axpy (O := O) (S := S ∪ L ∪ R ∪ I) (x := fun X => X *ᵥ (p.dirs ω X k).2)
    (c := fun _ => √(d : ℝ)) (y := fun X : Matrix (Fin n) (Fin d) ℝ => (p.dirs ω X k).1)
    subset_union_right (Or.inl (Or.inl (Or.inl (c0 _))))
    (subset_union_right.trans (subset_union_left.trans subset_union_left))
  rw [Fintype.card_fin] at noise
  have LR := left.trans right
  have LRI := LR.trans (image.mono (union_assoc _ _ _).subset le_rfl subset_rfl)
  have all := LRI.trans (noise.mono (fun g hg => by
    simp only [mem_union] at hg ⊢; tauto) le_rfl subset_rfl)
  refine all.le ?_
  have k1 : 4 * k * n ≤ 4 * k * (n * d) := Nat.mul_le_mul_left _ nD
  have k2 : 4 * k * d ≤ 4 * k * (n * d) := Nat.mul_le_mul_left _ dD
  have e1 : (8 * k + 20) * (n * d) = 4 * k * (n * d) + 4 * k * (n * d) + 20 * (n * d) := by ring
  rw [e1, mul_comm d n]
  omega

/-- All steps of the algorithm. -/
lemma gets_known (hn : 1 ≤ n) (hd : 1 ≤ d) : ∀ k ≤ (m + 1) * w,
    Gets O (given n d) (k * ((8 * ((m + 1) * w) + 20) * (n * d))) (p.known ω k) := by
  intro k
  induction k with
  | zero => intro _; exact .of_sub (by simp [known])
  | succ k ih =>
    intro hk
    rw [known_succ, add_mul, one_mul]
    refine (ih (by omega)).trans ((p.gets_found ω hO (by omega) hn hd).mono subset_union_right ?_
      subset_rfl)
    gcongr; omega

omit hO in
/-- The entries of the returned frame. -/
lemma gets_finish (hn : 1 ≤ n) (hd : 1 ≤ d) : Gets O (p.known (d := d) ω ((m + 1) * w))
    ((2 * r * ((m + 1) * w) + 5 * (r * r) + r) * (n * d)) (⋃ s, coords fun X i =>
      p.finish (fun k => (p.dirs ω X k).2) i s) := by
  classical
  have dD : d ≤ n * d := Nat.le_mul_of_pos_left d hn
  have D1 : 1 ≤ n * d := Nat.mul_pos hn hd
  set K := (m + 1) * w with hK
  set S := p.known (d := d) ω K with hS
  have c0 := p.known_const (d := d) ω K
  set Q : Matrix (Fin n) (Fin d) ℝ → Matrix (Fin d) (Fin r) ℝ := fun X =>
    p.combine fun k => (p.dirs ω X k).2 with hQ
  set F : Set (Matrix (Fin n) (Fin d) ℝ → ℝ) := ⋃ s, coords fun X i => Q X i s with hF
  have one : Gets O S (r * (d * (2 * K))) F := by
    have := Gets.family (O := O) (S := S) (N := d * (2 * K)) (Finset.univ : Finset (Fin r))
      (F := fun s => coords fun X i => Q X i s) fun s _ => by
        have := gets_coords (O := O) (S := S) (N := 2 * K) (v := fun X i => Q X i s) fun i => by
          have a := Gets.family (O := O) (S := S) (N := 1) (Finset.range K)
            (F := fun k => {fun X => (p.dirs ω X k).2 i * p.c k s}) fun k hk =>
              gets_mul (p.known_found ω (Finset.mem_range.1 hk)
                (Or.inl (Or.inl (Or.inr ⟨i, rfl⟩)))) (c0 _)
          have b := gets_sum (O := O) (S := S ∪ ⋃ k ∈ Finset.range K,
            {fun X => (p.dirs ω X k).2 i * p.c k s}) (fun c => Or.inl (c0 c)) (Finset.range K)
            (f := fun k X => (p.dirs ω X k).2 i * p.c k s) fun k hk =>
              Or.inr (mem_iUnion₂.2 ⟨k, hk, rfl⟩)
          rw [Finset.card_range] at a b
          exact (a.then b).le (by omega)
        simpa only [Fintype.card_fin] using this
    rw [Finset.card_univ, Fintype.card_fin] at this
    exact this.mono subset_rfl le_rfl (by simp only [hF, Finset.mem_univ, iUnion_true]; exact subset_rfl)
  -- a number that is zero exactly for orthonormal columns
  set e : Matrix (Fin n) (Fin d) ℝ → ℝ := fun X => ∑ q : Fin r × Fin r,
    ((fun i => Q X i q.1) ⬝ᵥ (fun i => Q X i q.2) - (1 : Matrix (Fin r) (Fin r) ℝ) q.1 q.2) *
      ((fun i => Q X i q.1) ⬝ᵥ (fun i => Q X i q.2) - (1 : Matrix (Fin r) (Fin r) ℝ) q.1 q.2) with he
  have cF : ∀ s, coords (fun X i => Q X i s) ⊆ S ∪ F := fun s =>
    (subset_iUnion (fun s => coords fun X i => Q X i s) s).trans subset_union_right
  have two : Gets O (S ∪ F) (r * r * (2 * d + 2) + r * r) {e} := by
    have a := Gets.family (O := O) (S := S ∪ F) (N := 2 * d + 2)
      (Finset.univ : Finset (Fin r × Fin r)) (F := fun q => {fun X =>
        ((fun i => Q X i q.1) ⬝ᵥ (fun i => Q X i q.2) - (1 : Matrix (Fin r) (Fin r) ℝ) q.1 q.2) *
        ((fun i => Q X i q.1) ⬝ᵥ (fun i => Q X i q.2) - (1 : Matrix (Fin r) (Fin r) ℝ) q.1 q.2)})
      fun q _ => by
        have a1 := gets_dot (O := O) (S := S ∪ F) (fun c => Or.inl (c0 c)) (cF q.1) (cF q.2)
        rw [Fintype.card_fin] at a1
        have a2 := gets_sub (O := O) (S := (S ∪ F) ∪ {fun X => (fun i => Q X i q.1) ⬝ᵥ
          (fun i => Q X i q.2)}) (Or.inr rfl)
          (Or.inl (Or.inl (c0 ((1 : Matrix (Fin r) (Fin r) ℝ) q.1 q.2))))
        have a3 := (a1.then a2).then (gets_mul (Or.inr rfl) (Or.inr rfl))
        exact a3.le (by omega)
    have b := gets_sum (O := O) (S := (S ∪ F) ∪ ⋃ q ∈ (Finset.univ : Finset (Fin r × Fin r)),
      {fun X => ((fun i => Q X i q.1) ⬝ᵥ (fun i => Q X i q.2) -
        (1 : Matrix (Fin r) (Fin r) ℝ) q.1 q.2) * ((fun i => Q X i q.1) ⬝ᵥ (fun i => Q X i q.2) -
        (1 : Matrix (Fin r) (Fin r) ℝ) q.1 q.2)}) (fun c => Or.inl (Or.inl (c0 c)))
      (Finset.univ : Finset (Fin r × Fin r)) (f := fun q X =>
        ((fun i => Q X i q.1) ⬝ᵥ (fun i => Q X i q.2) - (1 : Matrix (Fin r) (Fin r) ℝ) q.1 q.2) *
        ((fun i => Q X i q.1) ⬝ᵥ (fun i => Q X i q.2) - (1 : Matrix (Fin r) (Fin r) ℝ) q.1 q.2))
      fun q hq => Or.inr (mem_iUnion₂.2 ⟨q, hq, rfl⟩)
    rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fin] at a b
    exact a.then b
  have test : ∀ X, (Q X)ᵀ * Q X = 1 ↔ e X ≤ 0 := fun X => by
    have nn : ∀ q ∈ (Finset.univ : Finset (Fin r × Fin r)), 0 ≤
        ((fun i => Q X i q.1) ⬝ᵥ (fun i => Q X i q.2) - (1 : Matrix (Fin r) (Fin r) ℝ) q.1 q.2) *
        ((fun i => Q X i q.1) ⬝ᵥ (fun i => Q X i q.2) - (1 : Matrix (Fin r) (Fin r) ℝ) q.1 q.2) :=
      fun q _ => mul_self_nonneg _
    rw [he]
    constructor
    · intro h
      refine le_of_eq (Finset.sum_eq_zero fun q _ => ?_)
      have := congrFun (congrFun h q.1) q.2
      rw [Matrix.mul_apply] at this
      rw [dotProduct, ← this]
      simp [transpose_apply]
    · intro h
      ext s t
      have := (Finset.sum_eq_zero_iff_of_nonneg nn).1 (le_antisymm h (Finset.sum_nonneg nn)) (s, t)
        (Finset.mem_univ _)
      have := sub_eq_zero.1 (mul_self_eq_zero.1 this)
      rw [← this, Matrix.mul_apply]; rfl
  have three : Gets O (S ∪ F ∪ {e}) (r * d) (⋃ s, coords fun X i =>
      p.finish (fun k => (p.dirs ω X k).2) i s) := by
    have := Gets.family (O := O) (S := S ∪ F ∪ {e}) (N := d) (Finset.univ : Finset (Fin r))
      (F := fun s => coords fun X i => p.finish (fun k => (p.dirs ω X k).2) i s) fun s _ => by
        have := gets_coords (O := O) (S := S ∪ F ∪ {e}) (N := 1)
          (v := fun X i => p.finish (fun k => (p.dirs ω X k).2) i s) fun i => by
            have := gets_pick (O := O) (S := S ∪ F ∪ {e}) (f := e) (g := fun _ => 0)
              (p := fun X => Q X i s) (q := fun _ => spare d r i s) (Or.inr rfl)
              (Or.inl (Or.inl (c0 0))) (Or.inl (cF s ⟨i, rfl⟩)) (Or.inl (Or.inl (c0 _)))
            have eq : (fun X => p.finish (fun k => (p.dirs ω X k).2) i s) =
                fun X => if e X ≤ 0 then Q X i s else spare d r i s := by
              funext X
              rw [finish]
              by_cases h : (Q X)ᵀ * Q X = 1
              · rw [if_pos ((test X).1 h)]; exact congrFun (congrFun (if_pos h) i) s
              · rw [if_neg fun h' => h ((test X).2 h')]; exact congrFun (congrFun (if_neg h) i) s
            rw [eq]; exact this
        simpa only [Fintype.card_fin, mul_one] using this
    rw [Finset.card_univ, Fintype.card_fin] at this
    exact this.mono subset_rfl le_rfl (by simp only [Finset.mem_univ, iUnion_true]; exact subset_rfl)
  refine ((one.trans two).then (three.mono (union_assoc _ _ _).subset le_rfl subset_rfl)).le ?_
  have b1 : r * (d * (2 * K)) ≤ 2 * r * K * (n * d) := by
    calc r * (d * (2 * K)) = 2 * r * K * d := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ dD
  have b2 : r * r * (2 * d + 2) + r * r ≤ r * r * (5 * (n * d)) := by
    calc r * r * (2 * d + 2) + r * r = r * r * (2 * d + 3) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ (by omega)
  have b3 : r * d ≤ r * (n * d) := Nat.mul_le_mul_left _ dD
  calc _ ≤ 2 * r * K * (n * d) + r * r * (5 * (n * d)) + r * (n * d) :=
        add_le_add (add_le_add b1 b2) b3
    _ = _ := by ring

end count

/-- **The algorithm of a plan is linear in the size of the matrix.** -/
theorem plan_cheap {n d : ℕ → ℕ} (hn : ∀ k, 1 ≤ n k) (ω : ∀ k, Fin (n k) → unitInterval)
    (P : ∀ k, Procedure Unit (n k) (d k) r r)
    (hP : ∀ k X, (P k).output m () X = p.finish fun l => (p.dirs (ω k) X l).2) :
    Quick m P := by
  set K := (m + 1) * w with hK
  refine ⟨K, fun j => p.oper j, K * (8 * K + 20) + (2 * r * K + 5 * (r * r) + r),
    fun j => p.oper_cont j, fun k => ?_⟩
  rcases Nat.eq_zero_or_pos (d k) with h | h
  · refine ⟨0, _, Nat.zero_le _, .start, ?_⟩
    rintro g ⟨i, -⟩
    exact absurd i.2 (by omega)
  have hO : ∀ l < (m + 1) * w, p.oper l ∈ range fun j : Fin K => p.oper j := fun l hl => ⟨⟨l, hl⟩, rfl⟩
  have a := p.gets_known (d := d k) (ω k) hO (hn k) h K le_rfl
  have b := p.gets_finish (O := range fun j : Fin K => p.oper j) (d := d k) (ω k) (hn k) h
  obtain ⟨N, hN, T, run, sub⟩ := a.then (b.mono subset_union_right le_rfl subset_rfl)
  refine ⟨N, T, hN.trans (le_of_eq (by ring)), run, ?_⟩
  rintro g ⟨i, s, rfl⟩
  refine sub (mem_iUnion.2 ⟨s, i, ?_⟩)
  funext X
  rw [hP]
end Plan

end Access

#print axioms Access.Plan.plan_cheap
