import GeneralDeltaIP.Paper2.BareissColumnCost

/-! # Logarithmic Euclidean descent, including the first possible swap -/

namespace GroupOptimization.GeneralDeltaIP.Paper.S2.Bareiss.Completion

open Matrix

variable {r n b s : ℕ} {Q : Grid r n} {S : State r n} {i : Fin r} {p j : Fin n}
  {h : r ≤ n} {x y : ℤ}

def potential (x y : ℤ) := x.natAbs.size + y.natAbs.size + (if x < y then 1 else 0)

theorem size_drop {a b : ℕ} (h : 2*a < b) : a.size < b.size := by
  have he : b.size ≠ 0 := by rw [Ne,Nat.size_eq_zero]; omega
  have lt : b < 2^(b.size-1)*2 := by
    rw [← pow_succ,show b.size - 1 + 1 = b.size by omega]
    exact Nat.lt_size_self b
  have le : a.size ≤ b.size - 1 := Nat.size_le.mpr (by omega)
  omega

theorem descent (hx : 0 ≤ x) (hy : 0 < y) :
    potential y (x%y) < potential x y := by
  have lt := Int.emod_lt_of_pos x hy
  rw [potential,potential,ite_eq_right (not_lt_of_ge lt.le)]
  by_cases e : x < y
  · rw [ite_eq_left e,Int.emod_eq_of_lt hx e]
    omega
  have q : 1 ≤ x/y := (Int.le_ediv_iff_mul_le hy).mpr (by simpa using le_of_not_gt e)
  have half : 2*(x%y) < x := by
    have u := Int.emod_add_mul_ediv x y
    nlinarith [mul_le_mul_of_nonneg_left q hy.le]
  have rem := Int.emod_nonneg x hy.ne'
  have drop : (x%y).natAbs.size < x.natAbs.size := size_drop (by omega)
  omega

theorem potential_le (hx : x.natAbs ≤ 2^b) (hy : y.natAbs ≤ 2^b) : potential x y ≤ 2*b+3 := by
  have lt : (2:ℕ)^b < 2^(b+1) := by
    rw [pow_succ]
    have : 0 < (2:ℕ)^b := by positivity
    omega
  have a := Nat.size_le.mpr (hx.trans_lt lt)
  have d := Nat.size_le.mpr (hy.trans_lt lt)
  unfold potential
  split <;> omega

theorem div_cost (hy : 0 < y) (a : x.natAbs ≤ 2^s) (d : y.natAbs ≤ 2^s) :
    (Run.divMod x y).Within 9 (2^s) := by
  have lt := Int.natAbs_lt_natAbs_of_nonneg_of_lt (Int.emod_nonneg x hy.ne')
    (Int.emod_lt_of_pos x hy)
  exact ⟨show 1 ≤ 9 by decide,le_rfl,
    max_le (max_le a d) (max_le ((Int.natAbs_ediv_le_natAbs _ _).trans a) (lt.le.trans d)),hy⟩

@[simp] theorem change_entry (S : State r n) (op : Op n) (a : Fin r) (k : Fin n) :
    (change op S).val.A a k = (op (S.A.row a) k).val := rfl

theorem norm_spec (a : Done Q S (i.val+1)) (hj : j ≤ place h i) :
    let T := (normalize 0 i j S).val
    Done Q T (i.val+1) ∧ 0 ≤ T.A i j ∧
      (∀ k, (T.A i k).natAbs = (S.A i k).natAbs) ∧
      (∀ k, k ≠ j → T.A i k = S.A i k) := by
  by_cases e : S.A i j < 0
  · have test : (Run.lt (S.A i j) 0).val = true := decide_eq_true e
    dsimp only [normalize]
    rw [ite_eq_left test]
    change Done Q (change (negate 0 j) S).val (i.val+1) ∧
      0 ≤ (change (negate 0 j) S).val.A i j ∧ _
    refine ⟨a.negate hj,by simp [e.le],?_,?_⟩
    · intro k
      change ((change (negate 0 j) S).val.A i k).natAbs = _
      by_cases eq : k = j <;> simp [eq]
    intro k ne
    change (change (negate 0 j) S).val.A i k = _
    simp [ne]
  have test : (Run.lt (S.A i j) 0).val ≠ true := fun e' ↦ e (of_decide_eq_true e')
  dsimp only [normalize]
  rw [ite_eq_right test]
  exact ⟨a,le_of_not_gt e,fun _ ↦ rfl,fun _ _ ↦ rfl⟩

/-- The active row retains its original bit bound, independently of
the bound on the other rows and the accumulated transformation. -/
structure Live (Q : Grid r n) (h : r ≤ n) (i : Fin r) (b : ℕ) (S : State r n) :
    Prop extends Done Q S (i.val+1) where
  pos : 0 ≤ S.A i (place h i)
  row : RowBound (S.A.row i) b

theorem live_start (a : Done Q S (i.val+1)) (u : Small S b) (h : r ≤ n) :
    Live Q h i b (normalize 0 i (place h i) S).val := by
  obtain ⟨d,nonneg,bound,_⟩ := norm_spec (h := h) a le_rfl
  exact ⟨d,nonneg,fun k ↦ (bound k).trans_le (u.data i k)⟩

theorem Live.norm (a : Live Q h i b S) (hj : j < place h i) :
    let T := (normalize 0 i j S).val
    Live Q h i b T ∧ 0 ≤ T.A i j ∧ (∀ k, k ≠ j → T.A i k = S.A i k) := by
  obtain ⟨d,nonneg,bound,eq⟩ := norm_spec a.toDone hj.le
  exact ⟨⟨d,(eq _ hj.ne').symm ▸ a.pos,fun k ↦ (bound k).trans_le (a.row k)⟩,nonneg,eq⟩

theorem Live.rotate (a : Live Q h i b S) (hj : j < place h i)
    (hx : S.A i (place h i) = x) (hy : S.A i j = y) (pos : 0 < y) :
    let T := (change (exchange (place h i) j (x/y)) S).val
    Live Q h i b T ∧ T.A i (place h i) = y ∧ T.A i j = x%y ∧
      (∀ k, k ≠ place h i → k ≠ j → T.A i k = S.A i k) := by
  let T := (change (exchange (place h i) j (x/y)) S).val
  have p : T.A i (place h i) = y := by simp [T,hy]
  have d : T.A i j = x%y := by simp [T,hj.ne,hx,hy,Int.emod_def]
  have eq (k) (e : k ≠ place h i) (f : k ≠ j) : T.A i k = S.A i k := by simp [T,e,f]
  refine ⟨⟨a.toDone.exchange hj _,p.symm ▸ pos.le,?_⟩,p,d,eq⟩
  intro k
  change (T.A i k).natAbs ≤ _
  by_cases e : k = place h i
  · rw [e,p,← hy]; exact a.row j
  by_cases f : k = j
  · rw [f,d]
    exact (Int.natAbs_lt_natAbs_of_nonneg_of_lt (Int.emod_nonneg x pos.ne')
      (Int.emod_lt_of_pos x pos)).le.trans (hy ▸ a.row j)
  rw [eq k e f]
  exact a.row k

end GroupOptimization.GeneralDeltaIP.Paper.S2.Bareiss.Completion
