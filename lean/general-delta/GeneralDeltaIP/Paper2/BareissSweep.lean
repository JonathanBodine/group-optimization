import GeneralDeltaIP.Paper2.BareissEuclidLoop

/-! # Clearing one primitive row -/

namespace GroupOptimization.GeneralDeltaIP.Paper.S2.Bareiss.Completion

open Matrix Finset

variable {r n b s : ℕ} {Q : Grid r n} {S : State r n} {i : Fin r} {j : Fin n}
  {h : r ≤ n}

def perColumn (n b : ℕ) := work n b * (2*b + 6)
def stageWork (n b : ℕ) := (n+1) * (2*b+16) * work n b

theorem pass_ok (a : Live Q h i b S) (u : Small S s) (j : Fin n) :
    let e := pass 0 i (place h i) j S
    Live Q h i b e.val ∧ Advance e s (perColumn n b) ∧
      ∀ k, k < place h i → e.val.A i k = if k = j then 0 else S.A i k := by
  have w := work_min n b
  dsimp only [pass]
  by_cases hj : j < place h i
  · rw [ite_eq_left hj]
    obtain ⟨d,cost⟩ := merge_ok a hj u
    refine ⟨d.toLive,(cost.pre (Run.control_cost 12 ())).mono ?_,?_⟩
    · unfold perColumn
      rw [show 2*b+6 = (2*b+5)+1 by omega,Nat.mul_add (work n b) (2*b+5) 1,Nat.mul_one]
      omega
    intro k hk
    by_cases e : k = j
    · rw [ite_eq_left e,e]
      exact d.zero
    rw [ite_eq_right e]
    exact d.away k hk.ne e
  rw [ite_eq_right hj]
  refine ⟨a,((Advance.skip 4 u).pre (Run.control_cost 12 ())).mono ?_,?_⟩
  · unfold perColumn
    nlinarith
  intro k hk
  rw [ite_eq_right (show k ≠ j from fun e ↦ hj (e ▸ hk))]
  rfl

theorem sweep_ok (a : Live Q h i b S) (u : Small S s) (l : List (Fin n)) :
    let e := sweep 0 i (place h i) l S
    Live Q h i b e.val ∧ Advance e s (l.length * perColumn n b + 4) ∧
      ∀ k, k < place h i → e.val.A i k = if k ∈ l then 0 else S.A i k := by
  induction l generalizing S s with
  | nil => exact ⟨a,(Advance.skip 4 u).mono (by simp),fun k _ ↦ by simp [sweep,Run.control]⟩
  | cons j l ih =>
    obtain ⟨b',cost,atj⟩ := pass_ok a u j
    obtain ⟨d,c,away⟩ := ih b' cost.small
    refine ⟨d,(cost.seq c).mono ?_,?_⟩
    · rw [List.length_cons,Nat.succ_mul]
      omega
    intro k hk
    change (sweep 0 i (place h i) l (pass 0 i (place h i) j S).val).val.A i k = _
    rw [away k hk,atj k hk]
    by_cases m : k ∈ l <;> simp [m]

theorem later_rows (a : Done Q S (i.val+1)) (h : r ≤ n)
    {L : Grid n r} (inv : S.A * L = 1) {j : Fin n} (hj : place h i < j) : L j i = 0 := by
  change n-r+i.val < j.val at hj
  let k : Fin r := ⟨j.val - (n-r),by omega⟩
  have hk : i.val+1 ≤ k.val := by dsimp [k]; omega
  have ne : k ≠ i := by omega
  have eq : n-r+k.val = j.val := by dsimp [k]; omega
  have row (b : Fin n) : S.A k b = if b = j then 1 else 0 := by
    rw [a.rows k hk,target,Matrix.of_apply,eq]
    simp [Fin.ext_iff]
  have e := congrArg (fun X : Grid r r ↦ X k i) inv
  simpa [Matrix.mul_apply,row,Matrix.one_apply,ne] using e

/-- The i-th column of an integral right inverse is zero in all later
pivot positions. The remaining equation forces the new pivot to be a unit. -/
theorem pivot_one (a : Live Q h i b S) (prim : Cap.content Q = 1)
    (z : ∀ k, k < place h i → S.A i k = 0) : S.A i (place h i) = 1 := by
  obtain ⟨L,inv⟩ := a.toValid.split prim
  have unit : S.A i (place h i) * L (place h i) i = 1 := by
    have e := congrArg (fun X : Grid r r ↦ X i i) inv
    change (S.A * L) i i = (1 : Grid r r) i i at e
    rw [Matrix.mul_apply,Finset.sum_eq_single_of_mem (place h i) (mem_univ _),
      Matrix.one_apply,ite_eq_left rfl] at e
    · exact e
    intro k _ ne
    rcases ne.lt_or_gt with hk | hk
    · rw [z k hk,zero_mul]
    rw [later_rows a.toDone h inv hk,mul_zero]
  have abs := Int.isUnit_iff_natAbs_eq.mp (IsUnit.of_mul_eq_one _ unit)
  have pos := a.pos
  omega

theorem finish_row (a : Live Q h i b S) (hp : S.A i (place h i) = 1) :
    Done Q (change (shear (place h i) (S.A.row i)) S).val i.val := by
  have prev := a.toDone.shear h (S.A.row i)
  refine ⟨prev.toValid,?_⟩
  intro k hk j
  rcases hk.eq_or_lt with e | e
  · obtain rfl : i = k := Fin.ext e
    have p : j = place h i ↔ j.val = n-r+i.val := Fin.ext_iff
    simp [target,hp,p]
  exact prev.rows k e j

theorem stage_ok (a : Done Q S (i.val+1)) (prim : Cap.content Q = 1)
    (u : Small S b) (h : r ≤ n) :
    let e := stage h 0 i S
    Done Q e.val i.val ∧ Advance e b (stageWork n b) := by
  have hn : 1 ≤ n := by have := i.isLt; omega
  have init := normalize_cost h hn u i (place h i) b
  obtain ⟨live,cost,zero⟩ := sweep_ok (live_start a u h) init.small (List.finRange n)
  have pivot := pivot_one live prim (fun j hj ↦ by simpa using zero j hj)
  have c := change_cost h hn cost.small (shear_cost (place h i) live.row _)
  refine ⟨finish_row live pivot,(init.seq (cost.seq c)).mono ?_⟩
  rw [List.length_finRange,perColumn,stageWork]
  have w := work_min n b
  have u1 : updateWork n b ≤ work n b := by unfold updateWork work; omega
  nlinarith [Nat.zero_le (n * work n b),Nat.zero_le (b * work n b)]

end GroupOptimization.GeneralDeltaIP.Paper.S2.Bareiss.Completion
