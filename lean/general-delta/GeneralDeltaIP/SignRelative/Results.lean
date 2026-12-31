import GeneralDeltaChallenges.SignEquations
import GeneralDeltaIP.SignMasked.Results

/-! # Relative signs on a masked pair of columns -/

namespace GroupOptimization.GeneralDeltaIP.SignTable

open scoped Classical

variable {n r : ℕ}

theorem signs_write (S : Finset (Fin n)) (v : Fin n → ZMod 2) : Signs S (write S v) := by
  intro j
  unfold write
  split_ifs <;> simp

theorem exists_write {S : Finset (Fin n)} {x : Fin n → ℤ} (h : Signs S x) :
    ∃ v, write S v = x := by
  refine ⟨fun j ↦ if x j = 1 then 0 else 1,?_⟩
  funext j
  by_cases hj : j ∈ S
  · have hx : |x j| = 1 := by simpa [hj] using h j
    rcases (abs_eq (by decide : (0 : ℤ) ≤ 1)).mp hx with hp | hp <;> simp [write,hj,hp]
  have hx : x j = 0 := by simpa [hj] using h j
  simp [write,hj,hx]

private noncomputable def pairRow (S : Finset (Fin n)) (a b : Fin n) (v : Fin n → ZMod 2) :=
  fun j ↦ if allowed S a b j then write S v j else 0

private theorem mask_stack (S : Finset (Fin n)) (a b : Fin n)
    (B : Matrix (Fin r) (Fin n) ℤ) (v : Fin n → ZMod 2) :
    mask S a b (stack B (write S v)) = stack (mask S a b B) (pairRow S a b v) := by
  ext i j
  cases i using Fin.cases <;> rfl

private theorem pair_row (S : Finset (Fin n)) (a b : Fin n) (ne : a ≠ b)
    (v : Fin n → ZMod 2) :
    pairRow S a b (Pi.single b (v a + v b)) =
      if v a = 0 then pairRow S a b v else -pairRow S a b v := by
  have rule : ∀ u w : ZMod 2, (if u + w = 0 then (1 : ℤ) else -1) =
      if u = 0 then (if w = 0 then 1 else -1) else -(if w = 0 then 1 else -1) := by
    decide
  funext j
  rw [ite_apply]
  by_cases hj : j ∈ S
  · by_cases ja : j = a
    · subst j
      simp [pairRow,allowed,write,hj,ne]
      split <;> simp
    by_cases jb : j = b
    · subst j
      simpa [pairRow,allowed,write,hj] using rule (v a) (v b)
    simp [pairRow,allowed,hj,ja,jb]
  simp [pairRow,write,hj]

theorem relative : Relative := by
  intro r n B S v
  unfold Local Test trial
  refine forall_congr' fun a ↦ forall_congr' fun _ ↦ forall_congr' fun b ↦
    forall_congr' fun _ ↦ forall_congr' fun ne ↦ ?_
  rw [mask_stack,mask_stack,pair_row S a b ne]
  split
  · exact Iff.rfl
  exact ⟨stack_neg,fun h ↦ by simpa using stack_neg h⟩

end GroupOptimization.GeneralDeltaIP.SignTable
