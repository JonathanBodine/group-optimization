import GeneralDeltaChallenges.GroundTest
import GeneralDeltaIP.ReadingProgram.Inverse

/-! # Grounding is equivalent to injectivity modulo two -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Gain.Reading

open Finset Matrix Module Cap
open scoped Classical

open Stable.Clause (Literal)
open Stable.Box (act)

variable {m n : ℕ}

private def marker (S : Finset (Fin m)) (j : Fin m) : ZMod 2 := if j ∈ S then 0 else 1

private theorem eval_unit (x : Fin m → ZMod 2) (i : Literal (Fin m)) :
    ∑ j, (unit i j : ZMod 2) * x j = x i.1 := by
  rw [sum_eq_single i.1]
  · have h : (-1 : ZMod 2) = 1 := by decide
    cases eq : i.2 <;> simp [unit,act,eq,h]
  · intro j _ ne
    simp [unit,ne]
  simp

private theorem detects (S : Finset (Fin m)) (v : Fin m → ℤ) (h : Simple v)
    (ne : ∑ j, (v j : ZMod 2) * marker S j ≠ 0) :
    ∃ i, i ∉ S ∧ v i ≠ 0 ∧ ∀ j, j ≠ i → v j ≠ 0 → j ∈ S := by
  rcases h with rfl | ⟨i,rfl⟩ | ⟨i,k,diff,rfl⟩
  · simp at ne
  · rw [eval_unit] at ne
    refine ⟨i.1,by simpa [marker] using ne,by simp [unit,act]; split <;> decide,?_⟩
    exact fun j hj nz ↦ (nz (by simp [unit,hj])).elim
  simp only [Pi.add_apply,Int.cast_add,add_mul,sum_add_distrib,eval_unit] at ne
  by_cases hi : i.1 ∈ S
  · have hk : k.1 ∉ S := fun hk ↦ ne (by simp [marker,hi,hk])
    refine ⟨k.1,hk,by simp [unit,act,diff.symm]; split <;> decide,fun j hj nz ↦ ?_⟩
    by_cases eq : j = i.1
    · exact eq ▸ hi
    exact (nz (by simp [unit,eq,hj])).elim
  have hk : k.1 ∈ S := by
    by_contra hk
    exact ne (by simp [marker,hi,hk]; decide)
  refine ⟨i.1,hi,by simp [unit,act,diff]; split <;> decide,fun j hj nz ↦ ?_⟩
  by_cases eq : j = k.1
  · exact eq ▸ hk
  exact (nz (by simp [unit,eq,hj])).elim

theorem criterion : Criterion := by
  intro n m A simple
  constructor
  · intro h x hx
    obtain ⟨left,_⟩ := inverse A simple h
    have eq := congrArg (fun M : Matrix (Fin m) (Fin m) ℤ ↦
      M.map (Int.castRingHom (ZMod 2))) left
    simp only [Matrix.map_mul,Matrix.map_one _ (map_zero _) (map_one _)] at eq
    rw [← one_mulVec x,← eq,← mulVec_mulVec,hx,mulVec_zero]
  intro zero S h
  by_contra! bad
  have killed : A.map (Int.castRingHom (ZMod 2)) *ᵥ marker S = 0 := by
    funext e
    by_contra ne
    obtain ⟨i,hi⟩ := detects S (A e) (simple e) ne
    exact bad i e hi
  have eq := zero _ killed
  exact h (eq_univ_of_forall fun i ↦ by simpa [marker] using congrFun eq i)

end GroupOptimization.GeneralDeltaIP.Gain.Reading
