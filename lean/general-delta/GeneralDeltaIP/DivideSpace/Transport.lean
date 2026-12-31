import GeneralDeltaChallenges.Subdivide
import GeneralDeltaIP.WireOrientation.Core

/-!
# The linear map summing two copies of a column

The representation only needs a right inverse on non-core readings.
Any remainder belongs to the regular coordinates by subtraction.
-/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Gain.DivideSpace

open Finset Matrix Module Cap
open scoped Classical

variable {V : Type} {N h d A l : ℕ} {D : Wiring V N}
  {B : Finset (Fin N)} {T : Matrix (Fin h) (Fin N) ℤ} {p : V → ℝ} {x : Fin N → ℝ}
variable {U : Type} {i : Fin N} {E : Wiring U (N+1)}

def copy (i : Fin N) : Fin (N+1) → Fin N := Fin.cons i id

@[simp] theorem copy_head (i : Fin N) : copy i 0 = i := rfl

@[simp] theorem copy_tail (i j : Fin N) : copy i j.succ = j := by simp [copy]

theorem onto (i : Fin N) : Function.Surjective (copy i) :=
  fun j ↦ ⟨j.succ,copy_tail ..⟩

def core (B : Finset (Fin N)) (i : Fin N) := univ.filter fun j ↦ copy i j ∈ B

@[simp] theorem mem_core (j : Fin (N+1)) : j ∈ core B i ↔ copy i j ∈ B := by
  simp [core]

def merge (i : Fin N) (x : Fin (N+1) → ℝ) (j : Fin N) : ℝ :=
  (if j = i then x 0 else 0) + x j.succ

theorem equations (T : Matrix (Fin h) (Fin N) ℤ) (i : Fin N) (x : Fin (N+1) → ℝ) :
    realMatrix (T.submatrix id (copy i)) *ᵥ x =
      realMatrix T *ᵥ merge i x := by
  funext t
  simp only [realMatrix,mulVec,dotProduct,map_apply,submatrix_apply,id_eq,Fin.sum_univ_succ,
    copy_head,copy_tail,merge,mul_add,Finset.sum_add_distrib,mul_ite,mul_zero]
  simp

theorem transport (rep : D.Represents T B) (i : Fin N) (empty : E.Core (core B i))
    (sum : ∀ z, E.Odd z → ∃ p, D.Odd p ∧ merge i (E.read z) = D.read p)
    (lift : ∀ (x : Fin (N+1) → ℝ) p, D.Odd p →
      (∀ j, j ∉ B → merge i x j = D.read p j) →
      ∃ z, E.Odd z ∧ ∀ j, j ∉ core B i → x j = E.read z j) :
    E.Represents (T.submatrix id (copy i)) (core B i) := by
  have ker (z) (hz : E.Odd z) :
      realMatrix (T.submatrix id (copy i)) *ᵥ E.read z = 0 := by
    obtain ⟨p,odd,eq⟩ := sum z hz
    rw [equations,eq]
    exact (rep.2.2 _).mpr ⟨0,p,by simp [On],mulVec_zero _,odd,(zero_add _).symm⟩
  refine ⟨empty,core_copy_regular rep.2.1 (copy i) (onto _),?_⟩
  intro x
  constructor
  · intro tx
    obtain ⟨u,p,supp,_,hp,eq⟩ := (rep.2.2 _).mp ((equations _ _ _).symm.trans tx)
    obtain ⟨z,odd,out⟩ := lift x p hp fun j hj ↦ by rw [eq,Pi.add_apply,supp j hj,zero_add]
    exact ⟨x - E.read z,z,fun j hj ↦ sub_eq_zero.mpr (out j hj),
      by rw [mulVec_sub,tx,ker z odd,sub_zero],odd,(sub_add_cancel ..).symm⟩
  rintro ⟨u,p,_,ut,odd,rfl⟩
  rw [mulVec_add,ut,ker p odd,zero_add]

end GroupOptimization.GeneralDeltaIP.Gain.DivideSpace
