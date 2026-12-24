import TrimodularIP.Positive.Local
import TrimodularIP.Structure.Extreme

/-! # The singleton exception in the six-set step of Lemma 10.3

A local test of the inference from single-row certificates for all pairs.
There is no claim here about the preceding choice of face by deletion, a
height-one vertex, or a divergent packing. The proof in Positive.Group uses
the six-set argument only when a height-three ray is present.
-/

set_option autoImplicit false
noncomputable section

namespace GroupOptimization.TrimodularIP.Issues.SingletonCover

open Circuits Matrix Sites GroupOptimization.TrimodularIP.Positive Finset Function
open scoped Classical

def D : Matrix (Fin 4) (Fin 3) ℤ :=
  !![1,0,0; 0,1,0; 0,0,1; 1,1,1]

def F : Matrix (Fin 4) (Fin 3) ℝ :=
  !![1/3,-2/3,-2/3; -2/3,1/3,-2/3; -2/3,-2/3,1/3; 1/3,1/3,1/3]

def m : Fin 4 → ℤ := ![1,1,1,0]

/-- Three times the stacked matrix. -/
def B : Matrix (Fin 4 ⊕ Fin 4) (Fin 3) ℤ :=
  (3 • D).fromRows !![1,-2,-2; -2,1,-2; -2,-2,1; 1,1,1]

theorem scaled : realMat B = (3:ℝ) • stacked D F := by
  ext i j
  rcases i with i|i <;> fin_cases i <;> fin_cases j <;>
    norm_num [realMat,B,D,F,stacked]

set_option maxHeartbeats 3000000 in
/-- Check the integer determinant polynomial for all 512 ordered row triples. -/
theorem bound : ∀ a b c : Fin 4 ⊕ Fin 4,
    |B a 0 * B b 1 * B c 2 - B a 0 * B b 2 * B c 1 -
      B a 1 * B b 0 * B c 2 + B a 1 * B b 2 * B c 0 +
      B a 2 * B b 0 * B c 1 - B a 2 * B b 1 * B c 0| ≤ 27 := by
  decide +kernel

theorem ident (j k : Fin 3) : realMat D j.castSucc k = if j = k then 1 else 0 := by
  fin_cases j <;> fin_cases k <;> norm_num [D,realMat,Fin.castSucc]

theorem minors : SquareMinorBound (stacked D F) 1 := by
  refine FullMinorBound.complete ?_ zero_le_one (fun j ↦ ⟨.inl j.castSucc,ident j⟩)
  intro f
  have h : |(B.submatrix f id).det| ≤ 27 := by
    rw [det_fin_three]
    simp only [submatrix_apply,id_eq]
    convert bound (f 0) (f 1) (f 2) using 2
  have h' : |((realMat B).submatrix f id).det| ≤ 27 := by
    rw [← cast_orderedDet]
    exact_mod_cast h
  rw [scaled] at h'
  change |((3:ℝ) • (stacked D F).submatrix f id).det| ≤ 27 at h'
  rw [det_smul,abs_mul] at h'
  norm_num at h'
  linarith

theorem coordinate (x : Fin 3 → ℝ) (j : Fin 3) : (realMat D *ᵥ x) j.castSucc = x j := by
  simp [mulVec,dotProduct,ident]

theorem rows : MassRows D F (fun _ ↦ 1) := by
  refine ⟨inferInstance,fun j ↦ ⟨j.castSucc,fun y ↦ coordinate y j⟩,
    minors,?_,⟨0,by norm_num⟩⟩
  intro i j
  refine ⟨if i.val = j.val ∨ i = 3 then 0 else -1,?_⟩
  fin_cases i <;> fin_cases j <;> norm_num [F]

theorem cone (x : Fin 3 → ℝ) : 0 ≤ realMat D *ᵥ x ↔ 0 ≤ x := by
  constructor
  · intro h j
    exact (coordinate x j) ▸ (show 0 ≤ (realMat D *ᵥ x) j.castSucc from h _)
  intro h i
  change 0 ≤ _ ⬝ᵥ x
  unfold dotProduct
  apply sum_nonneg
  intro j _
  refine mul_nonneg ?_ (h j)
  fin_cases i <;> fin_cases j <;> norm_num [D,realMat]

theorem ray (j : Fin 3) : PositionRay D (Pi.single j 1) := by
  apply (positionRay_iff rows.rounding).mpr
  refine ⟨fun h ↦ by simpa using congrFun h j, Nat.eq_one_of_dvd_one ?_, (cone _).mpr ?_, ?_⟩
  · simpa using (Finset.gcd_dvd (f := fun k ↦ ((Pi.single j 1 : Fin 3 → ℤ) k).natAbs) (mem_univ j))
  · intro i
    simp [Pi.single_apply]; split <;> norm_num
  intro x y hx hy he
  rw [cone] at hx hy
  refine ⟨x j,hx j,?_⟩
  funext i
  by_cases e : i = j
  · simp [e]
  have h := congrFun he i
  simp [e] at h ⊢
  linarith [show 0 ≤ x i from hx i,show 0 ≤ y i from hy i]

theorem h1 : Local D F (fun _ ↦ 1) 3 Set.univ {3} := by
  refine ⟨rows,?_,?_⟩
  · intro i hi
    obtain rfl := mem_singleton.mp hi
    refine ⟨_,ray 0,Set.subset_univ _,?_⟩
    intro k hk
    obtain rfl := mem_singleton.mp hk
    norm_num [realMat,D,mulVec,dotProduct,Fin.sum_univ_succ,realVec_apply,Pi.single_apply]
  intro x _
  norm_num [gain,sumAt,mulVec,dotProduct,Fin.sum_univ_succ,realMat,D,F]
  ring

theorem triple : Triple D F 3 Set.univ m := by
  refine ⟨?_,?_,?_⟩
  · intro i
    fin_cases i <;> norm_num [m]
  · norm_num [m,Fin.sum_univ_succ]
  intro x _ _
  apply le_of_eq
  norm_num [phi,gain,mulVec,dotProduct,Fin.sum_univ_succ,realVec_apply,m,F]
  ring

theorem noTwo : NoTwo D Set.univ {3} := by
  intro q hq _
  rw [sumAt,sum_singleton,← realVec_mulVec,realVec_apply]
  rcases hq.binary rows.tu 3 with e|e <;> norm_num [e]

/-- The equal mixture has site value one and all centered readings at most one third. -/
theorem unhit : ¬ Hit D F Set.univ {3} {3} := by
  rintro ⟨_,i,hi⟩
  have h := hi (fun _ ↦ 1/3) (Set.subset_univ _) ((cone _).mpr (fun _ ↦ by norm_num))
  fin_cases i <;> norm_num [sumAt,realMat,D,F,mulVec,dotProduct,Fin.sum_univ_succ] at h

theorem counterexample :
    Local D F (fun _ ↦ 1) 3 Set.univ {3} ∧ Triple D F 3 Set.univ m ∧
    NoTwo D Set.univ {3} ∧
    (∀ i ∈ ({3} : Finset (Fin 4)), ∀ k ∈ ({3} : Finset (Fin 4)), i ≠ k →
      Single D F Set.univ {3} i k) ∧ ¬ Hit D F Set.univ {3} {3} :=
  ⟨h1,triple,noTwo,fun _ hi _ hk hn ↦ (hn ((mem_singleton.mp hi).trans
    (mem_singleton.mp hk).symm)).elim,unhit⟩

end GroupOptimization.TrimodularIP.Issues.SingletonCover
