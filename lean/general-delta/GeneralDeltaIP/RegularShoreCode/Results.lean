import GeneralDeltaChallenges.RegularShoreCode
import GeneralDeltaIP.RegularDisplay.Results
import GeneralDeltaIP.RegularShore.Results
import GeneralDeltaIP.BinaryAlgebra.Results
import GroupOptimization.Minimization.BatchProgram

/-! # Square binary presentations for shores and sums -/

namespace GroupOptimization.GeneralDeltaIP.RecoverRegular

open Finset Matrix GroupSFM GroupSFM.Machine BinaryCode Binary
open scoped Classical

variable {n : ℕ}

private theorem spaceUp (B : Mat n) (S : Finset (Fin n)) :
    space (up B S) = upper (space B) S := by
  let f : (Fin n → ZMod 2) →ₗ[ZMod 2] (Fin n → ZMod 2) :=
    { toFun := PathCube.keep S
      map_add' := by
        intro x y
        funext i
        by_cases hi : i ∈ S <;> simp [PathCube.keep,hi]
      map_smul' := by
        intro a x
        funext i
        by_cases hi : i ∈ S <;> simp [PathCube.keep,hi] }
  have rows : (up B S).row = f ∘ B.row := by
    funext i j
    change (if i ∈ (univ : Finset (Fin n)) ∧ j ∈ S then B i j else 0) =
      if j ∈ S then B i j else 0
    simp
  have eq : upper (space B) S = (space B).map f := by
    ext x
    rw [mem_upper,Submodule.mem_map]
    exact exists_congr fun y ↦ and_congr_right fun _ ↦ eq_comm
  rw [eq,space,space,Submodule.map_span,rows,Set.range_comp]

private theorem keep_dot (S : Finset (Fin n)) (x y : Fin n → ZMod 2) :
    PathCube.keep S x ⬝ᵥ y = x ⬝ᵥ PathCube.keep S y := by
  apply sum_congr rfl
  intro i _
  by_cases hi : i ∈ S <;> simp [PathCube.keep,hi]

private theorem lowerDual (U : Space n) (S : Finset (Fin n)) :
    upper (Binary.dual (upper (Binary.dual U) S)) S = lower U S := by
  ext x
  rw [mem_upper,mem_lower]
  constructor
  · rintro ⟨y,hy,rfl⟩
    refine ⟨?_,fun i hi ↦ ite_eq_right hi⟩
    rw [← dual_dual U]
    exact mem_dual.mpr fun z hz ↦ (keep_dot S z y).symm.trans
      (mem_dual.mp hy _ (mem_upper.mpr ⟨z,hz,rfl⟩))
  rintro ⟨hx,zero⟩
  have kept : PathCube.keep S x = x := by
    funext i
    by_cases hi : i ∈ S
    · exact ite_eq_left hi
    exact (ite_eq_right hi).trans (zero i hi).symm
  refine ⟨x,mem_dual.mpr ?_,kept.symm⟩
  intro y hy
  obtain ⟨z,hz,rfl⟩ := mem_upper.mp hy
  rw [keep_dot,kept,dotProduct_comm]
  exact mem_dual.mp hz x hx

theorem shoreMatrices : ShoreMatrices := by
  intro n B S
  refine ⟨spaceUp B S,?_⟩
  rw [down,spaceUp,BinaryCode.dual,spaceUp,BinaryCode.dual,lowerDual]

theorem combine_ok : Combine := by
  intro n B C
  have eq : Set.range (Fin.append B.row C.row) = Set.range B.row ∪ Set.range C.row := by
    ext x
    constructor
    · rintro ⟨j,rfl⟩
      cases j using Fin.addCases with
      | left j => exact Or.inl ⟨j,(Fin.append_left ..).symm⟩
      | right j => exact Or.inr ⟨j,(Fin.append_right ..).symm⟩
    rintro (⟨j,rfl⟩|⟨j,rfl⟩)
    · exact ⟨j.castAdd n,Fin.append_left ..⟩
    exact ⟨j.natAdd n,Fin.append_right ..⟩
  rw [combine,(sweep _).2]
  change Submodule.span (ZMod 2) (Set.range (Fin.append B.row C.row)) = _
  rw [eq,Submodule.span_union]
  rfl

theorem shoreCode : ShoreCode := by
  intro Ω E n B S mat mask
  have all : SP E (fun i ↦ .mask (univ : Finset (Fin (n i)))) :=
    mat.len.mask fun F _ _ ↦ (Run.yes F).congr fun _ ↦ by simp
  have first := (rectCode (dualCode mat.len mat) all mask).1
  exact ⟨(rectCode mat all mask).1,(rectCode (dualCode mat.len first) all mask).1⟩

theorem combineCode : CombineCode := by
  intro Ω E n B C left right
  have both : SP E (fun i ↦ matrix (Matrix.of (Fin.append (B i).row (C i).row))) :=
    Run.concat (U := fun i ↦ Fin (n i) → ZMod 2) (encode := fun _ ↦ BinaryCode.vector)
      (x := fun i ↦ (B i).row) (y := fun i ↦ (C i).row) left right
  exact tableCode left.len both

end GroupOptimization.GeneralDeltaIP.RecoverRegular
