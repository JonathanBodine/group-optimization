import GeneralDeltaIP.PathCubeReal.Results
import GeneralDeltaIP.PathClassNames.Results
import GeneralDeltaIP.PathClassVote.Results
import GeneralDeltaIP.PathClassSeparate.Results
import GeneralDeltaIP.PathClassTable.Results

/-! # The correct table preserves every required difference -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.PathClass

open Finset Matrix Module Function
open GroupSFM GroupSFM.Machine GroupConstrainedIP PathCube PathTest BinaryCode PathPlacement
open scoped Classical

variable {r n s t h : ℕ} {F Y : Matrix (Fin r) (Fin n) (ZMod 2)}
    {R : Matrix (Fin s) (Fin n) (ZMod 2)} {B : Finset (Fin r)} {E : Finset (Fin n)}
    {X : Finset (Bits r)} {a c : Fin n → Bits r}

theorem separate : Separate := separate_of oneClass

theorem shifted (F : Matrix (Fin r) (Fin n) (ZMod 2))
    (R : Matrix (Fin s) (Fin n) (ZMod 2)) (D : Matrix (Fin r) (Fin s) (ZMod 2)) :
    sameShift F (F + D * R) R := by
  intro j l eq
  funext i
  change F i j - (F i j + D i ⬝ᵥ R.col j) = F i l - (F i l + D i ⬝ᵥ R.col l)
  rw [eq]
  abel

theorem placement : Placement := by
  rintro r n s t F R st ⟨D,path⟩
  let Y := F + D * R
  have shift : sameShift F Y R := shifted F R D
  obtain ⟨B,E,small,few,fixes⟩ := separate F Y R st path shift
  obtain ⟨X,shape,links⟩ := (realization Y).mp path
  obtain ⟨a,c,name,named⟩ := names shape Y links B small
  obtain ⟨T,tags⟩ := tableExists F Y R st shift B small shape named
  obtain ⟨f,loc⟩ := located shape B name
  let P := plan t F R B T
  let M := data t F R B E T
  have indep (j) : j ∈ P.inner ↔ keep B (a j) = keep B (c j) := by
    simp [P,plan,tags,tag]
  have col (j) (hj : j ∉ P.inner) : M.col j = F.col j := by
    have neq : T (key t F R B j) ≠ none := by simpa [P,plan] using hj
    funext i
    simp [M,data,neq]
  have apart (j) (hj : j ∉ P.inner) :
      P.left (P.group j) = name (keep B (a j)) ∧
      P.right (P.group j) = name (keep B (c j)) := by
    have neq := mt (indep j).mpr hj
    simp [P,plan,tags,tag,neq]
  have edge (j) : c j - a j = Y.col j := (named.1 j).2.2.1
  have first (j) := (named.1 j).1
  have last (j) := (named.1 j).2.1
  refine ⟨B,E,T,small,few,X,a,c,f,shape,first,last,?_,?_,?_⟩
  · intro j hj
    have same := (indep j).mp hj
    have zero : keep B (Y.col j) = 0 := by rw [← edge,keep_sub,same,sub_self]
    have eq : M.col j = Y.col j := by
      rw [← fixes j zero]
      funext i
      simp [M,data,tags,tag,same]
    change c j - a j = M.col j ∧ ∃ e, supported (Part f e) (M.col j)
    rw [eq,← edge]
    exact ⟨rfl,_,loc _ (first j) _ (last j) same⟩
  · intro j hj
    change P.left (P.group j) ≠ P.right (P.group j)
    rw [(apart j hj).1,(apart j hj).2]
    exact fun eq ↦ hj ((indep j).mpr (named.2 (mem_image_of_mem _ (first j))
      (mem_image_of_mem _ (last j)) eq))
  intro j l h
  obtain ⟨hj,hl,same⟩ : j ∉ P.inner ∧ l ∉ P.inner ∧ P.group j = P.group l := h
  have src : keep B (a l) = keep B (a j) := by
    apply named.2 (mem_image_of_mem _ (first l)) (mem_image_of_mem _ (first j))
    rw [← (apart l hl).1,← (apart j hj).1,same]
  have dst : keep B (c l) = keep B (c j) := by
    apply named.2 (mem_image_of_mem _ (last l)) (mem_image_of_mem _ (last j))
    rw [← (apart l hl).2,← (apart j hj).2,same]
  have ca := loc _ (first l) _ (first j) src
  have cc := loc _ (last l) _ (last j) dst
  rw [src,← (apart j hj).1] at ca
  rw [dst,← (apart j hj).2] at cc
  refine ⟨ca,cc,?_⟩
  have hue : color t R j = color t R l := congrArg Prod.fst ((number t).injective same)
  have read : R.col j = R.col l := by
    funext i
    simpa [color,pad,i.isLt] using congrFun hue (i.castLE st)
  change _ = M.col j - M.col l
  rw [edge,edge,col j hj,col l hl]
  have eq := shift j l read
  calc
    Y.col j - Y.col l = F.col j - (F.col j - Y.col j) - Y.col l := by abel
    _ = _ := by rw [eq]; abel

end GroupOptimization.GeneralDeltaIP.PathClass
