import GeneralDeltaChallenges.PathTwig
import GeneralDeltaIP.PathCubeSize.Results
import GeneralDeltaIP.PathCubeFiber.Results
import GeneralDeltaIP.PathCubePair.Results
import GeneralDeltaIP.PathAttach.Results

/-! # The attachment point forced by two links differing by one bit -/

namespace GroupOptimization.GeneralDeltaIP.PathCube

open Finset

theorem common : Common := by
  intro r S B X shape sub i hi off u hu v hv edge z supp linkZ linkI
  by_cases zero : z = 0
  · rw [zero,add_zero]
    exact mem_image_of_mem _ hu
  obtain ⟨x,hx,y,hy,xy⟩ := linkZ
  obtain ⟨a,ha,b,hb,ab⟩ := linkI
  have unit : keep B (oneBit i) = 0 := by
    rw [← keep_zero B,keep_congr]
    intro j hj
    have ne : j ≠ i := fun eq ↦ off (eq ▸ hj)
    simp [oneBit,ne]
  have uv : keep B u = keep B v := by
    rw [eq_comm,← sub_eq_zero,← keep_sub,edge,unit]
  have diff : u i ≠ v i := by
    intro eq
    have e := congrFun edge i
    simp [oneBit,eq] at e
  have read : keep B y - keep B x = z := by rw [← keep_sub,xy,keep_self supp]
  have read' : keep B b - keep B a = z := by
    rw [← keep_sub,ab,keep_add,keep_self supp,unit,add_zero]
  have nonzero : keep B x ≠ keep B y := by
    intro eq
    exact zero (by rw [← read,eq,sub_self])
  have same : x i = y i := by
    apply Eq.symm
    apply sub_eq_zero.mp
    exact (congrFun xy i).trans (supp i off)
  have changeBit : a i ≠ b i := by
    intro eq
    have e := congrFun ab i
    simp [oneBit,eq,supp i off] at e
  have aligned {p q : Bits r} (hp : p ∈ X) (hq : q ∈ X) (ne : p i ≠ q i)
      (left : keep B x = keep B p) (right : keep B y = keep B q) :
      keep B u + z ∈ projects X B := by
    by_cases hit : x i = p i
    · have other : y i ≠ q i := fun e ↦ ne (hit.symm.trans (same.trans e))
      have pos := singleFiber shape B i hi off u hu v hv y hy q hq diff uv other right
      have rev : keep B x - keep B y = z := by rw [← neg_sub,read,minus]
      rw [pos,← rev,add_sub_cancel]
      exact mem_image_of_mem _ hx
    have pos := singleFiber shape B i hi off u hu v hv x hx p hp diff uv hit left
    rw [pos,← read,add_sub_cancel]
    exact mem_image_of_mem _ hy
  rcases uniquePair (project shape B sub) _ (mem_image_of_mem _ hx) _ (mem_image_of_mem _ hy)
      _ (mem_image_of_mem _ ha) _ (mem_image_of_mem _ hb) (read.trans read'.symm) nonzero with
      ⟨left,right⟩ | ⟨left,right⟩
  · exact aligned ha hb changeBit left right
  exact aligned hb ha changeBit.symm left right

end GroupOptimization.GeneralDeltaIP.PathCube
