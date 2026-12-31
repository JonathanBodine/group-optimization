import GeneralDeltaChallenges.TablePieces
import GeneralDeltaIP.MarkOrder.Results

/-! # Independent projections in an interval of equal-order cuts -/

namespace GroupOptimization.GeneralDeltaIP.TableCut

open Binary Relations Mark Block
open scoped Classical

/-- Equality of the cut orders forces rank submodularity to be tight
on both shores, since its two nonnegative slacks sum to zero. -/
private theorem exact_rank {E : Type} [Fintype E] (U : Space E) (X Y : Set E) (m : ℕ)
    (hx : cutOrder U X = m) (hy : cutOrder U Y = m)
    (hu : cutOrder U (X ∪ Y) = m) (hi : cutOrder U (X ∩ Y) = m) :
    rk U X + rk U Y = rk U (X ∪ Y) + rk U (X ∩ Y) := by
  have := finrank_project_submodular U X Y
  have opp := finrank_project_submodular U Xᶜ Yᶜ
  rw [← Set.compl_inter,← Set.compl_union] at opp
  have := cutOrder_add_finrank U X
  have := cutOrder_add_finrank U Y
  have := cutOrder_add_finrank U (X ∪ Y)
  have := cutOrder_add_finrank U (X ∩ Y)
  unfold rk
  omega

theorem intervals : Intervals := by
  intro E _ U A D R m sub inside base top left right
  have un : (A ∪ R) ∪ (D \ R) = D := by grind
  have both : (A ∪ R) ∩ (D \ R) = A := by grind
  have ranks := exact_rank U _ _ m left right (un.symm ▸ top) (by rw [both,base])
  rw [un,both] at ranks
  have a := Outside.pin_rank U A R
  have b := Outside.pin_rank U A ((D \ A) \ R)
  have c := Outside.pin_rank U A (D \ A)
  rw [Set.union_comm] at a
  rw [show (D \ A) \ R ∪ A = D \ R by grind] at b
  rw [show D \ A ∪ A = D by grind] at c
  omega

/-- When the two parts have additive rank, pinning the second does
not reduce the projection on the first. Lift there to retain the
prescribed values on the first part and zero out the second. -/
theorem parts {E : Type} [Fintype E] (U : Space E) (D R : Set E) (sub : R ⊆ D)
    (eq : rk U R + rk U (D \ R) = rk U D) (x : Relations.Bits E) (hx : x ∈ U) :
    ∃ y ∈ U, Set.EqOn (R.indicator x) y D := by
  have pin := Outside.pin_rank U (D \ R) R
  rw [show R ∪ (D \ R) = D by grind] at pin
  have same : project (center U (D \ R)) R = project U R :=
    Submodule.eq_of_le_of_finrank_eq (project_mono inf_le_left _)
      (Nat.add_right_cancel (pin.trans eq.symm))
  have mem : restrictCoords (ZMod 2) R x ∈ project (center U (D \ R)) R := by
    rw [same]
    exact mem_project.mpr ⟨x,hx,rfl⟩
  obtain ⟨y,⟨hy,hz⟩,read⟩ := mem_project.mp mem
  refine ⟨y,hy,?_⟩
  intro i hi
  by_cases hit : i ∈ R
  · rw [Set.indicator_of_mem hit]
    exact (congrFun read ⟨i,hit⟩).symm
  rw [Set.indicator_of_notMem hit]
  exact (congrFun (LinearMap.mem_ker.mp hz) ⟨i,hi,hit⟩).symm

end GroupOptimization.GeneralDeltaIP.TableCut
