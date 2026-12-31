import GeneralDeltaChallenges.TablePieces
import GeneralDeltaIP.Descent.Basic

/-! # The cost of isolating the middle of two nested cuts -/

namespace GroupOptimization.GeneralDeltaIP.TableCut

open Binary Module Relations
open scoped Classical

variable {E : Type} {A D : Set E}

theorem project_separate (U : Space E) (sub : A ⊆ D) :
    project (separate U D) A = project U A := by
  apply le_antisymm _ (project_mono (le_cutSum_project U D) A)
  rintro _ ⟨x,hx,rfl⟩
  obtain ⟨y,hy,eq⟩ := mem_project.mp (mem_cutSum.mp hx).1
  exact ⟨y,hy,funext fun i ↦ congrFun eq ⟨i,sub i.property⟩⟩

variable [Fintype E]

theorem separate_order (U : Space E) (sub : A ⊆ D) :
    cutOrder (separate U D) A ≤ cutOrder U A := by
  have sec := Submodule.finrank_mono
    (sectionSpace_mono (show U ≤ separate U D from le_cutSum_project U D) A)
  have old := cutOrder_add_finrank_sectionSpace U A
  have new := cutOrder_add_finrank_sectionSpace (separate U D) A
  rw [project_separate U sub] at new
  omega

theorem separate_distance (U : Space E) (D : Set E) :
    distance U (separate U D) = cutOrder U D := by
  rw [separate,distance_of_le (le_cutSum_project U D),finrank_cutSum,cutOrder]

/-- Isolating a shore preserves total rank. Both spaces contain the
sum of the two supported sections. -/
theorem isolate_distance (U : Space E) (A : Set E) :
    distance U (isolate U A) ≤ cutOrder U A := by
  have sub : cutSum A (sectionSpace U A) (sectionSpace U Aᶜ) ≤ U ⊓ isolate U A := by
    refine le_inf (cutSum_sectionSpace_le U A) ?_
    intro x hx
    obtain ⟨left,right⟩ := mem_cutSum.mp hx
    exact mem_cutSum.mpr ⟨sectionSpace_le_project U A left,right⟩
  have common := Submodule.finrank_mono sub
  rw [finrank_cutSum] at common
  have gap := cutOrder_add_finrank_sectionSpace U A
  have total := finrank_sectionSpace_add_finrank_project U Aᶜ
  rw [compl_compl] at total
  have dim : finrank (ZMod 2) (isolate U A) = finrank (ZMod 2) U := by
    rw [isolate,finrank_cutSum,add_comm]
    exact total
  rw [distance,dim,max_self,Nat.sub_le_iff_le_add]
  linarith! only [common,gap,total]

theorem middleDistance : MiddleDistance := by
  intro E _ U A D sub
  rw [middle,add_comm]
  exact (distance_triangle U (separate U D) _).trans
    (Nat.add_le_add (separate_distance U D).le
      ((isolate_distance _ _).trans (separate_order U sub)))

end GroupOptimization.GeneralDeltaIP.TableCut
