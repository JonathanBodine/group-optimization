import GeneralDeltaChallenges.TablePieces
import GeneralDeltaIP.WingCost.Basic
import GeneralDeltaIP.Descent.Basic

/-! # Coordinates in a table split at nested cuts -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.TableCut

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Mark Block

variable {E I M J : Type} {U W : Space E} {P S T A B C D L R H Q : Set E} {k m n : ℕ}

theorem middleWords : MiddleWords := by
  intro E U A D sub x
  rw [middle,isolate,mem_cutSum,mem_project,mem_sectionSpace,compl_compl]
  constructor
  · rintro ⟨⟨y,hy,left⟩,z,hz,zero,right⟩
    obtain ⟨a,ha,ya⟩ := mem_project.mp (mem_cutSum.mp hy).1
    obtain ⟨c,hc,zc⟩ := mem_project.mp (mem_cutSum.mp hz).1
    obtain ⟨b,hb,zb⟩ := mem_project.mp (mem_cutSum.mp hz).2
    refine ⟨⟨a,ha,fun i h ↦ (congrFun left ⟨i,h⟩).symm.trans
        (congrFun ya ⟨i,sub h⟩).symm⟩,
      ⟨b,hb,fun i h ↦ (congrFun right ⟨i,fun ha ↦ h (sub ha)⟩).symm.trans
        (congrFun zb ⟨i,h⟩).symm⟩,
      c,Wing.mem_center_iff.mpr ⟨hc,fun i h ↦ (congrFun zc ⟨i,sub h⟩).trans
        (congrFun zero ⟨i,h⟩)⟩,fun i h ↦
        (congrFun right ⟨i,h.2⟩).symm.trans (congrFun zc ⟨i,h.1⟩).symm⟩
  rintro ⟨⟨a,ha,xa⟩,⟨b,hb,xb⟩,c,hc,xc⟩
  obtain ⟨cu,cz⟩ := Wing.mem_center_iff.mp hc
  refine ⟨⟨a,le_cutSum_project _ _ ha,funext fun i ↦ (xa i.property).symm⟩,
    D.piecewise c b,mem_cutSum.mpr ⟨mem_project.mpr ⟨c,cu,?_⟩,
      mem_project.mpr ⟨b,hb,?_⟩⟩,?_,?_⟩
  · exact funext fun i ↦ (Set.piecewise_eq_of_mem D c b i.property).symm
  · exact funext fun i ↦ (Set.piecewise_eq_of_notMem D c b i.property).symm
  · exact funext fun i ↦ (Set.piecewise_eq_of_mem D c b (sub i.property)).trans (cz i i.property)
  funext i
  change D.piecewise c b i.val = x i.val
  by_cases h : i.val ∈ D
  · rw [Set.piecewise_eq_of_mem _ _ _ h,xc ⟨h,i.property⟩]
  rw [Set.piecewise_eq_of_notMem _ _ _ h,xb h]

end GroupOptimization.GeneralDeltaIP.TableCut
