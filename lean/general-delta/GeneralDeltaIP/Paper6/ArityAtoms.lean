import GeneralDeltaIP.Paper6.ArityBoard
import GeneralDeltaIP.Saturation.RankLoss
import GeneralDeltaIP.Saturation.Duality
import GeneralDeltaIP.Regularity.Lift

/-! # Lifting a binary elementary word without enlarging its support -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Paper.S6.Arity.Local

open Finset Matrix Module Binary Function Block
open Polyhedra Schur PortMinor PortSign Clique Relations
open scoped Classical

variable {h m n : ℕ} {B : Input h m n}

open Saturation

variable {E : Type} [Fintype E] {X : Space E} {L : Submodule ℚ (E → ℚ)}
  {x : Bits E}

theorem rank_on_elementary (e : Pair.Elementary X x) :
    finrank F (sectionSpace X (support x)) ≤ 1 := by
  have sub : center X (support x)ᶜ ≤ Submodule.span F {x} := by
    intro y hy
    by_cases zero : y = 0
    · rw [zero]; exact Submodule.zero_mem _
    obtain ⟨m,d⟩ := Pair.mem_onSet.mp hy
    have same := bits_equal (Set.Subset.antisymm d (e.2.2 y m zero d))
    exact Submodule.subset_span (show y ∈ ({x} : Set _) from same)
  rw [← center_dim]
  exact (Submodule.finrank_mono sub).trans (finrank_span_singleton e.2.1).le

theorem lift_elementary (small : Cap.AtMost L 1) (e : Pair.Elementary (modTwo L) x) :
    ∃ w : E → ℤ, (fun i ↦ (w i : F)) = x ∧ atom L (fun i ↦ (w i : ℚ)) := by
  let D := support x
  have eq := modTwo_sectionSpace_of_atMost_one small D
  have dim : finrank ℚ (sectionSpace L D) ≤ 1 := by
    rw [← finrank_modTwo,eq]
    exact rank_on_elementary e
  have onD : restrictCoords F D x ∈ modTwo (sectionSpace L D) := by
    rw [eq]
    exact mem_sectionSpace.mpr ⟨x,e.1,funext fun i ↦ not_not.mp i.property,rfl⟩
  obtain ⟨u,mem,vals⟩ := mem_modTwo.mp onD
  obtain ⟨v,hv,zero,agree⟩ := mem_sectionSpace.mp mem
  let w : E → ℤ := fun i ↦ if hi : i ∈ D then u ⟨i,hi⟩ else 0
  have matchV : (fun i ↦ (w i : ℚ)) = v := by
    funext i
    by_cases hi : i ∈ D
    · simpa [w,hi] using (congrFun agree ⟨i,hi⟩).symm
    simpa [w,hi] using (congrFun zero ⟨i,hi⟩).symm
  have matchX : (fun i ↦ (w i : F)) = x := by
    funext i
    by_cases hi : i ∈ D
    · simpa [w,hi] using congrFun vals ⟨i,hi⟩
    have xi : x i = 0 := not_not.mp hi
    simp [w,hi,xi]
  refine ⟨w,matchX,?_⟩
  rw [matchV]
  have nz : v ≠ 0 := by
    intro vanish
    rw [vanish] at matchV
    have all (i) : w i = 0 := by exact_mod_cast
      (show (w i : ℚ) = 0 from congrFun matchV i)
    exact e.2.1 (by rw [← matchX]; ext i; simp [all])
  let Z := L ⊓ LinearMap.ker (restrictCoords ℚ Dᶜ)
  have span : Submodule.span ℚ {v} = Z := by
    apply Submodule.eq_of_le_of_finrank_le
    · exact Submodule.span_le.mpr (Set.singleton_subset_iff.mpr ⟨hv,LinearMap.mem_ker.mpr zero⟩)
    rw [finrank_span_singleton nz]
    rwa [finrank_sectionSpace_eq_finrank_inf_ker] at dim
  refine ⟨hv,nz,fun y hy sub ↦ ?_⟩
  have memY : y ∈ Z := by
    refine ⟨hy,LinearMap.mem_ker.mpr (funext fun i ↦ ?_)⟩
    exact by_contra fun ne ↦ (sub ne) (congrFun zero i)
  rw [← span] at memY
  obtain ⟨c,eq⟩ := Submodule.mem_span_singleton.mp memY
  exact ⟨c,eq.symm⟩

end GroupOptimization.GeneralDeltaIP.Paper.S6.Arity.Local
