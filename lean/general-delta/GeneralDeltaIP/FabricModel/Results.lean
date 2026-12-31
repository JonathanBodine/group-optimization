import GeneralDeltaIP.FabricLocal.Results

/-! # Matching the two orientations to the original matrix -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Fabric

open Finset Matrix Module Function
open Binary Replication DisplayTree
open GroupConstrainedIP Assembly StarRefinement Packing
open PortChart (Bin Triple)
open scoped Classical

variable {n b k r : ℕ} {S : SignedTree n b k} {home : Fin n → Fin b} {u : Fin b} {j : Fin k}

theorem kernel_projection (S : SignedTree n b k) (h : S.Placement) (x : Fin n → Bin) :
    x ∈ copies (joined S true) (location h) ↔ BinaryProjection S x := by
  constructor
  · rintro ⟨w,hw,rfl⟩
    obtain ⟨node,eq⟩ := mem_joined.mp hw
    refine ⟨fun j ↦ endWord S (S.tree.parent j) j w,fun u ↦
      ⟨atNode S u w,(cycles_spec ..).mp (node u),?_,?_⟩⟩
    · intro a i ha
      exact congrArg w (location_eq h ha).symm
    intro j inc
    rcases inc with rfl|rfl
    · rfl
    exact (eq j).symm
  rintro ⟨t,ok⟩
  choose y mem pos trace using ok
  refine ⟨fun i ↦ y i.1 i.2,mem_joined.mpr ⟨fun u ↦ (cycles_spec ..).mpr (mem u),?_⟩,?_⟩
  · exact fun j ↦ (trace _ j (.inl rfl)).trans (trace _ j (.inr rfl)).symm
  exact funext fun a ↦ pos _ a _ ((h.inverse ..).mp (name_location h a))

theorem modelWordsOf (proj : ProjectDual) : ModelWords := by
  intro n b k r S A model
  have rep : shows S true (dual (Binary.rowSpace A)) := by
    intro h
    ext x
    rw [kernel_projection,model.2.2,Triangular.cycle_iff]
  refine ⟨rep,fun h ↦ ?_⟩
  exact (proj h true).symm.trans ((congrArg dual (rep h)).trans (dual_dual _))

end GroupOptimization.GeneralDeltaIP.Fabric
