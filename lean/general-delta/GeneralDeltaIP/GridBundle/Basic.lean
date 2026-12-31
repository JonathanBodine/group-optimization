import GeneralDeltaChallenges.GridBundle
import GeneralDeltaIP.GridOrdered.Basic

/-! # Disjoint families and the individual cost of a block -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Grid

open Finset Matrix Module Binary Function Relations Mark Block
open scoped Classical

variable {E : Type} {U : Space E} {A B S C D : Set E} {P Q : Set (Set E)}

theorem Pieces.subset (p : Pieces P) (sub : Q ⊆ P) : Pieces Q :=
  ⟨fun C c ↦ p.nonempty C (sub c),fun C c D d ↦ p.apart C (sub c) D (sub d)⟩

theorem Pieces.rest (p : Pieces P) (c : C ∈ P) : Disjoint C (⋃₀ (P \ {C})) := by
  refine Set.disjoint_left.mpr ?_
  rintro x xc ⟨D,⟨d,ne⟩,xd⟩
  exact Set.disjoint_left.mp (p.apart D d C c ne) xd xc

theorem Pieces.without (p : Pieces P) (c : C ∈ P) :
    ⋃₀ (P \ {C}) = (⋃₀ P) \ C := by
  refine Set.Subset.antisymm ?_ ?_
  · intro x hx
    exact ⟨Set.sUnion_mono Set.sdiff_subset hx,fun hc ↦ Set.disjoint_left.mp (p.rest c) hc hx⟩
  · rintro x ⟨⟨D,d,xd⟩,out⟩
    exact ⟨D,⟨d,fun eq ↦ out ((show D = C from eq) ▸ xd)⟩,xd⟩

variable [Fintype E]

theorem Bundle.subset (h : Bundle U P) (sub : Q ⊆ P) : Bundle U Q :=
  ⟨h.toPieces.subset sub,fun _ a d _ c ↦ h.whole _ (a.trans (Set.sUnion_mono sub)) d _ (sub c),
    fun _ c _ d ↦ h.pair _ (sub c) _ (sub d)⟩

theorem Blocks.one (h : Blocks U A P) (c : C ∈ P) : overlap U A C ≤ 1 :=
  (overlap_mono U Set.Subset.rfl (Set.subset_sUnion_of_mem c)).trans h.price

theorem Blocks.zero (h : Blocks U A P) (c : C ∈ P) (z : overlap U A C = 0) :
    Circuit U C := by
  have rank (S : Set E) (s : S ⊆ C) : rk (center U A) S = rk U S := by
    have l := Nat.eq_zero_of_le_zero ((overlap_mono U Set.Subset.rfl s).trans_eq z)
    have r := Outside.pin_rank U A S
    rw [Set.union_comm,(overlap_zero_iff _ _ _).mp l] at r
    omega
  have circ := h.circuit C c
  refine ⟨by rw [← rank C Set.Subset.rfl]; exact circ.dep,fun S s ↦ ?_⟩
  rw [← rank S s.1]
  exact circ.minimal S s

end GroupOptimization.GeneralDeltaIP.Grid
