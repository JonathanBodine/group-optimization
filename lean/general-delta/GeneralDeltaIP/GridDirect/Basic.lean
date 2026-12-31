import GeneralDeltaChallenges.GridSelection
import GeneralDeltaIP.GridBundle.Whole
import GeneralDeltaIP.GridShorten.Results

/-! # Pinning a subfamily of strands

Whole strands outside the pinned family survive unchanged. If each
strand is itself a dependency, it is a circuit even after pinning
all the other strands. Comparing ranks gives skewness.
-/

namespace GroupOptimization.GeneralDeltaIP.Grid

open Relations Mark Block
open scoped Classical

variable {E : Type} [Fintype E] {U : Space E} {P Q : Set (Set E)} {C : Set E}

theorem Direct.subset (dir : Direct U P) (sub : Q ⊆ P) : Direct U Q := by
  refine ⟨dir.toPieces.subset sub,fun C c ↦ dir.circuit C (sub c),?_⟩
  intro C c
  have incl : ⋃₀ (Q \ {C}) ⊆ ⋃₀ (P \ {C}) :=
    Set.sUnion_mono (fun _ m ↦ ⟨sub m.1,m.2⟩)
  exact Nat.eq_zero_of_le_zero ((overlap_mono U Set.Subset.rfl incl).trans_eq
    (dir.skew C (sub c)))

theorem Direct.bundle (dir : Direct U P) : Bundle U P := by
  refine ⟨dir.toPieces,?_,?_⟩
  · intro S sub dep C c
    exact circuit_part circuitSupport (dir.circuit C c) (isolate circuitSupport sub dep dir.skew c)
  intro C c D d ne
  exact (dir.circuit C c).dependency.add (dir.circuit D d).dependency (dir.apart C c D d ne)

namespace Reserve

omit [Fintype E] in
theorem avoid (p : Pieces P) (sub : Q ⊆ P) (c : C ∈ P \ Q) :
    C \ (⋃₀ Q) = C := by
  have inc : Q ⊆ P \ {C} := by
    intro D d
    exact ⟨sub d,fun eq ↦ c.2 ((show D = C from eq) ▸ d)⟩
  have dis := (p.rest c.1).mono_right (Set.sUnion_mono inc)
  exact Set.Subset.antisymm Set.sdiff_subset fun _ h ↦ ⟨h,Set.disjoint_left.mp dis h⟩

theorem pin (h : Bundle U P) (sub : Q ⊆ P) : Bundle (center U (⋃₀ Q)) (P \ Q) := by
  apply (pinBundle U P (⋃₀ Q) h (Set.sUnion_mono sub)).1.subset
  intro C c
  have eq := avoid h.toPieces sub c
  obtain ⟨i,hi⟩ := h.nonempty C c.1
  exact ⟨C,⟨c.1,fun le ↦ (eq.symm.subset hi).2 (le hi)⟩,eq⟩

theorem strand (h : Bundle U P) (c : C ∈ P) (dep : Dep U C) : Circuit U C := by
  obtain ⟨S,sub,circ⟩ := dep.exists_circuit (h.nonempty C c)
  have whole := h.whole S (sub.trans (Set.subset_sUnion_of_mem c)) circ.dependency C c
  have eq : S = C := Set.Subset.antisymm sub (whole.resolve_left fun empty ↦ by
    obtain ⟨i,hi⟩ := circ.nonempty
    exact empty.subset ⟨hi,sub hi⟩)
  exact eq ▸ circ

theorem direct (h : Bundle U P) (all : ∀ C ∈ P, Dep U C) : Direct U P := by
  refine ⟨h.toPieces,fun C c ↦ strand h c (all C c),?_⟩
  intro C c
  let Q := P \ {C}
  have out : C ∈ P \ Q := ⟨c,fun bad ↦ bad.2 rfl⟩
  have sub : Q ⊆ P := Set.sdiff_subset
  have dep := (all C c).pin (⋃₀ Q)
  rw [avoid h.toPieces sub out] at dep
  have old := (strand h c (all C c)).card_eq
  have new := (strand (pin h sub) out dep).card_eq
  apply (overlap_zero_iff U C (⋃₀ Q)).mpr
  rw [← Outside.pin_rank]
  omega

end Reserve

end GroupOptimization.GeneralDeltaIP.Grid
