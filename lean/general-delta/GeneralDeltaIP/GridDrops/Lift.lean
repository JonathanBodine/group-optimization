import GeneralDeltaChallenges.GridLong
import GeneralDeltaIP.GridDepend.Results

/-! # Lifting a circuit of a contraction

Take a basis of the pinned labels. Adjoining that basis to the circuit
gives a dependent set, and removing any unpinned label leaves an
independent set. Thus every circuit in the extension is a lift.
-/

namespace GroupOptimization.GeneralDeltaIP.Grid

open Binary Relations Mark Block
open scoped Classical

variable {E : Type} [Fintype E] {U : Space E} {A C : Set E}

theorem Circuit.inside (h : Circuit U C) (zero : cutOrder U A = 0)
    (hit : (C ∩ A).Nonempty) : C ⊆ A := by
  by_contra miss
  have both : overlap U A Aᶜ = 0 := by
    apply (overlap_zero_iff U _ _).mpr
    have cut : cutOrder U A + Module.finrank (ZMod 2) U = rk U A + rk U Aᶜ :=
      cutOrder_add_finrank U A
    rw [Set.union_compl_self, rank_univ, ← cut, zero, zero_add]
  have split : C ∩ A ∪ C \ A = C := Set.inter_union_sdiff _ _
  have add := (overlap_zero_iff U (C ∩ A) (C \ A)).mp
    (Nat.eq_zero_of_le_zero ((overlap_mono U Set.inter_subset_right
      (show C \ A ⊆ Aᶜ from fun _ m ↦ m.2)).trans_eq both))
  have ss : C ∩ A ⊂ C :=
    ⟨Set.inter_subset_left,fun sub ↦ miss (sub.trans Set.inter_subset_right)⟩
  obtain ⟨i,hi,ha⟩ := hit
  have st : C \ A ⊂ C := ⟨Set.sdiff_subset,fun sub ↦ (sub hi).2 ha⟩
  rw [split,h.minimal _ ss,h.minimal _ st,Set.ncard_inter_add_ncard_sdiff_eq_ncard] at add
  exact h.dep.ne add

theorem liftCircuit : LiftCircuit := by
  intro E _ U D F circ dis
  obtain ⟨B,sub,_,span,ind⟩ := rank_extend U ∅ D
  rw [Set.empty_union,Set.empty_union] at span
  rw [Set.empty_union,rank_empty,zero_add] at ind
  have eq (S : Set E) (sf : S ⊆ F) :
      nullity U (S ∪ B) = nullity (center U D) S := by
    have dim := Outside.pin_rank U D S
    have up := rank_gain U S sub
    rw [Set.union_comm D,Set.union_comm B] at up
    have lo := Linking.mono U (Set.union_subset_union_right S sub)
    unfold nullity
    rw [Set.ncard_union_eq (dis.symm.mono sf sub)]
    omega
  let family := {C | C ⊆ F ∪ B ∧ rk U C < C.ncard}
  have dep : F ∪ B ∈ family := by
    have loss := eq F Set.Subset.rfl
    rw [circ.nullity_eq,nullity] at loss
    exact ⟨Set.Subset.rfl,by omega⟩
  obtain ⟨C,⟨inc,lt⟩,least⟩ := Set.exists_min_image family Set.ncard family.toFinite ⟨_,dep⟩
  refine ⟨C,⟨lt,?_⟩,?_,inc.trans (Set.union_subset_union_right _ sub)⟩
  · intro S ss
    exact le_antisymm (Capacity.card U S) (le_of_not_gt fun bad ↦
      (Set.ncard_lt_ncard ss).not_ge (least S ⟨ss.1.trans inc,bad⟩))
  by_contra miss
  have ss : C ∩ F ⊂ F :=
    ⟨Set.inter_subset_right,fun incl ↦ miss (incl.trans Set.inter_subset_left)⟩
  have mono := nullity_mono U (show C ⊆ C ∩ F ∪ B from
    fun _ hc ↦ (inc hc).imp_left fun hf ↦ ⟨hc,hf⟩)
  rw [eq _ ss.1,nullity,nullity,circ.minimal _ ss] at mono
  omega

end GroupOptimization.GeneralDeltaIP.Grid
