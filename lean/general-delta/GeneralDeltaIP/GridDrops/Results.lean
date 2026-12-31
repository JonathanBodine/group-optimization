import GeneralDeltaIP.GridDrops.Lift

/-! # Contracting a longest circuit

A circuit at least as long in the quotient must lift unchanged. Hence
the two circuits have zero overlap. In a connected part a positive link
then produces a strictly longer circuit of that same part.
-/

namespace GroupOptimization.GeneralDeltaIP.Grid

open Binary Relations Mark Block

variable {E : Type} [Fintype E] {U : Space E} {A C F : Set E}

private theorem off_pins (circ : Circuit (center U C) F) (large : 2 ≤ F.ncard) :
    Disjoint C F := by
  apply Set.disjoint_left.mpr
  intro i hi hf
  have ss : {i} ⊂ F := by
    refine ⟨Set.singleton_subset_iff.mpr hf,fun sub ↦ ?_⟩
    have := Set.ncard_le_ncard sub
    rw [Set.ncard_singleton] at this
    omega
  have rank := circ.minimal _ ss
  have pin := Outside.pin_rank U C {i}
  rw [Set.union_eq_self_of_subset_left (Set.singleton_subset_iff.mpr hi),rank,
    Set.ncard_singleton] at pin
  omega

private theorem linked (part : ConnectedPart U A) (cs : C ⊆ A) (fs : F ⊆ A)
    (left : C.Nonempty) (right : F.Nonempty) : Connects U C F 1 := by
  intro S sub dis
  obtain ⟨i,hi⟩ := right
  have ss : S ∩ A ⊂ A :=
    ⟨Set.inter_subset_right,fun le ↦ Set.disjoint_left.mp dis (le (fs hi)).1 hi⟩
  have pos := part.2 _ ss (left.mono (Set.subset_inter sub cs))
  have bd := cutOrder_inter_le U S A
  rw [part.1] at bd
  omega

theorem shorter_of_join (join : JoinCircuits) : Shorter := by
  intro E _ U C A part cs circ two longest F fs quo
  by_contra! large
  have dis := off_pins quo (two.trans large)
  obtain ⟨D,cycle,inc,sub⟩ := liftCircuit U C F quo dis
  have bound := longest D (sub.trans (Set.union_subset fs cs)) cycle
  have eq : F = D := Set.eq_of_subset_of_ncard_le inc (bound.trans large)
  have old : Circuit U F := eq.symm ▸ cycle
  have zero : overlap U C F = 0 := by
    apply (overlap_zero_iff _ _ _).mpr
    rw [Set.union_comm, ← Outside.pin_rank]
    have := old.card_eq
    have := quo.card_eq
    omega
  obtain ⟨G,g,hit,long⟩ := join U C F circ old dis zero
    (linked part cs fs circ.nonempty old.nonempty)
  have gs := g.inside part.1 (hit.mono (Set.inter_subset_inter_right G cs))
  have := longest G gs g
  omega

end GroupOptimization.GeneralDeltaIP.Grid
