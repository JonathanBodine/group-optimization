import GeneralDeltaIP.BarrierSize.Basic

/-! # One exposed representative per odd part

The unrepresented sites consume two removed states each. Every exposed
state consumes one, and the representatives selected in the odd parts
are omitted from the obstruction.
-/

namespace GroupOptimization.GeneralDeltaIP.Flow

open Finset DirectedPaths
open scoped Classical

namespace BarrierCount

private noncomputable def residual {U : Type} (A X : Finset U) := A \ X

variable {V : Type} [Fintype V] {D : Digraph (State V)}
    {S X Y : Finset (State V)} {B : Finset (Finset (State V))}

theorem select (bar : Barrier (Edge D) (available S) X B) :
    ∃ Y, Chosen D (available S \ X) Y ∧ Y.card = B.card := by
  have eq : available S \ X = residual (available S) X := by ext; simp [residual]
  rw [eq]
  choose pick mem openAt using fun T : B ↦
    odd_part (bar.2.1 T T.property).2.1 (bar.2.1 T T.property).1 (bar.2.1 T T.property).2.2
  have unique (T U : B) (hit : pick U ∈ T.val) : T = U := by
    by_contra ne
    exact disjoint_left.mp (bar.2.2 T T.property U U.property (fun eq ↦ ne (Subtype.ext eq)))
      hit (mem U)
  have inj : Function.Injective pick := fun T U eq ↦ unique T U (eq ▸ mem T)
  refine ⟨univ.image pick,⟨?_,?_⟩,?_⟩
  · intro x hx
    obtain ⟨T,_,rfl⟩ := mem_image.mp hx
    exact openAt T
  · intro x hx z hz path
    obtain ⟨T,_,rfl⟩ := mem_image.mp hx
    obtain ⟨U,_,rfl⟩ := mem_image.mp hz
    exact congrArg pick (unique T U (stay (bar.2.1 T T.property).2.2 (mem T) path))
  rw [card_image_of_injective _ inj,card_univ,Fintype.card_coe]

theorem cost (sub : X ⊆ available S) (chosen : Y ⊆ exposed (available S \ X)) :
    (obstructed (available S \ X) Y).card + Y.card ≤ S.card + X.card := by
  let R := available S \ X
  have all : (univ : Finset (State V)).card = Fintype.card V * 2 := by simp [State]
  have avail := card_sdiff_add_card_eq_card (subset_univ (S.image mate))
  rw [BalancePorts.port_size,all] at avail
  have res : R.card + X.card = (available S).card := card_sdiff_add_card_eq_card sub
  have dead := card_sdiff_add_card_eq_card (subset_univ (sites R))
  rw [card_univ] at dead
  have size := count R
  have left : (exposed R \ Y).card + Y.card = (exposed R).card :=
    card_sdiff_add_card_eq_card chosen
  have upper : (obstructed R Y).card ≤ (univ \ sites R).card + (exposed R \ Y).card :=
    (card_union_le _ _).trans (Nat.add_le_add_left card_image_le _)
  change (obstructed R Y).card + Y.card ≤ _
  change (available S).card + S.card = _ at avail
  omega

end BarrierCount

theorem barrierSize : BarrierSize := by
  intro V _ D S X B _ bar
  obtain ⟨Y,chosen,num⟩ := BarrierCount.select bar
  refine ⟨Y,chosen,?_⟩
  rw [← num]
  exact BarrierCount.cost bar.1 chosen.1

end GroupOptimization.GeneralDeltaIP.Flow
