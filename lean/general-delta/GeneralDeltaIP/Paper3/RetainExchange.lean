import GeneralDeltaIP.Paper3.RetainWitness
import GeneralDeltaIP.Paper3.RetainThin

/-!
# Preserving the obstruction while changing the pins
-/

noncomputable section

set_option autoImplicit false

namespace GroupOptimization.GeneralDeltaIP.Paper.S3

namespace Retain

open Binary Relations Block Function Replication GroupOptimization.GeneralDeltaIP.Flag
open Module (finrank)
open scoped Classical

variable {E I J L M : Type} {W P S T : Set E} {U : Space E} {V : Space I}
    {g : L → E}

open Prune

def Match (U : Space E) (P W T : Set E) : Prop :=
  ∀ z ∈ center U P, ∃ y ∈ center U W, Set.EqOn y z T

theorem Match.equal (h : Match U P W T) (pw : P ⊆ W) :
    project (center U P) T = project (center U W) T := by
  refine le_antisymm ?_ (Submodule.map_mono (more_pins pw))
  rintro _ ⟨z,hz,rfl⟩
  obtain ⟨y,hy,eq⟩ := h z hz
  exact ⟨y,hy,funext fun i ↦ eq i.property⟩

theorem Match.drop [Fintype E] (h : Match U P W T) (o : Obstruction U W P g) :
    nonregularity (project U (P ∪ T)) < nonregularity U := by
  obtain ⟨pw,gw,no,_⟩ := o
  have same : copies (center U (P ∪ T)) g = copies (center U P) g := by
    refine le_antisymm (Submodule.map_mono (more_pins Set.subset_union_left)) ?_
    rintro _ ⟨z,hz,rfl⟩
    obtain ⟨y,hy,eq⟩ := h z hz
    obtain ⟨zu,zero⟩ := (mem_center_iff _ _).mp hz
    obtain ⟨yu,off⟩ := (mem_center_iff _ _).mp hy
    refine ⟨z - y,(mem_center_iff _ _).mpr ⟨U.sub_mem zu yu,?_⟩,?_⟩
    · rintro i (hi|hi)
      · simp [zero i hi,off i (pw hi)]
      simp [eq hi]
    exact funext fun i ↦ show z (g i) - y (g i) = z (g i) by simp [off _ (gw i)]
  have nz : nonregularity (center U (P ∪ T)) ≠ 0 := by
    intro zero
    rw [← same] at no
    exact no (Replication.regular _ ((vanishing _).mp zero))
  have := center_flag_add U (P ∪ T)
  omega

theorem words [Fintype E] [Fintype L] (o : Obstruction U W P g) (card : Fintype.card L ≤ 7) :
    ∃ A : Finset (Bits E), A.card ≤ 128 ∧ ∀ T : Set E,
      (∀ x ∈ A, ∃ y ∈ center U W, Set.EqOn y x T) → Match U P W T := by
  let C := center U P
  have take (v : Bits L) : ∃ z : Bits E,
      (∃ y ∈ C, y ∘ g = v) → z ∈ C ∧ z ∘ g = v := by
    by_cases some : ∃ y ∈ C, y ∘ g = v
    · obtain ⟨z,hz,eq⟩ := some
      exact ⟨z,fun _ ↦ ⟨hz,eq⟩⟩
    exact ⟨0,fun h ↦ (some h).elim⟩
  choose z lifts using take
  refine ⟨Finset.univ.image z,Finset.card_image_le.trans ?_,?_⟩
  · rw [Finset.card_univ,Fintype.card_fun,ZMod.card]
    exact (Nat.pow_le_pow_right (by decide : 0 < 2) card).trans (by decide)
  intro T agree v hv
  obtain ⟨hz,eq⟩ := lifts (v ∘ g) ⟨v,hv,rfl⟩
  obtain ⟨y,hy,matchy⟩ := agree (z (v ∘ g)) (Finset.mem_image.mpr ⟨_,Finset.mem_univ _,rfl⟩)
  have diff := o.2.2.2 (v - z (v ∘ g)) (C.sub_mem hv hz) (funext fun i ↦
    sub_eq_zero.mpr (congrFun eq.symm i))
  refine ⟨v - z (v ∘ g) + y,(center U W).add_mem diff hy,?_⟩
  intro a ha
  simp [matchy ha]

end Retain

end GroupOptimization.GeneralDeltaIP.Paper.S3
