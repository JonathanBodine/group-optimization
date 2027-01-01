import GeneralDeltaChallenges.AstraRegularDistance
import GeneralDeltaIP.Paper3.Cells
import GeneralDeltaIP.TerminalResult.Core
import GeneralDeltaIP.Pair.Cells

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Astra.Regular

open Binary Relations Function Paper.S3 Module
open scoped Classical

namespace Stack

variable {E M C : Type} [Fintype M]

def pad : Bits M →ₗ[ZMod 2] Bits (M ⊕ Fin 4) where
  toFun z := Sum.elim z (Pi.single 0 (∑ i, z i))
  map_add' x y := by
    ext (i|i) <;> simp [Finset.sum_add_distrib,Pi.single_apply]
    split <;> simp
  map_smul' r x := by
    ext (i|i) <;> simp [Finset.mul_sum,Pi.single_apply]

theorem even (z : Bits M) : ∑ i, pad z i = 0 := by
  simp [Fintype.sum_sum_type,pad,Pi.single_apply]
  exact (by decide : ∀ x : ZMod 2, x+x = 0) _

theorem light {z : Bits M} (small : Nat.card (support z) ≤ 2) :
    Nat.card (support (pad z)) ≤ 2 := by
  apply Pair.support_le_two (even z)
  have sub : support (pad z) ⊆ insert (.inr 0) (Sum.inl '' support z) := by
    rintro (i|i) <;> simp [mem_support,pad,Pi.single_apply]
    aesop
  rw [Nat.card_coe_set_eq] at *
  refine (Set.ncard_le_ncard sub).trans ((Set.ncard_insert_le _ _).trans ?_)
  rw [Set.ncard_image_of_injective _ Sum.inl_injective]
  omega

theorem cell [Fintype E] {X A U : Space E} {g : Bits E →ₗ[ZMod 2] Bits M}
    {t : E → C} (le : A ≤ X) (sub : dual U ≤ A) (eq : dual U = X ⊓ LinearMap.ker g)
    (cells : Pair.Cells X t g) (c : C) :
    regularDistance (project U (t ⁻¹' {c})) ≤ regularDistance A + 2 := by
  let S := t ⁻¹' {c}
  obtain ⟨W,hw,hf⟩ := cells.2.2 c
  have hs : Pair.Supported ((Pair.onSet X S).map g) W := by
    rintro _ ⟨x,hx,rfl⟩
    exact hf x (Pair.mem_onSet.mp hx).1 (Pair.mem_onSet.mp hx).2
  have two := hs.finrank_even_le (by
    rintro _ ⟨x,hx,rfl⟩
    exact cells.2.1 _ (Pair.mem_onSet.mp hx).1)
  have incl : sectionSpace (dual U) S ≤ project A S :=
    (sectionSpace_le_project _ _).trans (project_mono sub _)
  have gap : distance (sectionSpace (dual U) S) (project A S) ≤ 2 := by
    rw [distance_of_le incl,eq,finrank_sectionSpace_eq_finrank_inf_ker,inf_right_comm]
    have hp : project A S ≤ project (Pair.onSet X S) S := by
      rintro _ ⟨x,hx,rfl⟩
      refine mem_project.mpr ⟨S.indicator x,Pair.mem_onSet.mpr
        ⟨cells.1 {c} x (le hx),Set.support_indicator_subset⟩,?_⟩
      exact funext fun i ↦ Set.indicator_of_mem i.property x
    have upper := (Submodule.finrank_mono hp).trans (finrank_project_le (Pair.onSet X S) S)
    rw [← finrank_map_add_finrank_inf_ker (Pair.onSet X S) g] at upper
    exact Nat.sub_le_iff_le_add.mpr (upper.trans (Nat.add_le_add_right (two.trans (by omega)) _))
  rw [← regularDistance_dual,dual_project]
  exact (regularDistance_triangle _ (project A S)).trans
    ((Nat.add_le_add gap (regularDistance_project_le A S)).trans_eq (Nat.add_comm _ _))

end Stack

theorem stacked : Stacked := by
  intro k a
  obtain ⟨b,h⟩ := internalCells k (a+2)
  refine ⟨b,?_⟩
  intro E M _ _ U A f count kernel near small
  rw [regularDistance_dual] at near
  have ind : Clique.Independent A (fun _ ↦ ()) := by
    intro S x hx
    by_cases m : () ∈ S
    · simpa [Set.indicator,m] using hx
    simp [m]
    exact A.zero_mem
  obtain ⟨J,V,_,_,t,X,g,_,ext,cells⟩ := Terminal.extending (fun _ ↦ ()) A (Stack.pad.comp f)
    (by simp) ind ⟨fun x _ ↦ Stack.even _,fun x hx ↦ Stack.light (small x hx)⟩
  have le : A ≤ X := fun x hx ↦ ((ext x _).mpr ⟨hx,rfl⟩).1
  have eq : dual U = X ⊓ LinearMap.ker g := by
    rw [kernel]
    ext x
    have test := ext x 0
    rw [map_zero] at test
    have inj : Injective (Stack.pad (M := M)) := fun _ _ e ↦ funext fun i ↦ congrFun e (.inl i)
    rw [LinearMap.comp_apply,← map_zero (Stack.pad (M := M)),inj.eq_iff] at test
    exact test.symm
  refine h _ count (.inr ⟨J,inferInstance,t,U,⟨_,inferInstance,X,g,cells,eq⟩,
    by simp,fun c ↦ .inl ?_⟩)
  exact (Stack.cell le (kernel.le.trans inf_le_left) eq cells c).trans (Nat.add_le_add_right near _)

theorem distanceReductions : DistanceReductions :=
  ⟨internalCells,linearDistance,stacked⟩

end GroupOptimization.GeneralDeltaIP.Astra.Regular
