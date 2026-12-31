import GeneralDeltaChallenges.TableBasis
import GeneralDeltaIP.GridRows.Basic

/-! # Choosing a coordinate basis among the physical labels -/

namespace GroupOptimization.GeneralDeltaIP.PotentialTable

open Binary Relations Function Mark TableEdit
open scoped Classical

theorem pivots : Pivots := by
  intro F V _ _ T faithful
  let W := T.map (phys F V)
  obtain ⟨B,_,span,rank⟩ := Grid.Maximum.basis W ∅ Set.univ
  have empty : rk W ∅ = 0 :=
    Nat.eq_zero_of_le_zero (by simpa using Grid.Capacity.card W ∅)
  simp only [Set.empty_union,empty,zero_add] at span rank
  have basis : Grid.IsBasis W B := ⟨rank,span⟩
  have all : project W B = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [Module.finrank_pi,← Nat.card_eq_fintype_card,Nat.card_coe_set_eq]
    exact rank
  let r := (restrictCoords (ZMod 2) B).comp ((phys F V).domRestrict T)
  have bij : Bijective r := by
    constructor
    · intro x y eq
      apply Subtype.ext
      apply faithful x.property y.property
      exact basis.unique ⟨x.val,x.property,rfl⟩ ⟨y.val,y.property,rfl⟩
        (fun i hi ↦ congrFun eq ⟨i,hi⟩)
    intro y
    have mem : y ∈ project W B := all.ge Submodule.mem_top
    obtain ⟨_,⟨x,hx,rfl⟩,rfl⟩ := mem
    exact ⟨⟨x,hx⟩,rfl⟩
  let e := LinearEquiv.ofBijective r bij
  refine ⟨B,inferInstance,Subtype.val,T.subtype.comp e.symm.toLinearMap,
    Subtype.val_injective,fun x i ↦ congrFun (e.apply_symm_apply x) i,?_⟩
  ext y
  constructor
  · rintro ⟨x,rfl⟩
    exact (e.symm x).property
  intro hy
  exact ⟨e ⟨y,hy⟩,congrArg Subtype.val (e.symm_apply_apply ⟨y,hy⟩)⟩

theorem full : Full := by
  rintro F V I p f identity _ ⟨x,rfl⟩ _ ⟨y,rfl⟩ eq
  apply congrArg f
  funext i
  exact (identity x i).symm.trans ((congrFun eq (p i)).trans (identity y i))

end GroupOptimization.GeneralDeltaIP.PotentialTable
