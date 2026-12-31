import GeneralDeltaChallenges.TrackNetPatterns
import GeneralDeltaIP.RepairCorrection.Results
import GeneralDeltaIP.Binary.CutOrder

/-! # Bounding cuts by opposite row patterns -/

namespace GroupOptimization.GeneralDeltaIP.TrackNet

open Function Relations Border Matrix Module Binary
open scoped Classical

theorem units : Units := by
  intro R C S T _ _ A
  let M := fromCols (1 : Matrix R R (ZMod 2)) (Matrix.of A.entry)
  let f := Mᵀ.mulVecLin
  have row : M.row = unit A := by
    funext r i
    cases i with
    | inl i => simp [M,unit,Matrix.one_apply,eq_comm]
    | inr c => rfl
  have value (x : Bits R) : f x = Sum.elim x (Exterior.rowMap A.entry x) := by
    rw [show f x = Mᵀ *ᵥ x from rfl, mulVec_transpose]
    unfold M
    rw [vecMul_fromCols, vecMul_one]
    rfl
  have inj : Injective f := by
    intro x y eq
    rw [value, value] at eq
    exact funext fun i ↦ congrFun eq (.inl i)
  have range : normalized A = LinearMap.range f := by
    have spec := (PairRepair.displaySpec ⊤ (Exterior.rowMap A.entry)).2.2.2
    apply le_antisymm
    · intro x hx
      refine ⟨phys R C x,?_⟩
      rw [value, ← ((spec x).mp hx).2]
      funext i
      cases i <;> rfl
    rintro _ ⟨x,rfl⟩
    rw [value]
    exact (spec _).mpr ⟨trivial,rfl⟩
  rw [range, LinearMap.finrank_range_of_inj inj, finrank_pi]
  refine ⟨?_,rfl⟩
  unfold f
  rw [range_mulVecLin, col_transpose, row]

private theorem outside {R C S T I : Type} [Fintype R] [Fintype I]
    (A : Chart R C S T) (X : Set (R ⊕ C)) (z : R → I) (h : patterns A X z) :
    ((restrictCoords (ZMod 2) X ∘ unit A) '' (Sum.inl ⁻¹' X)ᶜ).ncard ≤ Fintype.card I := by
  let Y := (Sum.inl ⁻¹' X)ᶜ
  let f := restrictCoords (ZMod 2) X ∘ unit A
  choose rep mem eq using fun v : ↥(f '' Y) ↦
    (show ∃ r ∈ Y, f r = v.val from v.property)
  have inj : Injective (z ∘ rep) := by
    intro v w same
    apply Subtype.ext
    rw [← eq v, ← eq w]
    funext i
    rcases i with ⟨i|c,hi⟩
    · have hv : i ≠ rep v := fun e ↦ mem v (e ▸ hi)
      have hw : i ≠ rep w := fun e ↦ mem w (e ▸ hi)
      simp [f,restrictCoords,unit,hv,hw]
    exact h _ _ same (mem v) (mem w) c hi
  rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card]
  exact Fintype.card_le_of_injective _ inj

theorem patternRank : PatternRank := by
  intro R C S T I _ _ _ A X z h
  rw [project,(units A).1,Submodule.map_span,← Set.range_comp]
  refine (finrank_span_le_ncard _ (Set.toFinite _)).trans ?_
  let f := restrictCoords (ZMod 2) X ∘ unit A
  let Y := Sum.inl ⁻¹' X
  have span : Set.range f = f '' Y ∪ f '' Yᶜ := by
    rw [← Set.image_union,Set.union_compl_self,Set.image_univ]
  rw [span]
  exact (Set.ncard_union_le _ _).trans (Nat.add_le_add Set.ncard_image_le (outside A X z h))

theorem patternCut : PatternCut := by
  intro R C S T I _ _ _ A X z h g
  have p := patternRank A X z h
  have q := patternRank A Xᶜ z g
  have total := Set.ncard_add_ncard_compl (Sum.inl ⁻¹' X)
  rw [Nat.card_eq_fintype_card] at total
  rw [Set.preimage_compl] at q
  have eq := cutOrder_add_finrank (normalized A) X
  rw [(units A).2] at eq
  omega

end GroupOptimization.GeneralDeltaIP.TrackNet
