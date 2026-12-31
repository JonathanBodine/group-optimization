import GeneralDeltaChallenges.ActualSelect
import GeneralDeltaIP.CoreOriented.Results

/-! # Binary column selection with simultaneous bounds on all projections -/

namespace GroupOptimization.GeneralDeltaIP.Actual

open Matrix Module Binary Gain.Reading

private theorem rank_bound {I : Type} [Fintype I]
    (U W D : Submodule (ZMod 2) (I → ZMod 2)) (covered : U ≤ W ⊔ D) :
    finrank (ZMod 2) U ≤ finrank (ZMod 2) W + finrank (ZMod 2) D := by
  exact (Submodule.finrank_mono covered).trans ((Nat.le_add_right _ _).trans_eq
    (Submodule.finrank_sup_add_finrank_inf_eq W D))

theorem select : Select := by
  classical
  intro N m A simple S
  let col := (A.map (Int.castRingHom (ZMod 2))).col
  let v : ↥S → Fin N → ZMod 2 := fun j ↦ col j.val
  obtain ⟨I,g,inj,spans,ind⟩ := exists_linearIndependent' (ZMod 2) v
  let _ : Finite I := Finite.of_injective g inj
  let _ := Fintype.ofFinite I
  let e := (Fintype.equivFin I).symm
  let s : Fin (Fintype.card I) → Fin m := fun i ↦ (g (e i)).val
  have si : Function.Injective s := Subtype.val_injective.comp (inj.comp e.injective)
  let M := (A.submatrix id s).map (Int.castRingHom (ZMod 2))
  have independent : LinearIndependent (ZMod 2) M.col := ind.comp e e.injective
  let W := readings (ZMod 2) (A.submatrix id s)
  have span : W = Submodule.span (ZMod 2) (Set.range v) := by
    change Submodule.span (ZMod 2) (Set.range ((v ∘ g) ∘ e)) = _
    rw [e.surjective.range_comp,spans]
  let D := Submodule.span (ZMod 2) (col '' (↑S : Set (Fin m))ᶜ)
  have small : finrank (ZMod 2) D ≤ m - S.card := by
    refine (finrank_span_le_ncard _ (Set.toFinite _)).trans
      (le_trans Set.ncard_image_le ?_)
    rw [Set.ncard_compl,Nat.card_fin,Set.ncard_coe_finset]
  have covered : readings (ZMod 2) A ≤ W ⊔ D := by
    rw [span]
    apply Submodule.span_le.mpr
    rintro _ ⟨j,rfl⟩
    by_cases hj : j ∈ S
    · exact Submodule.mem_sup_left (Submodule.subset_span ⟨⟨j,hj⟩,rfl⟩)
    exact Submodule.mem_sup_right (Submodule.subset_span ⟨j,hj,rfl⟩)
  refine ⟨_,s,si,fun i ↦ (g (e i)).property,?_,?_,?_⟩
  · apply (criterion _ (Core.simple_select simple si)).mpr
    have inject : Function.Injective M.mulVec := mulVec_injective_iff.mpr independent
    exact fun x hx ↦ inject (hx.trans (mulVec_zero M).symm)
  · have dim : finrank (ZMod 2) W = Fintype.card I := by
      rw [span,← spans,finrank_span_eq_card ind]
    exact (rank_bound _ _ _ covered).trans (Nat.add_le_add dim.le small)
  intro E
  have inc := Submodule.map_mono (f := restrictCoords (ZMod 2) E) covered
  rw [Submodule.map_sup] at inc
  exact (rank_bound _ _ _ inc).trans
    (Nat.add_le_add_left ((Submodule.finrank_map_le _ _).trans small) _)

end GroupOptimization.GeneralDeltaIP.Actual
