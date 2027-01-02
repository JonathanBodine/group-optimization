import GroupOptimization.DeltaModularIP.PlaneTopologyAndFlatWalls.ApexDeviceCompressionHelpers

noncomputable section

namespace GroupOptimization.DeltaModularIP

open Module
open scoped Classical
open Function
open PlaneWall

section

open Shared.Pair (onSet mem_onSet)
open Shared.QuotientDevice (block_iff)

variable {p b α : ℕ} {A : Central p b α} (P : Pieces A)

theorem apexRankTransfer_aux_cover (e : A.R) :
    ∃ Y ∈ P.family, e ∈ Y := by
  cases h : P.D.tag e with
  | none => exact ⟨{e},.inr ⟨e,(P.free e).mp h,rfl⟩,rfl⟩
  | some i => exact ⟨_,(P.devices.1 (Set.mem_univ i)).1,h⟩

theorem apexRankTransfer_aux_member (j : P.J) : P.piece j ∈ P.family := by
  obtain ⟨e | ⟨i,k⟩,rfl⟩ := P.D.coord.surjective j
  · simp only [Pieces.piece,Equiv.symm_apply_apply]
    exact .inr ⟨_,(P.free e.val).mp e.property,rfl⟩
  simp only [Pieces.piece,Equiv.symm_apply_apply]
  exact (P.devices.1 (Set.mem_univ i)).1

theorem apexRankTransfer_aux_unique {S T : Set A.R} (hs : S ∈ P.family) (ht : T ∈ P.family)
    {e : A.R} (he : e ∈ S) (hf : e ∈ T) : S = T := by
  rcases apexDeviceCompression_aux_piece P hs with ⟨s,tagS,rfl⟩ | ⟨i,rfl⟩ <;>
    rcases apexDeviceCompression_aux_piece P ht with ⟨t,tagT,rfl⟩ | ⟨j,rfl⟩
  · exact congrArg (fun x ↦ ({x} : Set A.R)) ((show e = s from he).symm.trans hf)
  · exact False.elim (Option.some_ne_none _
      ((show P.D.tag e = some j from hf).symm.trans ((congrArg P.D.tag (show e = s from he)).trans tagS)))
  · exact False.elim (Option.some_ne_none _
      ((show P.D.tag e = some i from he).symm.trans ((congrArg P.D.tag (show e = t from hf)).trans tagT)))
  exact congrArg (deviceSet P.D) (Option.some.inj ((show P.D.tag e = some i from he).symm.trans hf))

theorem apexRankTransfer_aux_zero {x : A.R → ZMod 2} {y : P.J → ZMod 2}
    (he : Exposes P.U P.D P.π x y) {S : Set A.R} (hs : S ∈ P.family) :
    S.indicator x ∈ P.U ↔ ∀ j, P.piece j = S → y j = 0 := by
  have device (i : Fin P.D.count) :
      (deviceSet P.D i).indicator x ∈ P.U ↔
      ∀ j : (P.D.device i).marks, y (P.D.coord (.inr ⟨i,j⟩)) = 0 := by
    obtain ⟨hx,z,eq,hj⟩ := he.2 i
    have zero : coset _ (sect P.U (deviceSet P.D i)) (⟨_,hx⟩ : proj P.U (deviceSet P.D i)) = 0 ↔
        (deviceSet P.D i).indicator x ∈ P.U :=
      (Submodule.Quotient.mk_eq_zero _).trans (block_iff P.U _ x)
    rw [← zero,eq]
    constructor
    · intro h j
      obtain ⟨f,_,hf⟩ := apexDeviceCompression_aux_marks P i j
      rw [hj,← hf,LinearMap.comp_apply,h,map_zero]
    intro h
    rw [← map_zero (P.π i)]
    exact apexDeviceCompression_aux_detect P i z 0 (fun j ↦ by rw [map_zero,← hj,h])
  constructor
  · intro h j eq
    subst S
    obtain ⟨e | ⟨i,k⟩,rfl⟩ := P.D.coord.surjective j <;>
      simp only [Pieces.piece,Equiv.symm_apply_apply] at h
    · rw [he.1]
      exact ((apexDeviceCompression_aux_single P e.val).2 x).mp h
    exact (device i).mp h k
  intro h
  rcases apexDeviceCompression_aux_piece P hs with ⟨e,tag,rfl⟩ | ⟨i,rfl⟩
  · rw [(apexDeviceCompression_aux_single P e).2 x,← he.1 ⟨e,tag⟩]
    exact h _ (by simp [Pieces.piece])
  exact (device i).mpr fun j ↦ h _ (by simp [Pieces.piece])

end
end GroupOptimization.DeltaModularIP
end
