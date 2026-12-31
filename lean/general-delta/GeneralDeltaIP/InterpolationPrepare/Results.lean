import GeneralDeltaChallenges.InterpolationSave
import GeneralDeltaIP.InterpolationDisjoint.Results
import GeneralDeltaIP.InterpolationThin.Results
import GeneralDeltaIP.InterpolationCounts.Results

/-! # Preparing errors away from a fixed submatrix -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Interpolation

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Block PairRepair

variable {I J E M L : Type} {A B C O K : Set I} {D R S T : Set J}
    {x y z : Bits I} {m n k r s t b : ℕ} {f g : J → Bits I} {U V W : Space I}

theorem disjointErrors : DisjointErrors := disjointErrors_of_fiber fiber

theorem largePetals : LargePetals := largePetals_of_disjoint disjointErrors

theorem split_span [Fintype I] [Fintype J] (f : J → Bits I) (D R : Set J) :
    finrank (ZMod 2) (rows f D) ≤ R.ncard + finrank (ZMod 2) (rows f (D \ R)) := by
  have incl : rows f D ≤ rows f R ⊔ rows f (D \ R) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,hi,rfl⟩
    by_cases h : i ∈ R
    · exact (show rows f R ≤ _ from le_sup_left) (Submodule.subset_span ⟨i,h,rfl⟩)
    exact (show rows f (D \ R) ≤ _ from le_sup_right) (Submodule.subset_span ⟨i,⟨hi,h⟩,rfl⟩)
  have := Submodule.finrank_mono incl
  have := Submodule.finrank_sup_add_finrank_inf_eq (rows f R) (rows f (D \ R))
  have bound : finrank (ZMod 2) (rows f R) ≤ R.ncard :=
    (finrank_span_le_ncard _ (Set.toFinite _)).trans Set.ncard_image_le
  omega

theorem prepare_of_thin (thin : ThinPetals) : Prepare := by
  intro I J _ _ f D R C r c k n rr cc edit high
  have large : 2^k * manyRows (c + 2^(r+1)*n) < finrank (ZMod 2) (rows f (D \ R)) := by
    have := split_span f D R
    unfold preparedLimit at high
    omega
  have good := (costFull _ _ _).mp (((costFull f D k).mpr edit).restrict
    (show D \ R ⊆ D from Set.sdiff_subset))
  obtain ⟨X,sub,num,u,p,wide,err⟩ := largePetals _ _ _ _ good large
  obtain ⟨T,ts,card,prep⟩ := thin f R C X u p n err wide (lt_of_le_of_lt (by gcongr) num)
  exact ⟨T,ts.trans sub,card,u,p,prep⟩

theorem prepare : Prepare := prepare_of_thin thinPetals

theorem shiftCost : ShiftCost := by
  intro I J _ _ f g R C V h low fixes inRange fit l hl
  obtain ⟨x,hx,num⟩ := fit l hl
  rw [size,Set.inter_univ] at num
  refine ⟨h x - h (g l - f l),(V.map h).sub_mem ⟨x,hx,rfl⟩ (inRange l hl),?_⟩
  refine le_trans ?_ ((low _).trans num)
  refine Set.ncard_le_ncard ?_
  rintro i ⟨hit,hi⟩
  intro hz
  have eq : h (f l) i = f l i := by
    rw [fixes l hl]
    exact Set.indicator_of_mem hi _
  rw [map_sub,Pi.sub_apply] at hz
  apply hit
  rw [Pi.sub_apply,Pi.sub_apply,map_sub,Pi.sub_apply,eq,sub_eq_zero.mp hz]
  abel

end GroupOptimization.GeneralDeltaIP.Interpolation
