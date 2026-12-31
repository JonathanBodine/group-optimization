import GeneralDeltaChallenges.StripObserve
import GeneralDeltaIP.RepairBasics.Results
import GeneralDeltaIP.Replication.Read

/-! # Preserving a list of observations when changing strip pins -/

namespace GroupOptimization.GeneralDeltaIP.Strip

open Relations Binary Replication PairRepair Exterior
open scoped Classical

theorem endsBound : EndsBound := by
  intro E J M _ _ _ q
  rw [ends, ← Set.image_univ]
  exact le_trans Set.ncard_image_le (by rw [Set.ncard_univ, Nat.card_eq_fintype_card,
    Fintype.card_sum])

private theorem read_le {I J : Type} (U W : Space I) (f : J → I) :
    project U (Set.range f) ≤ project W (Set.range f) ↔ copies U f ≤ copies W f := by
  constructor
  · rintro incl _ ⟨x,hx,rfl⟩
    obtain ⟨y,hy,eq⟩ := mem_project.mp (incl (mem_project.mpr ⟨x,hx,rfl⟩))
    exact ⟨y,hy,funext fun j ↦ congrFun eq ⟨f j,Set.mem_range_self j⟩⟩
  rintro incl _ ⟨x,hx,rfl⟩
  obtain ⟨y,hy,eq⟩ := mem_copies.mp (incl (mem_copies.mpr ⟨x,hx,rfl⟩))
  refine ⟨y,hy,?_⟩
  funext i
  obtain ⟨i,j,rfl⟩ := i
  exact congrFun eq j

theorem sameObservation : SameObservation := by
  intro E J M T P Q q
  simp only [observe, compl_compl]
  have incl (A B : Set E) := read_le (Block.center T (Sum.inl '' A))
    (Block.center T (Sum.inl '' B)) (Sum.map q (id : M → M))
  rw [le_antisymm_iff,le_antisymm_iff]
  exact and_congr (incl P Q) (incl Q P)

theorem clearObservations_of_width (wid : ClearWidth) : ClearObservations := by
  intro unique h
  obtain ⟨w,limit⟩ := wid unique h
  refine ⟨w,?_⟩
  intro E J M _ _ _ T D H V q small apart off
  let l : E → E ⊕ M := Sum.inl
  have dis : Disjoint (l '' H) (l '' V) := by
    rw [Set.disjoint_left]
    rintro _ ⟨i,hi,rfl⟩ ⟨j,hj,eq⟩
    exact Set.disjoint_left.mp apart hi (Sum.inl.inj eq ▸ hj)
  have free : Disjoint (ends M q) (l '' H ∪ l '' V) := by
    rw [← Set.image_union,Set.disjoint_right]
    rintro _ ⟨i,hi,rfl⟩ ⟨j,eq⟩
    apply Set.disjoint_right.mp off hi
    cases j with
    | inl j => exact ⟨j,Sum.inl.inj eq⟩
    | inr j => contradiction
  let P := Dᶜ ∩ (H ∪ V)
  have sub : l '' P ⊆ l '' H ∪ l '' V := by
    rw [← Set.image_union]
    exact Set.image_mono Set.inter_subset_right
  obtain ⟨B,same,opt,width⟩ := limit (stripSystem T D H V) (ends M q) _ _ _
    ((endsBound q).trans small) free dis sub
  have within : B ⊆ l '' (H ∪ V) := by rw [Set.image_union]; exact opt.1
  obtain ⟨C,inside,rfl⟩ : ∃ C ⊆ H ∪ V, l '' C = B := by
    refine ⟨l ⁻¹' B,?_,Set.image_preimage_eq_of_subset
      (within.trans (Set.image_subset_range _ _))⟩
    intro i hi
    obtain ⟨j,hj,hit⟩ := within (show l i ∈ B from hi)
    exact Sum.inl.inj hit ▸ hj
  refine ⟨C,inside,?_,?_⟩
  case refine_2 =>
    unfold clears
    convert width using 2
  have split : finalPins D H V P = Dᶜ := by
    ext i
    simp [finalPins,P]
  have keep : response T (l '' (finalPins D H V C)) (ends M q) =
      response T (l '' (finalPins D H V P)) (ends M q) := by
    simp only [response,finalPins,Set.image_union,cut_union]
    exact same
  rw [split] at keep
  simpa only [compl_compl] using (sameObservation T (finalPins D H V C) Dᶜ q).mp keep

end GroupOptimization.GeneralDeltaIP.Strip
