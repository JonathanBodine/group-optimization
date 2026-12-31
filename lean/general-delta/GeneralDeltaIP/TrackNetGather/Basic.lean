import GeneralDeltaChallenges.TrackNetSubsets
import GeneralDeltaIP.TrackNetRoute.Results
import GeneralDeltaIP.InterpolationCounts.Results

/-! # Counting detours by length and itinerary -/

namespace GroupOptimization.GeneralDeltaIP.TrackNet

open Border Track Finset
open scoped Classical

private theorem by_length {I J : Type} [Fintype I] [Fintype J] (F : I → Set J)
    (b : ℕ) (small : ∀ i, (F i).ncard ≤ b) :
    (⋃ i, F i).ncard ≤ Fintype.card I * b := by
  simpa only [Set.biUnion_univ,Set.ncard_univ,Nat.card_eq_fintype_card] using
    Interpolation.unionBound Set.univ F b (fun i _ ↦ small i)

theorem gather_of_same (same : SameRoute) : Gather := by
  intro f s b
  choose r bound using fun m ↦ same f m b
  let size (m : Fin s) := s^(m.val+2) * r m.val
  refine ⟨s * univ.sup size,?_⟩
  intro R C S T K _ n k A L U a i D card out lim small pack
  let group (m : Fin s) (p : Fin (m.val+2) → K) :=
    {j : Fin k | ∃ q, owned L U a i (D j) p q}
  have few (m : Fin s) (p : Fin (m.val+2) → K) : (group m p).ncard ≤ r m.val := by
    let e := (Fintype.equivFin ↥(group m p)).symm
    choose q own using fun j ↦
      (show ∃ q, owned L U a i (D (e j).val) p q from (e j).property)
    rw [← Nat.card_coe_set_eq,Nat.card_eq_fintype_card]
    apply bound m.val L U a i (fun j ↦ D (e j).val) p q lim small
    exact ⟨fun j l ne ↦ pack.1 (fun eq ↦ ne (e.injective (Subtype.ext eq))),own⟩
  let routes (m : Fin s) := ⋃ p, group m p
  have count (m : Fin s) : (routes m).ncard ≤ univ.sup size := by
    refine (by_length (group m) _ (few m)).trans (le_trans ?_ (le_sup (f := size) (mem_univ m)))
    rw [Fintype.card_fun,Fintype.card_fin]
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left card _)
  have cover : (Set.univ : Set (Fin k)) ⊆ ⋃ m, routes m := by
    intro j _
    obtain ⟨m,lt,p,q,own⟩ := chooseRoute L U a i (D j) out (pack.2 j)
    exact Set.mem_iUnion.mpr ⟨⟨m,lt.trans_le card⟩,Set.mem_iUnion.mpr ⟨p,q,own⟩⟩
  simpa only [Set.ncard_univ,Nat.card_fin,Fintype.card_fin] using
    (Set.ncard_le_ncard cover).trans (by_length routes _ count)

end GroupOptimization.GeneralDeltaIP.TrackNet
