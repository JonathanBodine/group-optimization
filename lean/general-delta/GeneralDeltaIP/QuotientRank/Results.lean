import GeneralDeltaIP.QuotientDeviceRank.Results
import GeneralDeltaIP.QuotientPrivateRank.Results
import GeneralDeltaIP.GridSelect.Dual

/-! # The primal and dual overlap identities for whole blocks -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.QuotientDevice

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Replication Block Focus Device

variable {E M C I V : Type} {S T : Set E} {U Y X : Space E}
    {t : E → C} {s : M → C} {f : Bits E →ₗ[ZMod 2] Bits M} {x : Bits E}

open Mark Grid

private theorem primal [Fintype E] [Fintype M] [Fintype C] (h : Shows U t s f) :
    Same t s U (U.map f) := by
  intro A B dis
  have privateParts := privateRank _ _ (pieces_independent U t) A B
  rw [Set.disjoint_iff_inter_eq_empty.mp dis,Set.preimage_empty,rank_empty] at privateParts
  rw [overlap,overlap,← Set.preimage_union,← Set.preimage_union,
    QuotientDevice.rank U t s f h A,QuotientDevice.rank U t s f h B,
    QuotientDevice.rank U t s f h (A ∪ B)]
  omega

private theorem order_eq [Fintype E] (U : Space E) (A : Set E) :
    cutOrder U A = overlap U A Aᶜ := by
  rw [overlap,Set.union_compl_self,rank_univ]
  rfl

theorem order : Order := by
  intro E M C _ _ _ U t s f h A
  rw [order_eq,order_eq]
  exact primal h A Aᶜ disjoint_compl_right

private theorem dual_eq [Fintype E] (U : Space E) (A B : Set E) (dis : Disjoint A B) :
    overlap (dual U) A B = rk U Aᶜ + rk U Bᶜ - (rk U (A ∪ B)ᶜ + rk U Set.univ) := by
  have l := Padded.dual_rank U A
  have r := Padded.dual_rank U B
  have u := Padded.dual_rank U (A ∪ B)
  rw [Set.ncard_union_eq dis] at u
  rw [overlap,rank_univ]
  omega

theorem both : Both := by
  intro E M C _ _ _ U t s f h
  refine ⟨primal h,?_⟩
  intro A B dis
  rw [dual_eq _ _ _ (dis.preimage t),dual_eq _ _ _ (dis.preimage s),
    ← Set.preimage_union,← Set.preimage_union]
  have privateParts := privateRank _ _ (pieces_independent U t) Aᶜ Bᶜ
  rw [← Set.compl_inter,Set.disjoint_iff_inter_eq_empty.mp dis,Set.compl_empty,
    ← Set.compl_union] at privateParts
  have left := QuotientDevice.rank U t s f h Aᶜ
  have right := QuotientDevice.rank U t s f h Bᶜ
  have outer := QuotientDevice.rank U t s f h (A ∪ B)ᶜ
  have all := QuotientDevice.rank U t s f h Set.univ
  simp only [Set.preimage_compl,Set.preimage_univ] at left right outer all privateParts
  omega

end GroupOptimization.GeneralDeltaIP.QuotientDevice
