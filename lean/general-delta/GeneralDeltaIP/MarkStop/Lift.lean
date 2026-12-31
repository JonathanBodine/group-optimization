import GeneralDeltaIP.MarkStop.Move
import GeneralDeltaIP.MarkOrder.Results

/-! # Moving a compressed set without changing the vote -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Mark.Stopping

open Finset Matrix Module Binary Function Block Wing
open scoped Classical

open Majorities Thinning

variable {ι C : Type} {B : Submodule (ZMod 2) (ι → ZMod 2)}
    {X Q H : Set ι} {e : C → Fin 3 → ι}

variable [Fintype ι] [Fintype C] {r : C → Fin 3 → ↥(Q ∪ Xᶜ)}

theorem Fits.bound
    (h : Frame B e) (tag : ∀ c j, (r c j).val = e c j)
    (q : Q ⊆ X) (pins : H ⊆ X \ Q) (ord : Holds B X Q H (cutOrder B X))
    {S : Set ↥(Q ∪ Xᶜ)}
    (fit : Fits (project (center B H) (Q ∪ Xᶜ)) r (Subtype.val ⁻¹' Q) S) :
    2 * min (side r univ S).card (side r univ Sᶜ).card ≤
      cutOrder (project (center B H) (Q ∪ Xᶜ)) S := by
  let D := Q ∪ Xᶜ
  let W := project (center B H) D
  let A := (Subtype.val '' S) ∩ Xᶜ
  let T : Set D := Subtype.val ⁻¹' A
  have mem (i : D) : i ∈ T ↔ i ∈ S ∧ i.val ∈ Xᶜ := by
    change (i.val ∈ Subtype.val '' S ∧ i.val ∈ Xᶜ) ↔ _
    refine and_congr_left' ⟨?_,fun hi ↦ ⟨i,hi,rfl⟩⟩
    rintro ⟨j,hj,eq⟩
    exact (Subtype.ext eq : j = i) ▸ hj
  have left : Knows W S T := fun _ _ z i hi ↦ z i ((mem i).mp hi).1
  have right : Knows W Sᶜ Tᶜ := by
    intro x hx z i hi
    by_cases a : i ∈ S
    · have out : i.val ∉ Xᶜ := fun b ↦ hi ((mem i).mpr ⟨a,b⟩)
      exact fit.1 x hx z i (i.property.resolve_right out)
    exact z i a
  have order : cutOrder B A ≤ cutOrder W S := by
    apply (exteriorOrder B X Q H A q pins ord Set.inter_subset_right).trans
    exact Nat.sub_le_sub_right (Nat.add_le_add left.rank right.rank) _
  have pos (c j) : e c j ∈ A ↔ r c j ∈ S := by
    rw [← tag]
    change r c j ∈ T ↔ _
    rw [mem]
    exact ⟨And.left,fun a ↦ ⟨a,(r c j).property.resolve_left (fit.2 c j a)⟩⟩
  have same : side e univ A = side r univ S := by
    exact filter_congr fun c _ ↦ by simp only [votes,pos]
  have opp : side e univ Aᶜ = side r univ Sᶜ := by
    exact filter_congr fun c _ ↦ by simp only [votes,Set.mem_compl_iff,pos]
  have := h.links A
  rw [same,opp,Nat.add_zero] at this
  exact this.trans order

end GroupOptimization.GeneralDeltaIP.Mark.Stopping
