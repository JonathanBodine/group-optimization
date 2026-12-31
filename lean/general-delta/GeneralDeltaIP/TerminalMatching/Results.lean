import GeneralDeltaChallenges.TerminalMatching
import GeneralDeltaIP.TerminalFollow.Results
import Mathlib.Combinatorics.Hall.Basic

/-! # Matching sources to neighbors outside the prescribed starts

Since each source is its own neighbor, the closed neighborhood contains
the source set. If no set separates, the number of further neighbors pays
for all prescribed starts removed from the closed neighborhood.
-/

namespace GroupOptimization.GeneralDeltaIP.Terminal

open Finset
open scoped Classical

theorem matchAll : MatchAll := by
  intro V _ U N lower
  let F := fun u : U ↦ (N u.val).toFinset
  have hall (S : Finset U) : S.card ≤ (S.biUnion F).card := by
    let X := Subtype.val '' (S : Set U)
    have sub : X ⊆ U := by
      rintro _ ⟨x,_,rfl⟩
      exact x.property
    have incl : hood N X ⊆ (S.biUnion F : Set V) := by
      rintro y ⟨_,⟨x,hx,rfl⟩,hit⟩
      exact mem_biUnion.mpr ⟨x,hx,Set.mem_toFinset.mpr hit⟩
    have bound := (lower X sub).trans (Set.ncard_le_ncard incl)
    unfold X at bound
    rwa [Set.ncard_image_of_injective _ Subtype.val_injective,
      Set.ncard_coe_finset,Set.ncard_coe_finset] at bound
  obtain ⟨f,inj,hit⟩ := (all_card_le_biUnion_card_iff_exists_injective F).mp hall
  let p (x : V) := if h : x ∈ U then f ⟨x,h⟩ else x
  have val (x) (hx : x ∈ U) : p x = f ⟨x,hx⟩ := dite_eq_left hx
  refine ⟨p,?_,fun x hx ↦ by rw [val _ hx]; exact Set.mem_toFinset.mp (hit ⟨x,hx⟩)⟩
  intro x hx y hy eq
  rw [val _ hx,val _ hy] at eq
  exact congrArg Subtype.val (inj eq)

theorem linkOrSeparate : LinkOrSeparate := by
  intro V _ U N T D apart sub loop target
  by_cases sep : Separate U D N
  · exact .inl sep
  let L := fun x ↦ N x \ D
  have hall (X) (xs : X ⊆ U) : X.ncard ≤ (hood L X).ncard := by
    rcases X.eq_empty_or_nonempty with rfl|ne
    · simp
    have incl : X ⊆ hood N X := fun x hx ↦ ⟨x,hx,loop x (xs hx)⟩
    have size : (hood N X \ X).ncard + X.ncard = (hood N X).ncard := by
      rw [← Set.ncard_union_eq Set.disjoint_sdiff_left,Set.sdiff_union_of_subset incl]
    have low : (D ∩ (X ∪ hood N X)).ncard ≤ (hood N X \ X).ncard :=
      le_of_not_gt fun lt ↦ sep ⟨X,xs,ne,lt⟩
    have cover : hood N X ⊆ hood L X ∪ (D ∩ (X ∪ hood N X)) := by
      intro y hy
      by_cases hyD : y ∈ D
      · exact .inr ⟨hyD,.inr hy⟩
      obtain ⟨x,hx,hit⟩ := hy
      exact .inl ⟨x,hx,hit,hyD⟩
    have high := (Set.ncard_le_ncard cover).trans (Set.ncard_union_le _ _)
    omega
  obtain ⟨p,inj,hit⟩ := matchAll U L hall
  exact .inr (follow U N T D p apart sub ⟨inj,fun x hx ↦ (hit x hx).1⟩
    (fun x hx ↦ ⟨target x hx (hit x hx).1,(hit x hx).2⟩))

end GroupOptimization.GeneralDeltaIP.Terminal
