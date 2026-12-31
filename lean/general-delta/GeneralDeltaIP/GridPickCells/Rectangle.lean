import GeneralDeltaChallenges.GridBipartite
import Mathlib.Combinatorics.Pigeonhole

/-! # A monochromatic rectangle in a coloring of ordered pairs -/

namespace GroupOptimization.GeneralDeltaIP.Grid

open Finset
open scoped Classical

private theorem single_color {T K : Type} [Fintype T] [Fintype K] [Nonempty K]
    (P : Set T) (color : T → K) (d : ℕ) (many : Fintype.card K * d ≤ P.ncard) :
    ∃ A ⊆ P, A.ncard = d ∧ ∃ i, ∀ x ∈ A, color x = i := by
  have size : (univ : Finset K).card * d ≤ P.toFinset.card := by
    rw [Set.toFinset_card,← Nat.card_eq_fintype_card,Nat.card_coe_set_eq,card_univ]
    exact many
  obtain ⟨i,_,large⟩ := exists_le_card_fiber_of_mul_le_card_of_maps_to
    (f := color) (fun _ _ ↦ mem_univ _) univ_nonempty size
  obtain ⟨A,sub,num⟩ := exists_subset_card_eq large
  exact ⟨A,fun _ hx ↦ Set.mem_toFinset.mp (mem_filter.mp (sub hx)).1,
    (Set.ncard_coe_finset _).trans num,i,fun _ hx ↦ (mem_filter.mp (sub hx)).2⟩

theorem rectangle : Rectangle := by
  intro a l r pos _ _
  let _ : Nonempty (Fin a) := ⟨⟨0,pos⟩⟩
  refine ⟨a*l + a^(a*l)*r,?_⟩
  intro T _ P color many
  obtain ⟨X,sub,count⟩ := Set.exists_subset_card_eq (show a*l ≤ P.ncard by omega)
  let vector := fun y (x : X) ↦ color x.val y
  have size : Fintype.card (X → Fin a) * r ≤ (P \ X).ncard := by
    rw [Fintype.card_fun,Fintype.card_fin,← Nat.card_eq_fintype_card,Nat.card_coe_set_eq,count]
    have parts := Set.ncard_inter_add_ncard_sdiff_eq_ncard P X
    rw [Set.inter_eq_right.mpr sub] at parts
    omega
  obtain ⟨B,rest,num,v,agree⟩ := single_color _ vector _ size
  let pick := fun x ↦ if h : x ∈ X then v ⟨x,h⟩ else (⟨0,pos⟩ : Fin a)
  obtain ⟨A,inside,card,i,same⟩ := single_color X pick l (by rw [Fintype.card_fin,count])
  refine ⟨A,inside.trans sub,B,rest.trans Set.sdiff_subset,?_,card,num,i,?_⟩
  · exact Set.disjoint_left.mpr fun _ ha hb ↦ (rest hb).2 (inside ha)
  intro x hx y hy
  have eq := same x hx
  rw [show pick x = v ⟨x,inside hx⟩ from dite_eq_left (inside hx)] at eq
  exact (congrFun (agree y hy) ⟨x,inside hx⟩).trans eq

end GroupOptimization.GeneralDeltaIP.Grid
