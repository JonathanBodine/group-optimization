import GeneralDeltaChallenges.PruneGrid
import Mathlib.Combinatorics.Pigeonhole

/-! # A monochromatic sample of rows and columns -/

namespace GroupOptimization.GeneralDeltaIP.Prune

open Finset
open scoped Classical

private theorem select {B : Type} [Fintype B] [Nonempty B] {n m : ℕ} (f : Fin n → B)
    (size : Fintype.card B * m ≤ n) :
    ∃ r : Fin m ↪o Fin n, ∃ b : B, ∀ i, f (r i) = b := by
  have count : (univ : Finset B).card * m ≤ (univ : Finset (Fin n)).card := by
    simpa using size
  obtain ⟨b,_,large⟩ := exists_le_card_fiber_of_mul_le_card_of_maps_to
    (f := f) (fun _ _ ↦ mem_univ _) univ_nonempty count
  obtain ⟨S,sub,card⟩ := exists_subset_card_eq large
  exact ⟨S.orderEmbOfFin card,b,fun i ↦ (mem_filter.mp (sub (S.orderEmbOfFin_mem card i))).2⟩

theorem sample : Sample := by
  intro B _ m
  let k := Fintype.card B * (m+1)
  let n := k + Fintype.card (Fin k → B) * (m+1)
  refine ⟨n,?_⟩
  intro z
  let _ : Nonempty B := ⟨z (0,0)⟩
  have le : k ≤ n+1 := (Nat.le_add_right _ _).trans (Nat.le_succ _)
  let first : Fin k ↪o Fin (n+1) := OrderEmbedding.ofStrictMono (Fin.castLE le)
    (fun _ _ h ↦ h)
  let rows (i : Fin (n+1)) (j : Fin k) := z (i,first j)
  obtain ⟨r,v,same⟩ := select (m := m+1) rows
    ((Nat.le_add_left _ k).trans (Nat.le_succ n))
  obtain ⟨s,b,flat⟩ := select (m := m+1) v le_rfl
  exact ⟨r,s.trans first,b,fun i j ↦ (congrFun (same i) (s j)).trans (flat j)⟩

end GroupOptimization.GeneralDeltaIP.Prune
