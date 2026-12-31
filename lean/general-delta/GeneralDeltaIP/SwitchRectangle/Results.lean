import GeneralDeltaChallenges.SwitchLists
import Mathlib.Combinatorics.Pigeonhole

/-! # Stabilizing two tables on a rectangle -/

namespace GroupOptimization.GeneralDeltaIP.Switch

open Finset Relations
open scoped Classical

private theorem constant_sample {C : Type} [Fintype C] [Nonempty C] (m : ℕ)
    (f : Fin (Fintype.card C * m) → C) :
    ∃ a : Fin m ↪o Fin (Fintype.card C * m), ∃ c, ∀ i, f (a i) = c := by
  have size : (univ : Finset C).card * m ≤
      (univ : Finset (Fin (Fintype.card C * m))).card := by simp
  obtain ⟨c,_,large⟩ := exists_le_card_fiber_of_mul_le_card_of_maps_to
    (f := f) (fun _ _ ↦ mem_univ _) univ_nonempty size
  obtain ⟨S,sub,num⟩ := exists_subset_card_eq large
  exact ⟨S.orderEmbOfFin num,c,fun i ↦ (mem_filter.mp (sub (S.orderEmbOfFin_mem num i))).2⟩

/-- First freeze the entire left table as the second index varies.
Then freeze the right table restricted to the selected second indices. -/
theorem rectangle : Rectangle := by
  intro m
  let p := Fintype.card (Fin m → Bits (Fin m)) * m
  let q := Fintype.card (Fin p → Bits (Fin p)) * m
  refine ⟨p,q,?_⟩
  intro A B
  obtain ⟨b,U,left⟩ := constant_sample m (fun j i ↦ A i j)
  obtain ⟨a,Y,right⟩ := constant_sample m (fun i j l ↦ B i (b j) (b l))
  exact ⟨a,b,fun i l ↦ U (a i) (a l),Y,a.injective,b.injective,
    fun i j l ↦ congrFun (congrFun (left j) (a i)) (a l),
    fun i j l ↦ congrFun (congrFun (right i) j) l⟩

end GroupOptimization.GeneralDeltaIP.Switch
