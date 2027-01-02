import Challenges.DeltaModularIP.Shared.Matroids
import Challenges.DeltaModularIP.Shared.ReadoutBounds
import GroupOptimization.DeltaModularIP.Defs
import GroupOptimization.DeltaModularIP.Shared.CoordinateMinors

noncomputable section

namespace GroupOptimization.DeltaModularIP

open Module Matrix Function GroupSFM.Machine
open scoped Classical
open GroupOptimization.DeltaModularIP renaming pin → pinned
open BinaryReduction

variable {E : Type} [Fintype E]

open Shared

section PackingSelection

open Finset

theorem layersAndPacking_aux_select {m : ℕ} {I C : Type} [LinearOrder I] [Fintype C] [Nonempty C]
    (s : Finset I) (f : I → C) (size : Fintype.card C * m ≤ s.card) :
    ∃ (c : C) (g : Fin m ↪o I), ∀ i, g i ∈ s ∧ f (g i) = c := by
  obtain ⟨c,_,large⟩ := exists_le_card_fiber_of_mul_le_card_of_maps_to
    (s := s) (f := f) (fun _ _ ↦ mem_univ _) univ_nonempty (by simpa using size)
  obtain ⟨a,sub,card⟩ := exists_subset_card_eq large
  exact ⟨c,a.orderEmbOfFin card,fun i ↦ mem_filter.mp (sub (a.orderEmbOfFin_mem card i))⟩

theorem layersAndPacking_aux_thin {I C : Type} [LinearOrder I] [Fintype C] [Nonempty C]
    (f : I → I → C) (m : ℕ) (s : Finset I)
    (size : (Fintype.card C + 1)^m ≤ s.card) :
    ∃ (g : Fin m → I) (c : Fin m → C), StrictMono g ∧ (∀ i, g i ∈ s) ∧
      ∀ i j, i < j → f (g i) (g j) = c i := by
  induction m generalizing s with
  | zero => exact ⟨Fin.elim0,Fin.elim0,fun {i} ↦ i.elim0,fun i ↦ i.elim0,fun i ↦ i.elim0⟩
  | succ m ih =>
    let q := Fintype.card C
    have hs : s.Nonempty := card_pos.mp ((pow_pos (Nat.succ_pos q) _).trans_le size)
    let a := s.min' hs
    have ha : a ∈ s := min'_mem s hs
    have large : Fintype.card C * (q + 1)^m ≤ (s.erase a).card := by
      rw [card_erase_of_mem ha]
      rw [pow_succ',Nat.add_mul,one_mul] at size
      have pos : 0 < (q+1)^m := pow_pos (Nat.succ_pos q) m
      change q * (q+1)^m + (q+1)^m ≤ _ at size
      change q * (q+1)^m ≤ _
      omega
    obtain ⟨b,_,hb⟩ := exists_le_card_fiber_of_mul_le_card_of_maps_to
      (s := s.erase a) (f := f a) (fun _ _ ↦ mem_univ _) univ_nonempty (by simpa using large)
    obtain ⟨g,c,hg,mem,col⟩ := ih _ hb
    have sub (i) := mem_filter.mp (mem i)
    have lo (i) : a < g i :=
      lt_of_le_of_ne (min'_le _ _ (mem_erase.mp (sub i).1).2) (mem_erase.mp (sub i).1).1.symm
    refine ⟨Fin.cons a g,Fin.cons b c,?_,?_,?_⟩
    · intro i j hij
      cases j using Fin.cases with
      | zero => exact (not_lt.mpr (Fin.zero_le _) hij).elim
      | succ j =>
        cases i using Fin.cases with
        | zero => exact lo j
        | succ i => exact hg (Fin.succ_lt_succ_iff.mp hij)
    · intro i
      cases i using Fin.cases with
      | zero => exact ha
      | succ i => exact (mem_erase.mp (sub i).1).2
    · intro i j hij
      cases j using Fin.cases with
      | zero => exact (not_lt.mpr (Fin.zero_le _) hij).elim
      | succ j =>
        cases i using Fin.cases with
        | zero => exact (sub j).2
        | succ i => exact col _ _ (Fin.succ_lt_succ_iff.mp hij)

end PackingSelection
end GroupOptimization.DeltaModularIP
end
