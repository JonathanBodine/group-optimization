import GeneralDeltaChallenges.EnvelopeGuess
import GeneralDeltaIP.EnvelopeSlices.Results
import Mathlib.Combinatorics.Pigeonhole

namespace GroupOptimization.GeneralDeltaIP.Envelope

open Finset Matrix Module Subdivision BinaryCode
open scoped Classical

theorem five : Five := by
  intro r n A v x agree small load
  refine ⟨fun i ↦ takeKeys A (x i),small,?_⟩
  funext j
  let y := fun i ↦ (takeKeys A (x i) ᵥ* basis A) j
  have same (i) (zero : x i j = 0) : y i = v j := by
    have eq : x i j - y i = v j := congrFun (agree i) j
    exact (by decide : ∀ a b d : ZMod 2, a - b = d → a = 0 → b = d) _ _ _ eq zero
  change (if 3 ≤ #{i | y i ≠ 0} then 1 else 0) = v j
  by_cases hv : v j = 0
  · have le : #{i | y i ≠ 0} ≤ 2 := by
      refine le_trans (card_le_card ?_) (load j)
      intro i hi
      exact mem_filter.mpr ⟨mem_univ _,fun z ↦ (mem_filter.mp hi).2 ((same i z).trans hv)⟩
    rw [ite_eq_right (by omega),hv]
  · have count := card_filter_add_card_filter_not (s := univ) (fun i ↦ x i j ≠ 0)
    rw [card_univ,Fintype.card_fin] at count
    have le : 3 ≤ #{i | y i ≠ 0} := by
      refine le_trans ?_ (card_le_card (s := univ.filter (fun i ↦ ¬ x i j ≠ 0)) ?_)
      · have := load j
        omega
      · intro i hi
        have eq := same i (not_not.mp (mem_filter.mp hi).2)
        exact mem_filter.mpr ⟨mem_univ _,eq.symm ▸ hv⟩
    rw [ite_eq_left le]
    exact (by decide : ∀ d : ZMod 2, d ≠ 0 → 1 = d) _ hv

theorem lightBound_of (out : Outside) : LightBound := by
  intro r n m A a c W S h cuts
  let x := fun i ↦ diff (ZMod 2) a c (h i)
  let tag : ↥S → ↥(miss A W) := fun i ↦
    ⟨delta A (x i),x i,⟨h i,rfl⟩,rfl⟩
  by_contra! big
  have size : (univ : Finset ↥(miss A W)).card * 4 < (light A a c h).card := by
    rw [card_univ,Module.card_eq_pow_finrank (K := ZMod 2),ZMod.card,mul_comm]
    exact big
  obtain ⟨v,_,many⟩ := exists_lt_card_fiber_of_mul_lt_card_of_maps_to
    (f := tag) (fun _ _ ↦ mem_univ _) size
  obtain ⟨F,sub,num⟩ := exists_subset_card_eq (Nat.succ_le_of_lt many)
  let p := F.orderEmbOfFin num
  have mem (i : Fin 5) : p i ∈ light A a c h ∧ tag (p i) = v :=
    mem_filter.mp (sub (F.orderEmbOfFin_mem num i))
  have eq (i) : delta A (x (p i)) = v.val := congrArg Subtype.val (mem i).2
  have guessed : guess A v.val := by
    refine five A v.val (fun i ↦ x (p i)) eq (fun i ↦ (mem_filter.mp (mem i).1).2) ?_
    intro j
    refine le_trans ?_ (sliceLoad a c S h cuts j)
    exact card_le_card_of_injOn p (fun i hi ↦ mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hi).2⟩)
      p.injective.injOn
  have denied := out A a c (learned A W) h cuts (p 0)
  apply denied
  rw [show delta A (diff (ZMod 2) a c (h (p 0))) = v.val from eq 0]
  exact Submodule.subset_span ⟨v.property,guessed⟩

end GroupOptimization.GeneralDeltaIP.Envelope
