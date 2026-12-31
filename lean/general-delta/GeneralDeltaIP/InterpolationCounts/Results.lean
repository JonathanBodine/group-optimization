import GeneralDeltaChallenges.InterpolationLocal

/-! # Counting predicted rows and the union of a family of tests -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Interpolation

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Block PairRepair

variable {I J E M L : Type} {A B C O K : Set I} {D R S T : Set J}
    {x y z : Bits I} {m n k r s t b : ℕ} {f g : J → Bits I} {U V W : Space I}

theorem unionBound : UnionBound := by
  intro I J _ _ A F b
  induction A, A.toFinite using Set.Finite.induction_on with
  | empty => simp
  | @insert i A fresh _ ih =>
    intro small
    have eq : (⋃ a ∈ insert i A, F a) = F i ∪ (⋃ a ∈ A, F a) := by
      ext j
      simp
    rw [eq,Set.ncard_insert_of_notMem fresh,Nat.succ_mul,add_comm]
    exact (Set.ncard_union_le _ _).trans (Nat.add_le_add (small i (Set.mem_insert _ _))
      (ih (fun j hj ↦ small j (Set.mem_insert_of_mem _ hj))))

theorem codeRank : CodeRank := by
  intro I _ k v
  have le : finrank (ZMod 2) (codes v) ≤ k := by
    unfold codes
    refine (finrank_span_le_ncard _ (Set.toFinite _)).trans ?_
    rw [← Set.image_univ]
    refine le_trans Set.ncard_image_le ?_
    rw [Set.ncard_univ,Nat.card_fin]
  refine ⟨le,?_⟩
  rw [Module.card_eq_pow_finrank (K := ZMod 2),ZMod.card]
  exact Nat.pow_le_pow_right (by decide) le

theorem costFull : CostFull := by
  intro I J _ _ f D k
  simp only [cost,fits,size,Set.inter_univ,editRows,wt]

theorem fits.restrict (h : fits f D C V) (sub : R ⊆ D) : fits f R C V :=
  fun i hi ↦ h i (sub hi)

theorem cost.restrict (h : cost f D C k) (sub : R ⊆ D) : cost f R C k := by
  obtain ⟨F,dim,fit⟩ := h
  exact ⟨F,dim,fit.restrict sub⟩

theorem cost.raise (h : cost f D C k) (le : k ≤ r) : cost f D C r := by
  obtain ⟨F,dim,fit⟩ := h
  exact ⟨F,dim.trans le,fit⟩

end GroupOptimization.GeneralDeltaIP.Interpolation
