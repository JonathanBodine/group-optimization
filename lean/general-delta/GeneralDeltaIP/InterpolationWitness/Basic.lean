import GeneralDeltaChallenges.InterpolationTruncate
import GeneralDeltaIP.InterpolationCounts.Results

/-! # Combining the tests for all candidate generator lists -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Interpolation

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Block PairRepair

variable {I J E M L : Type} {A B C O K : Set I} {D R S T : Set J}
    {x y z : Bits I} {m n k r s t b : ℕ} {f g : J → Bits I} {U V W : Space I}

theorem rowWitness_of_tests (sep : FarOrCover) (basis : CoverBasis) (local' : LocalWitness) :
    RowWitness := by
  intro I J _ _ f D k failed
  rcases sep f D Set.univ k with ⟨R,sub,card,miss⟩ | ⟨F,zero,size,cover⟩
  · exact ⟨R,sub,card.trans (Nat.le_add_right ..),miss⟩
  let L := Fin k → F
  let v : L → Fin k → Bits I := fun t i ↦ (t i).val
  choose R sub num block using fun t : L ↦ local' f D _ k failed (6*k) (v t)
  let W := ⋃ t ∈ (Set.univ : Set L), R t
  have incl : W ⊆ D := Set.iUnion₂_subset fun t _ ↦ sub t
  refine ⟨W,incl,?_,?_⟩
  · have count := unionBound Set.univ R _ (fun t _ ↦ num t)
    have c : (Set.univ : Set L).ncard = F.ncard ^ k := by
      rw [Set.ncard_univ,Nat.card_eq_fintype_card,Fintype.card_fun,Fintype.card_fin,
        ← Nat.card_eq_fintype_card,Nat.card_coe_set_eq]
    rw [c] at count
    exact count.trans ((Nat.mul_le_mul_right _ (Nat.pow_le_pow_left size k)).trans
      (Nat.le_add_left ..))
  intro fit
  obtain ⟨t,w,mem,small,valid⟩ := basis f W k F zero (fun i hi ↦ cover i (incl hi)) fit
  let l : L := fun i ↦ ⟨t i,mem i⟩
  exact block l w small (valid.restrict (Set.subset_iUnion₂_of_subset l
    (Set.mem_univ l) Set.Subset.rfl))

theorem smallWitness_of_rows (rows' : RowWitness) (pick : TruncateExists)
    (restore : RestoreColumns) : SmallWitness := by
  intro I J _ _ f D k fail
  obtain ⟨R,sub,num,miss⟩ := rows' f D k (mt (costFull f D k).mp fail)
  obtain ⟨A,tr,count⟩ := pick f R
  refine ⟨R,sub,num,A,count.trans ?_,mt (restore f R A k tr) miss⟩
  unfold columnBound
  gcongr

end GroupOptimization.GeneralDeltaIP.Interpolation
