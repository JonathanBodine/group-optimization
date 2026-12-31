import GeneralDeltaChallenges.LaminarRun
import GeneralDeltaIP.LaminarDivide.Results
import GeneralDeltaIP.LaminarBasics.Results

/-! # A prefix of the refinement process -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Laminar

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Block PairRepair

variable {I J L K : Type} {A B C D X Y Z : Set I} {P Q : Set (Set I)}
    {R S T : Set J} {f g h : J → Bits I} {i j l : J} {x y z : I} {m n k r t : ℕ}

variable {P' : Set (Set I)}

theorem refines.trans (step : refines f R S P Q) (tail : refines f S T Q P') :
    refines f R T P P' := by
  refine ⟨tail.1.trans step.1,?_⟩
  intro A ha
  obtain ⟨⟨B,hb,ab⟩,lost⟩ := tail.2 A ha
  obtain ⟨⟨C,hc,bc⟩,early⟩ := step.2 B hb
  refine ⟨⟨C,hc,ab.trans bc⟩,?_⟩
  rintro i ⟨hr,off⟩
  by_cases mid : i ∈ S
  · exact lost i ⟨mid,off⟩
  exact (early i ⟨hr,mid⟩).restrict ab

theorem taken.transfer {p : Sample f m n} (h : taken p S Q) (refine' : refines f R S P Q) :
    taken p R P := by
  refine ⟨fun i ↦ refine'.1 (h.1 i),?_,?_⟩
  · intro i
    obtain ⟨A,ha,hx⟩ := Set.mem_sUnion.mp (h.2.1 i)
    obtain ⟨B,hb,ab⟩ := (refine'.2 A ha).1
    exact Set.mem_sUnion_of_mem (ab hx) hb
  intro i j part
  obtain ⟨A,ha,hx,hy⟩ := h.2.2 i j part
  obtain ⟨B,hb,ab⟩ := (refine'.2 A ha).1
  exact ⟨B,hb,ab hx,ab hy⟩

private theorem count_loss [Fintype I] {A B C : Set I} {p : Fin m → I}
    (sub : A \ B ⊆ Set.range p) (card : (B \ C).ncard ≤ m*t) :
    (A \ C).ncard ≤ m*(t+1) := by
  have cover : A \ C ⊆ (B \ C) ∪ Set.range p := by
    rintro x ⟨hx,off⟩
    by_cases h : x ∈ B
    · exact .inl ⟨h,off⟩
    exact .inr (sub ⟨hx,h⟩)
  rw [Nat.mul_succ]
  refine (Set.ncard_le_ncard cover).trans ((Set.ncard_union_le ..).trans (Nat.add_le_add card ?_))
  rw [← Set.image_univ]
  exact le_trans Set.ncard_image_le (by simp)

theorem advance : Advance := by
  intro I J _ _ f m n p R P t split taken'
  have first := refineStep p R P
  constructor
  · rintro ⟨s,old,next⟩
    refine ⟨Fin.cons p s,?_,?_⟩
    · intro i
      cases i using Fin.cases with
      | zero => exact taken'
      | succ i => exact (old i).transfer first
    intro i j lt
    cases j using Fin.cases with
    | zero => exact False.elim ((Fin.not_lt_zero i) lt)
    | succ j =>
      cases i using Fin.cases with
      | zero =>
        exact laterStep p (s j) R (remove p R) P (divide p P) taken'
          ⟨Set.Subset.rfl,fun A ha ↦ ⟨⟨A,ha,Set.Subset.rfl⟩,by simp⟩⟩ (old j)
      | succ i => exact next i j (Fin.succ_lt_succ_iff.mp lt)
  intro S Q stage
  obtain ⟨_,bound,cover⟩ := division p P split
  refine ⟨stage.apart,first.trans stage.fine,?_,?_,?_⟩
  · refine stage.size.trans ((Nat.mul_le_mul_right _ bound).trans_eq ?_)
    rw [pow_succ',Nat.mul_assoc]
  · apply count_loss (p := p.row) _ stage.rows
    rintro i ⟨hi,h⟩
    exact by_contra fun off ↦ h ⟨hi,off⟩
  apply count_loss (p := p.col) _ stage.cols
  rw [cover]
  rintro i ⟨hi,h⟩
  exact by_contra fun off ↦ h ⟨hi,off⟩

end GroupOptimization.GeneralDeltaIP.Laminar
