import GeneralDeltaChallenges.GridReserve
import GeneralDeltaIP.GridBase.Basic
import GeneralDeltaIP.GridCapacity.Results

/-! # Contracting surplus terminals while retaining a specified link -/

namespace GroupOptimization.GeneralDeltaIP.Grid

open Relations Mark Block
open scoped Classical

namespace Reserve

variable {E : Type} [Fintype E] {U : Space E} {J C X : Set E}

/-- Independent labels on both sides of the contraction of J keep J independent. -/
theorem ind (hj : rk U J = J.ncard) (a : rk U C = C.ncard)
    (b : rk (center U J) C = C.ncard) : rk (center U C) J = J.ncard := by
  have left := Outside.pin_rank U C J
  rw [Set.union_comm] at left
  have right := Outside.pin_rank U J C
  omega

theorem skew (hj : rk U J = J.ncard) (a : rk U (X ∪ C) = (X ∪ C).ncard)
    (b : rk (center U J) (X ∪ C) = (X ∪ C).ncard) :
    rk (center U C) (X ∪ J) = rk (center U C) X + J.ncard := by
  have left := Outside.pin_rank U C (X ∪ J)
  rw [Set.union_right_comm] at left
  have right := Outside.pin_rank U J (X ∪ C)
  have := Outside.pin_rank U C X
  omega

theorem twice (U : Space E) (C J X : Set E) :
    rk (center (center U C) J) X + rk (center U J) C = rk (center U J) (X ∪ C) := by
  have a := Outside.pin_rank (center U C) J X
  have b := Outside.pin_rank U C (X ∪ J)
  have c := Outside.pin_rank U C J
  have d := Outside.pin_rank U J C
  have e := Outside.pin_rank U J (X ∪ C)
  rw [Set.union_right_comm] at b
  rw [Set.union_comm] at c
  omega

end Reserve

theorem keepLink : KeepLink := by
  intro E _ U S T J k dis ind link cap
  let L := center U J
  have ls : rk L S = S.ncard := by
    have := Capacity.sub_ind ind (Set.subset_union_left (s := S) (t := T))
    have eq := Outside.pin_rank U J S
    rw [link.left,link.ind] at eq
    exact (Nat.add_right_cancel eq).trans this
  have lt : rk L T = T.ncard := by
    have := Capacity.sub_ind ind (Set.subset_union_right (s := S) (t := T))
    have eq := Outside.pin_rank U J T
    rw [link.right,link.ind] at eq
    exact (Nat.add_right_cancel eq).trans this
  obtain ⟨A,asub,ta,afull,aadd⟩ := rank_extend L T S
  obtain ⟨B,bsub,sb,bfull,badd⟩ := rank_extend L S T
  rw [Set.union_comm T S] at afull
  have ia : rk L (T ∪ A) = (T ∪ A).ncard := by rw [aadd,lt,Set.ncard_union_eq ta]
  have ib : rk L (S ∪ B) = (S ∪ B).ncard := by rw [badd,ls,Set.ncard_union_eq sb]
  let C := A ∪ B
  have cl : rk L C = C.ncard :=
    Capacity.sub_ind ib (Set.union_subset_union asub (Set.Subset.refl _))
  have cu : rk U C = C.ncard := Capacity.sub_ind ind (Set.union_subset_union asub bsub)
  have xc : (S \ A) ∪ C = S ∪ B := by
    rw [show C = A ∪ B from rfl,← Set.union_assoc,Set.sdiff_union_of_subset asub]
  have yc : (T \ B) ∪ C = T ∪ A := by
    rw [show C = A ∪ B from rfl,Set.union_comm A B,← Set.union_assoc,Set.sdiff_union_of_subset bsub]
  have xy : ((S \ A) ∪ (T \ B)) ∪ C = S ∪ T := by
    ext i
    have a := @asub i
    have b := @bsub i
    simp only [C,Set.mem_union,Set.mem_sdiff]
    tauto
  have link' : LinkingSet (center U C) (S \ A) (T \ B) J := by
    refine ⟨link.off.mono_left (Set.union_subset_union Set.sdiff_subset Set.sdiff_subset),
      Reserve.ind link.ind cu cl,Reserve.skew link.ind ?_ ?_,Reserve.skew link.ind ?_ ?_⟩
    · rw [xc]
      exact Capacity.sub_ind ind (Set.union_subset_union (Set.Subset.refl _) bsub)
    · rw [xc]
      exact ib
    · rw [yc,Set.union_comm T A]
      exact Capacity.sub_ind ind (Set.union_subset_union asub (Set.Subset.refl _))
    · rw [yc]
      exact ia
  change rk L S + rk L T - rk L (S ∪ T) = k at cap
  have cx := Set.ncard_inter_add_ncard_sdiff_eq_ncard S A
  have cy := Set.ncard_inter_add_ncard_sdiff_eq_ncard T B
  rw [Set.inter_eq_right.mpr asub] at cx
  rw [Set.inter_eq_right.mpr bsub] at cy
  have cap' : capacity (center U C) (S \ A) (T \ B) J = k := by
    have x := Reserve.twice U C J (S \ A)
    have y := Reserve.twice U C J (T \ B)
    have z := Reserve.twice U C J ((S \ A) ∪ (T \ B))
    rw [xc,← show L = center U J from rfl,bfull] at x
    rw [yc,← show L = center U J from rfl,afull] at y
    rw [xy,← show L = center U J from rfl] at z
    have cc : C.ncard = A.ncard + B.ncard :=
      Set.ncard_union_eq ((dis.mono_left asub).mono_right bsub)
    unfold capacity overlap
    omega
  refine ⟨S \ A,Set.sdiff_subset,T \ B,Set.sdiff_subset,by omega,by omega,?_⟩
  rw [Set.sdiff_sdiff_cancel_left asub,Set.sdiff_sdiff_cancel_left bsub]
  exact ⟨link',cap',cap' ▸ connects_capacity (center U C) (S \ A) (T \ B) J⟩

end GroupOptimization.GeneralDeltaIP.Grid
