import GeneralDeltaChallenges.GridFilter
import GeneralDeltaIP.GridReserve.Results
import GeneralDeltaIP.GridShrink.Results
import GeneralDeltaIP.GridPrune.Results

/-! # Shrinking two terminals of joint nullity at most two -/

namespace GroupOptimization.GeneralDeltaIP.Grid

open Binary Relations Mark Block
open scoped Classical

variable {E : Type} [Fintype E] {U : Space E} {C D B : Set E}

/-- A separating cut on the retained labels can be repaired by moving
each omitted terminal to its own side at cost at most one. -/
private theorem retain {t : ℕ} (off : Disjoint C D) (small : ((C ∪ D) \ B).ncard ≤ 2)
    (link : Connects U C D (t+2)) : Connects U (C ∩ B) (D ∩ B) t := by
  intro S left right
  have first : C ⊆ (S ∪ (C \ B)) \ (D \ B) := by
    intro x xc
    refine ⟨?_,fun xd ↦ Set.disjoint_left.mp off xc xd.1⟩
    by_cases xb : x ∈ B
    · exact .inl (left ⟨xc,xb⟩)
    exact .inr ⟨xc,xb⟩
  have second : Disjoint ((S ∪ (C \ B)) \ (D \ B)) D := by
    apply Set.disjoint_left.mpr
    rintro x ⟨(xs|xc),out⟩ xd
    · by_cases xb : x ∈ B
      · exact Set.disjoint_left.mp right xs ⟨xd,xb⟩
      exact out ⟨xd,xb⟩
    exact Set.disjoint_left.mp off xc.1 xd
  have eq : (C ∪ D) \ B = (C \ B) ∪ (D \ B) := by
    ext i
    simp only [Set.mem_sdiff,Set.mem_union]
    tauto
  rw [eq,Set.ncard_union_eq (off.mono Set.sdiff_subset Set.sdiff_subset)] at small
  have := link _ first second
  have := cutOrder_diff_le U (S ∪ (C \ B)) (D \ B)
  have := cutOrder_union_le U S (C \ B)
  have := Many.order_le U (C \ B)
  have := Many.order_le U (D \ B)
  omega

theorem center_eq_of_rank (sub : B ⊆ C) (eq : rk U B = rk U C) :
    center U B = center U C := by
  symm
  apply Submodule.eq_of_le_of_finrank_eq
  · intro x hx
    exact ⟨hx.1,LinearMap.mem_ker.mpr (funext fun i ↦
      congrFun (LinearMap.mem_ker.mp hx.2) ⟨i,sub i.property⟩)⟩
  have h := Padded.dimension U C
  rw [← eq,← Padded.dimension U B] at h
  exact Nat.add_left_cancel h

theorem testShrink : TestShrink := by
  intro E _ U C D t off low link
  obtain ⟨B,sub,_,span,ind⟩ := rank_extend U ∅ (C ∪ D)
  rw [Set.empty_union,Set.empty_union] at span
  rw [Set.empty_union,rank_empty,zero_add] at ind
  have few : ((C ∪ D) \ B).ncard ≤ 2 := by
    have count := Set.ncard_inter_add_ncard_sdiff_eq_ncard (C ∪ D) B
    rw [Set.inter_eq_right.mpr sub] at count
    unfold nullity at low
    omega
  have union : C ∩ B ∪ D ∩ B = B := by
    rw [← Set.union_inter_distrib_right,Set.inter_eq_right.mpr sub]
  obtain ⟨_,_,_,X,x,Y,y,xn,yn,_,_,kept⟩ := pinShrink U (C ∩ B) (D ∩ B) t
    (off.mono Set.inter_subset_left Set.inter_subset_left) (by rwa [union])
    (retain off few link)
  let I := ((C ∩ B) \ X) ∪ ((D ∩ B) \ Y)
  have pins : I ∪ (X ∪ Y) = B := by
    unfold I
    rw [Set.union_union_union_comm,Set.sdiff_union_of_subset x,Set.sdiff_union_of_subset y,union]
  have inside : I ⊆ C ∪ D := Set.subset_union_left.trans (pins.subset.trans sub)
  refine ⟨X,x.trans Set.inter_subset_left,Y,y.trans Set.inter_subset_left,
    I,inside,xn,yn,kept,?_⟩
  rw [← center_union,pins]
  exact center_eq_of_rank sub span

end GroupOptimization.GeneralDeltaIP.Grid
