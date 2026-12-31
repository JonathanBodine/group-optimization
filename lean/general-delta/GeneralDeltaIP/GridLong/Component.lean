import GeneralDeltaChallenges.GridLong
import GeneralDeltaIP.GridSelect.Dual
import GeneralDeltaIP.TangleClosure.Cut

/-! # The component containing most of the balanced sample -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Grid

open Finset Matrix Module Binary Function Relations Mark Block
open scoped Classical

variable {E : Type} [Fintype E] {U : Space E} {A B W S : Set E} {p k : ℕ}

omit [Fintype E] in
theorem rank_cut (U : Space E) (A : Set E) :
    overlap U A Aᶜ = cutOrder U A := by
  rw [overlap,Set.union_compl_self,rank_univ]
  rfl

theorem cut_add_nullity (U : Space E) (A : Set E) :
    cutOrder U A + nullity U A = rk (dual U) A := by
  rw [← rank_cut,overlap_add_nullity]

theorem find_circuit (h : rk U S < S.ncard) : ∃ C ⊆ S, Circuit U C := by
  let F := {C | C ⊆ S ∧ rk U C < C.ncard}
  obtain ⟨C,⟨sub,dep⟩,minC⟩ :=
    Set.exists_min_image F Set.ncard F.toFinite ⟨S,Set.Subset.rfl,h⟩
  refine ⟨C,sub,dep,fun D d ↦ le_antisymm (Capacity.card _ _) ?_⟩
  exact le_of_not_gt fun bad ↦ (Set.ncard_lt_ncard d).not_ge (minC D ⟨d.1.trans sub,bad⟩)

theorem ConnectedPart.longest (h : ConnectedPart U A) (big : 2 ≤ A.ncard) :
    ∃ C ⊆ A, Circuit U C ∧ 2 ≤ C.ncard ∧
      ∀ D ⊆ A, Circuit U D → D.ncard ≤ C.ncard := by
  obtain ⟨x,xA⟩ := (Set.ncard_pos A.toFinite).mp (by omega)
  have s := Set.singleton_subset_iff.mpr xA
  have one := Set.ncard_singleton x
  have pos := h.2 {x} ⟨s,fun le ↦ by have := Set.ncard_le_ncard le; omega⟩ ⟨x,rfl⟩
  have le := Linking.mono (dual U) s
  rw [← cut_add_nullity,← cut_add_nullity,h.1] at le
  obtain ⟨D,d,c⟩ := find_circuit (U := U) (S := A) (by unfold nullity at le; omega)
  let F := {C | C ⊆ A ∧ Circuit U C}
  obtain ⟨C,⟨sub,circ⟩,maxC⟩ :=
    Set.exists_max_image F Set.ncard F.toFinite ⟨D,d,c⟩
  refine ⟨C,sub,circ,?_,fun B b i ↦ maxC B ⟨b,i⟩⟩
  by_contra! small
  have cp := h.2 C ⟨sub,fun le ↦ by have := Set.ncard_le_ncard le; omega⟩ circ.nonempty
  have rank : cutOrder U C ≤ rk U C := cutOrder_le_finrank_project _ _
  have := circ.dep
  omega

theorem Balanced.majority (bal : Balanced U W p k) (kp : 0 < k) (many : 3*p ≤ W.ncard)
    (cut : cutOrder U S = 0) (large : p ≤ (W ∩ S).ncard) :
    2*p < (W ∩ S).ncard := by
  have eq := Set.ncard_inter_add_ncard_sdiff_eq_ncard W S
  by_contra! no
  have := bal S large (by omega)
  omega

theorem Balanced.component (bal : Balanced U W p k) (kp : 0 < k) (many : 3*p ≤ W.ncard)
    (cut : cutOrder U A = 0) (large : p ≤ (W ∩ A).ncard) :
    ∃ B ⊆ A, ConnectedPart U B ∧ 2*p < (W ∩ B).ncard := by
  let F := {B | B ⊆ A ∧ cutOrder U B = 0 ∧ p ≤ (W ∩ B).ncard}
  obtain ⟨B,⟨sub,zero,big⟩,least⟩ :=
    Set.exists_min_image F Set.ncard F.toFinite ⟨A,Set.Subset.rfl,cut,large⟩
  have high := bal.majority kp many zero big
  refine ⟨B,sub,⟨zero,?_⟩,high⟩
  intro S ss ne
  by_contra! bad
  have low : (W ∩ S).ncard < p := lt_of_not_ge fun count ↦
    (Set.ncard_lt_ncard ss).not_ge
      (least S ⟨ss.1.trans sub,Nat.eq_zero_of_le_zero bad,count⟩)
  have z : cutOrder U (B \ S) = 0 := by
    have := cutOrder_diff_le U B S
    omega
  have count : p ≤ (W ∩ (B \ S)).ncard := by
    have eq := Set.ncard_inter_add_ncard_sdiff_eq_ncard (W ∩ B) S
    rw [Set.inter_assoc,Set.inter_eq_right.mpr ss.1] at eq
    have : W ∩ (B \ S) = (W ∩ B) \ S := by ext; simp; tauto
    rw [this]
    omega
  have strict : B \ S ⊂ B := by
    obtain ⟨x,xS⟩ := ne
    exact ⟨Set.sdiff_subset,fun le ↦ (le (ss.1 xS)).2 xS⟩
  exact (Set.ncard_lt_ncard strict).not_ge (least _ ⟨strict.1.trans sub,z,count⟩)

end GroupOptimization.GeneralDeltaIP.Grid
