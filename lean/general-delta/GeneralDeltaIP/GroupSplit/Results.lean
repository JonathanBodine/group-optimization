import GeneralDeltaChallenges.RelationReduced
import GeneralDeltaIP.PairGeneration.Results

/-! # Restoring a summand with small elementary readings

Adjoin the enlarged section to the original relation after pinning H
again. Every elementary word then belongs to one of the two summands.
-/

namespace GroupOptimization.GeneralDeltaIP.Relations

open Function Block Wing Module

namespace Restore

variable {I : Type} {T W : Space I} {H : Set I} {x : Bits I}

theorem smaller (hx : Pair.Elementary T x) (le : W ≤ T) (mem : x ∈ W) :
    Pair.Elementary W x :=
  ⟨mem,hx.2.1,fun y hy ↦ hx.2.2 y (le hy)⟩

theorem either (stable : ∀ y ∈ T, H.indicator y ∈ T) (le : center T H ≤ W)
    (hx : Pair.Elementary (T ⊔ center W H) x) :
    (Pair.Elementary T x ∧ support x ⊆ H) ∨ Pair.Elementary W x := by
  obtain ⟨y,hy,v,hv,eq⟩ := Submodule.mem_sup.mp hx.1
  have same (i : I) (hi : i ∈ H) : x i = y i := by
    rw [← eq,Pi.add_apply,(mem_center_iff.mp hv).2 i hi,add_zero]
  by_cases zero : H.indicator y = 0
  · right
    have pin : y ∈ center T H := mem_center_iff.mpr ⟨hy,fun i hi ↦
      (Set.indicator_of_mem hi y).symm.trans (congrFun zero i)⟩
    have mem : x ∈ center W H := by
      rw [← eq]
      exact (center W H).add_mem ⟨le pin,pin.2⟩ hv
    exact Generation.unpin (smaller hx le_sup_right mem)
  have sub : support (H.indicator y) ⊆ support x := by
    intro i hi
    have inside : i ∈ H := Set.support_indicator_subset hi
    rw [mem_support,same _ inside]
    exact fun h ↦ hi ((Set.indicator_of_mem inside y).trans h)
  have rev := hx.2.2 _ (Submodule.mem_sup_left (stable y hy)) zero sub
  have inside : support x ⊆ H := rev.trans (Set.support_indicator_subset ..)
  have equal : x = H.indicator y := by
    funext i
    by_cases hi : i ∈ H
    · rw [Set.indicator_of_mem hi,same _ hi]
    rw [Set.indicator_of_notMem hi]
    exact by_contra fun ne ↦ hi (inside ne)
  exact .inl ⟨smaller hx le_sup_left (equal.symm ▸ stable y hy),inside⟩

end Restore

theorem Repaired.restore {E M : Type} [Fintype E] [Fintype M] {T : Rel E M}
    {H : Set (E ⊕ M)} {k : ℕ} (repair : Repaired (center T H) k)
    (stable : ∀ y ∈ T, H.indicator y ∈ T)
    (small : ∀ x, Pair.Elementary T x → support x ⊆ H → wt (marks E M x) ≤ 2) :
    Repaired T k := by
  obtain ⟨W,le,cost,gen⟩ := repair
  refine ⟨T ⊔ center W H,le_sup_left,?_,(pairCriterion _).mpr ?_⟩
  · have shared : center T H ≤ T ⊓ center W H := fun _ hx ↦ ⟨hx.1,le hx,hx.2⟩
    have bound := (Submodule.finrank_mono (show center W H ≤ W from inf_le_left)).trans
      (cost.trans (Nat.add_le_add_right (Submodule.finrank_mono shared) k))
    apply Nat.le_of_add_le_add_right (b := finrank (ZMod 2) ↥(T ⊓ center W H))
    rw [Submodule.finrank_sup_add_finrank_inf_eq,add_assoc,add_comm k]
    exact Nat.add_le_add_left bound _
  intro x hx
  rcases Restore.either stable le hx with ⟨elem,sub⟩|elem
  · exact small x elem sub
  exact (pairCriterion W).mp gen x elem

theorem splitOff : SplitOff := by
  intro E M I _ _ _ T L s r g C _ H _ stable small k repair
  exact repair.restore stable small

end GroupOptimization.GeneralDeltaIP.Relations
