import GeneralDeltaChallenges.TerminalTriple
import GeneralDeltaIP.TerminalPivot.Basic

/-! # Preserving traces when three outside columns are replaced by a triangle

Every subspace of the rim is the intersection with the hyperplane
of a span of outside columns. In the line case the two columns whose
sum generates the line suffice.
-/

namespace GroupOptimization.GeneralDeltaIP.Terminal

open Module

namespace RimTrace

variable {K : Type} [AddCommGroup K] [Module (ZMod 2) K]
    {S : Set K} {Q H U V Z : Submodule (ZMod 2) K} {a b : K}

theorem two (ha : a ∉ H) (hb : b ∉ H) (sum : a + b ∈ H) :
    lin ({a} ∪ {b}) ⊓ H = lin {a+b} := by
  apply le_antisymm
  · rintro x ⟨hx,mem⟩
    rw [lin,Submodule.span_union] at hx
    obtain ⟨u,hu,v,hv,rfl⟩ := Submodule.mem_sup.mp hx
    rcases one_point hu with rfl|rfl <;> rcases one_point hv with rfl|rfl
    · rw [zero_add]
      exact Submodule.zero_mem _
    · rw [zero_add] at mem
      exact (hb mem).elim
    · rw [add_zero] at mem
      exact (ha mem).elim
    exact Submodule.mem_span_singleton_self _
  apply Submodule.span_le.mpr
  exact Set.singleton_subset_iff.mpr ⟨Submodule.add_mem _ (Submodule.subset_span (.inl rfl))
    (Submodule.subset_span (.inr rfl)),sum⟩

theorem realize [Fintype K] (triple : Triple S Q H) (sub : Z ≤ rim S H) :
    ∃ T ⊆ outside S H, lin T ⊓ H = Z := by
  by_cases bot : Z = ⊥
  · exact ⟨∅,Set.empty_subset _,by rw [lin,Submodule.span_empty,bot_inf_eq,bot]⟩
  by_cases large : 2 ≤ rk Z
  · have eq := Submodule.eq_of_le_of_finrank_le sub (triple.plane.trans_le large)
    exact ⟨outside S H,Set.Subset.rfl,eq.symm⟩
  obtain ⟨x,hx,nx⟩ := Submodule.exists_mem_ne_zero_of_ne_bot bot
  have le : lin {x} ≤ Z := Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hx)
  have dim : rk (lin {x}) = 1 := finrank_span_singleton nx
  have rev : rk Z ≤ rk (lin {x}) := by omega
  have eq := Submodule.eq_of_le_of_finrank_le le rev
  obtain ⟨a,ha,b,hb,rfl⟩ := triple.pairs x (sub hx)
  exact ⟨{a} ∪ {b},Set.union_subset (Set.singleton_subset_iff.mpr ha)
    (Set.singleton_subset_iff.mpr hb),(two ha.2 hb.2 (sub hx).2).trans eq⟩

theorem trim (small : U ≤ H) (pub : Q ≤ H) :
    (U ⊔ V) ⊓ Q = (U ⊔ (V ⊓ H)) ⊓ Q := by
  refine le_antisymm ?_ (inf_le_inf_right _ (sup_le_sup_left inf_le_left _))
  rintro x ⟨hx,mem⟩
  obtain ⟨u,hu,v,hv,rfl⟩ := Submodule.mem_sup.mp hx
  exact ⟨Submodule.mem_sup.mpr ⟨u,hu,v,⟨hv,(H.add_mem_iff_right (small hu)).mp
    (pub mem)⟩,rfl⟩,mem⟩

end RimTrace

theorem triangleTraces : TriangleTraces := by
  intro K _ _ _ M _ S Q H t triple tr D sub
  let U := D ∩ (S ∩ (H : Set K))
  let V := D ∩ (rim S H : Set K)
  have split : D = U ∪ V := by
    exact Set.Subset.antisymm (fun _ h ↦ (sub h).elim (fun k ↦ .inl ⟨h,k⟩)
      (fun k ↦ .inr ⟨h,k⟩)) (Set.union_subset Set.inter_subset_left Set.inter_subset_left)
  have small : lin U ≤ H := Submodule.span_le.mpr fun _ h ↦ h.2.2
  have inside : lin V ≤ rim S H := Submodule.span_le.mpr Set.inter_subset_right
  obtain ⟨T,ht,eq⟩ := RimTrace.realize triple inside
  have same : lin D ⊓ Q = lin (U ∪ T) ⊓ Q := by
    rw [split,lin,Submodule.span_union,lin,Submodule.span_union]
    exact (congrArg (fun W ↦ (lin U ⊔ W) ⊓ Q) eq.symm).trans
      (RimTrace.trim small triple.public_le).symm
  rw [same]
  exact tr _ (Set.union_subset (fun _ h ↦ h.2.1) (ht.trans Set.sdiff_subset))

end GroupOptimization.GeneralDeltaIP.Terminal
