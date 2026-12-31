import GeneralDeltaChallenges.RelationExchange
import GeneralDeltaIP.GroupLaws.Bump

/-! # Collapsing after a transfer between groups

The parity of the transferred subset gives the correction coefficient
for a pair joining its old group to its new group.
-/

namespace GroupOptimization.GeneralDeltaIP.Relations.Regroup

open Finset Function Block
open scoped Classical

variable {M I : Type} [Fintype M] {F : Set M} {a b : M} {g : M → I} {i : I}

theorem parity_single (F : Set M) (a : M) (t : ZMod 2) :
    parity F (Pi.single a t) = if a ∈ F then t else 0 := by
  change (∑ j ∈ F.toFinset, (Pi.single a t : Bits M) j) = _
  simp [Pi.single_apply]

theorem crosses (ha : a ∈ F) (hb : b ∉ F) : parity F (pair a b) = 1 := by
  rw [pair,map_add,parity_single,parity_single,ite_eq_left ha,ite_eq_right hb,add_zero]

theorem corrected (sub : F ⊆ fiber g i) (ha : a ∈ F) (b : M) (z : Bits M) :
    collapse (transfer g F (g b)) z = collapse g (z - parity F z • pair a b) := by
  have step (k : M) (t : ZMod 2) :
      collapse (transfer g F (g b)) (Pi.single k t) =
        collapse g (Pi.single k t) - parity F (Pi.single k t) • collapse g (pair a b) := by
    rw [collapse_single,collapse_single,parity_single,collapse_pair]
    by_cases hk : k ∈ F
    · have eq : g k = g a := (show g k = i from sub hk).trans (show g a = i from sub ha).symm
      rw [transfer,ite_eq_left hk,ite_eq_left hk,eq]
      rcases (by decide : ∀ t : ZMod 2, t = 0 ∨ t = 1) t with rfl|rfl
      · simp
      rw [one_smul,pair,eq_sub_iff_add_eq,add_left_comm]
      have zero : (Pi.single (g b) 1 : Bits I) + Pi.single (g b) 1 = 0 :=
        funext fun _ ↦ CharTwo.add_self_eq_zero _
      rw [zero,add_zero]
    rw [transfer,ite_eq_right hk,ite_eq_right hk,zero_smul,sub_zero]
  have sum : z = ∑ k, (Pi.single k (z k) : Bits M) := by
    funext j
    simp [Finset.sum_apply,Pi.single_apply]
  rw [map_sub,map_smul,sum,map_sum,map_sum,map_sum,sum_smul,← sum_sub_distrib]
  exact sum_congr rfl fun k _ ↦ step k _

omit [Fintype M] in
theorem onto (prop : proper g i F) (surj : Surjective g) (j : I) :
    Surjective (transfer g F j) := by
  intro k
  by_cases ki : k = i
  · obtain ⟨m,hm,out⟩ := Set.not_subset.mp prop.2.2
    exact ⟨m,(ite_eq_right out).trans ((show g m = i from hm).trans ki.symm)⟩
  obtain ⟨m,rfl⟩ := surj k
  exact ⟨m,ite_eq_right (fun h ↦ ki (prop.2.1 h))⟩

theorem all_active {E : Type} (L : Rel E M) (C : Space I) (surj : Surjective g)
    (full : ∀ i, ∃ c ∈ C, c i ≠ 0)
    (lift : ∀ z, collapse g z ∈ C → ∃ x ∈ L, marks E M x = z) :
    active L = Set.univ := by
  apply Set.eq_univ_of_forall
  intro m
  obtain ⟨c,hc,nz⟩ := full (g m)
  choose h inv using surj
  let f := update h (g m) m
  have left : LeftInverse g f := by
    intro j
    by_cases eq : j = g m
    · simp [f,eq]
    rw [show f j = h j from update_of_ne eq ..,inv]
  let z := (Set.range f).indicator (c ∘ g)
  have eq : collapse g z = c := by
    funext i
    rw [collapse_apply,sum_eq_single_of_mem (f i) (Set.mem_toFinset.mpr (left i))]
    · simp [z,left i]
    intro u hu ne
    refine Set.indicator_of_notMem ?_ _
    rintro ⟨k,rfl⟩
    exact ne (congrArg f ((left k).symm.trans (Set.mem_toFinset.mp hu)))
  obtain ⟨x,hx,hz⟩ := lift z (eq.symm ▸ hc)
  have hit : m ∈ Set.range f := ⟨g m,update_self ..⟩
  exact ⟨x,hx,((congrFun hz m).trans (Set.indicator_of_mem hit _)).trans_ne nz⟩

end GroupOptimization.GeneralDeltaIP.Relations.Regroup
