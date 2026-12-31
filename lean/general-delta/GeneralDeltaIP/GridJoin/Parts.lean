import GeneralDeltaIP.GridJoin.Basic

/-! # The two parts of a dependence across a linking set -/

namespace GroupOptimization.GeneralDeltaIP.Grid.Join

open Binary Relations Mark Block
open scoped Classical

variable {E : Type} [Fintype E] {U : Space E} {J D A C F : Set E}

/-- Maximize the number of labels used among the pins. Toggling any
dependency on those labels shows that at least half of it is used. -/
theorem large (circ : Circuit (center U A) J) (off : Disjoint J A) :
    ∃ D ⊆ A, Dep U (J ∪ D) ∧ ∀ C ⊆ A, Dep U C → C.ncard ≤ 2 * (D ∩ C).ncard := by
  let choices := {D : Set E | D ⊆ A ∧ Dep U (J ∪ D)}
  obtain ⟨D,⟨sub,dep⟩,best⟩ := Set.exists_max_image choices Set.ncard choices.toFinite
    (circ.dependency.unpin off)
  refine ⟨D,sub,dep,?_⟩
  intro C ca c
  have toggled := dep.symmDiff c
  have eq : (J ∪ D) \ C ∪ C \ (J ∪ D) = J ∪ (D \ C ∪ C \ D) := by
    ext i
    have dis : i ∈ J → i ∈ C → False := fun j h ↦ Set.disjoint_left.mp off j (ca h)
    simp only [Set.mem_union,Set.mem_sdiff]
    tauto
  rw [eq] at toggled
  have bound := best _ ⟨Set.union_subset (Set.sdiff_subset.trans sub) (Set.sdiff_subset.trans ca),
    toggled⟩
  have sep : Disjoint (D \ C) (C \ D) := Set.disjoint_left.mpr fun _ h k ↦ h.2 k.1
  rw [Set.ncard_union_eq sep] at bound
  have := Set.ncard_inter_add_ncard_sdiff_eq_ncard D C
  have count := Set.ncard_inter_add_ncard_sdiff_eq_ncard C D
  rw [Set.inter_comm] at count
  omega

/-- The part on a terminal circuit cannot be the whole circuit. Otherwise
subtracting it makes the linking labels dependent over the other terminal. -/
theorem proper (c : Circuit U C) (off : Disjoint J (C ∪ F)) (ne : J.Nonempty)
    (ind : rk U J = J.ncard) (skew : rk U (F ∪ J) = rk U F + J.ncard)
    (sub : D ⊆ C ∪ F) (dep : Dep U (J ∪ D)) : D ∩ C ⊂ C := by
  refine ⟨Set.inter_subset_right,?_⟩
  intro all
  have cd : C ⊆ D := all.trans Set.inter_subset_left
  have rem := dep.sdiff c.dependency (cd.trans Set.subset_union_right)
  have eq : (J ∪ D) \ C = J ∪ (D \ C) := by
    ext i
    have dis : i ∈ J → i ∈ C → False := fun j h ↦ Set.disjoint_left.mp off j (.inl h)
    simp only [Set.mem_union,Set.mem_sdiff]
    tauto
  rw [eq] at rem
  have df : D \ C ⊆ F := fun _ h ↦ (sub h.1).resolve_left h.2
  have zero : overlap U J F = 0 := by
    rw [overlap_comm,overlap_zero_iff,skew,ind]
  have smaller := Nat.eq_zero_of_le_zero
    ((overlap_mono U (show J ⊆ J from Set.Subset.rfl) df).trans_eq zero)
  have bad := (rem.split (off.mono_right (Set.sdiff_subset.trans sub)) smaller).1
  exact ne.ne_empty (no_dep ind Set.Subset.rfl bad)

theorem independent (c : Circuit U C) (f : Circuit U F) (dis : Disjoint C F)
    (zero : overlap U C F = 0) (links : LinkingSet U C F J) (ne : J.Nonempty)
    (sub : D ⊆ C ∪ F) (dep : Dep U (J ∪ D)) : rk U D = D.ncard := by
  have pc := proper c links.off.symm ne links.ind links.right sub dep
  have pf := proper f (by rw [Set.union_comm]; exact links.off.symm) ne links.ind links.left
    (by rw [Set.union_comm]; exact sub) dep
  have sep := (dis.mono_left pc.1).mono_right pf.1
  have smaller := Nat.eq_zero_of_le_zero ((overlap_mono U pc.1 pf.1).trans_eq zero)
  have eq := (overlap_zero_iff _ _ _).mp smaller
  rw [c.minimal _ pc,f.minimal _ pf,← Set.ncard_union_eq sep,
    ← Set.inter_union_distrib_left,Set.inter_eq_left.mpr sub] at eq
  exact eq

end GroupOptimization.GeneralDeltaIP.Grid.Join
