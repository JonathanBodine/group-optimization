import GeneralDeltaChallenges.CliqueVisible
import GeneralDeltaIP.CliqueThroughSlots.Basic

/-! # Locating the surviving contacts of one old cell -/

namespace GroupOptimization.GeneralDeltaIP.Clique.OldCenters

open Relations Function
open scoped Classical

variable {E M : Type} {A : Space E} {tag t : E → E}
    {f : Bits E →ₗ[ZMod 2] Bits M} {O R : Set M} {i e : E}

/-- If all contacts survive, the old cell remains a single piece of any
independent partition of the folded space. -/
theorem whole (comp : Component A (tag ⁻¹' {i})) (sub : boundary A tag f i ⊆ R)
    (dis : Disjoint R O) (pieces : Pieces (fold A f O) t) (he : tag e = i) :
    boundary A tag f i ⊆ boundary (fold A f O) t f (t e) := by
  let S := tag ⁻¹' {i}
  let D := t ⁻¹' {t e}
  have keep (x) (hx : x ∈ privateSpace A tag i) : x ∈ fold A f O := by
    refine ⟨hx.1,LinearMap.mem_ker.mpr ?_⟩
    funext v
    change f x v = 0
    by_contra nz
    exact Set.disjoint_left.mp dis (sub ⟨_,⟨x,hx,rfl⟩,nz⟩) v.property
  have closed : ClosedOn A (S ∩ D) := by
    intro x hx
    have cut : S.indicator x ∈ privateSpace A tag i :=
      Wing.mem_center_iff.mpr ⟨comp.2.1 _ hx,fun _ out ↦ Set.indicator_of_notMem out x⟩
    have eq : (S ∩ D).indicator x = D.indicator (S.indicator x) := by
      funext j
      by_cases hj : j ∈ D <;> simp [Set.indicator,hj]
    rw [eq]
    exact (pieces.1 {t e} _ (keep _ cut)).1
  have eq := comp.2.2 _ Set.inter_subset_left ⟨e,he,rfl⟩ closed
  have inside : S ⊆ D := eq.symm.subset.trans Set.inter_subset_right
  rintro v ⟨y,⟨x,hx,fx⟩,nz⟩
  have mem : x ∈ privateSpace (fold A f O) t (t e) :=
    Pair.mem_onSet.mpr ⟨keep _ hx,(Pair.mem_onSet.mp hx).2.trans inside⟩
  exact ⟨y,⟨x,mem,fx⟩,nz⟩

theorem locate [Fintype E] [Fintype M] {U W : Space E} {k l : ℕ}
    {Q : Set E} {g : Bits E →ₗ[ZMod 2] Bits (Fin k)}
    (disp : SplitDisplay U Q l tag A W f g) (dis : Disjoint R O)
    (pieces : Pieces (fold A f O) t) (active : (boundary A tag f i ∩ R).Nontrivial) :
    ∃ e, tag e = i ∧ boundary A tag f i ∩ R ⊆ sees (fold A f O) t f R (t e) := by
  obtain ⟨u,hu,v,hv,ne⟩ := active
  have some := boundary_fiber (show (boundary A tag f i).Nonempty from ⟨u,hu.1⟩)
  obtain ⟨comp,small,even⟩ := disp.local_data i some
  by_cases sub : boundary A tag f i ⊆ R
  · obtain ⟨e,he⟩ := some
    exact ⟨e,he,Set.inter_subset_inter (whole comp sub dis pieces he) Set.Subset.rfl⟩
  have lt := Set.ncard_lt_ncard (show boundary A tag f i ∩ R ⊂ boundary A tag f i from
    ⟨Set.inter_subset_left,fun back ↦ sub (fun _ hx ↦ (back hx).2)⟩)
  have pairSub : ({u,v} : Set M) ⊆ boundary A tag f i ∩ R :=
    Set.insert_subset hu (Set.singleton_subset_iff.mpr hv)
  have eq := Set.eq_of_subset_of_ncard_le pairSub (by rw [Set.ncard_pair ne]; omega)
  obtain ⟨x,elem,fx⟩ := (contactPairs A _ comp f even small).2.2 u hu.1 v hv.1 ne
  have keep := ThroughSlots.keep (tag := tag) (i := i) elem.1 fx dis hu.2 hv.2
  have old : Pair.Elementary A x := Pair.elementary_of_onSet elem
  have new : Pair.Elementary (fold A f O) x :=
    ⟨keep.1,old.2.1,fun y hy ↦ old.2.2 y hy.1⟩
  obtain ⟨j,supp⟩ := new.one_cell pieces.1
  obtain ⟨e,hit⟩ := Function.ne_iff.mp new.2.1
  have mem : x ∈ privateSpace (fold A f O) t j := Pair.mem_onSet.mpr ⟨keep.1,supp⟩
  refine ⟨e,(Pair.mem_onSet.mp elem.1).2 hit,?_⟩
  rw [show t e = j from supp hit]
  intro a ha
  exact ⟨⟨_,⟨x,mem,fx⟩,show a ∈ support (pair u v) by rw [support_pair ne,eq]; exact ha⟩,ha.2⟩

end GroupOptimization.GeneralDeltaIP.Clique.OldCenters
