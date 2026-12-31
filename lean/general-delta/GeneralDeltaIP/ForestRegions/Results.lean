import GeneralDeltaIP.ForestRegions.Basic

/-! # Whole paths, initial paths and terminal-free root segments -/

namespace GroupOptimization.GeneralDeltaIP.ForestLift

open RegionProof

variable {V : Type} {T : Tree V} {H : Finset V} {x y z : V}

private theorem between_of (common : T.P x ∩ T.P y ⊆ T.P z)
    (sub : T.P z ⊆ T.P x ∪ T.P y) : T.between x y z := by
  rintro i (⟨ix,iz⟩|⟨iz,ix⟩)
  · exact Or.inl ⟨ix,fun iy ↦ iz (common ⟨ix,iy⟩)⟩
  exact Or.inr ⟨(sub iz).resolve_left ix,ix⟩

private theorem nearest [Fintype V] (hz : z ∈ H) (T : Tree V) (x : V) :
    ∃ w ∈ H, T.between x z w ∧ Clear T H x w := by
  let C := {w | w ∈ H ∧ T.between x z w}
  obtain ⟨w,⟨hw,onPath⟩,best⟩ := Set.exists_min_image C (fun w ↦ (T.path x w).ncard)
    C.toFinite ⟨z,hz,Set.Subset.rfl⟩
  refine ⟨w,hw,onPath,?_⟩
  intro u hu common sub
  have le := between_of common sub
  have eq := Set.eq_of_subset_of_ncard_le le (best u ⟨hu,Set.Subset.trans le onPath⟩)
  right
  ext i
  have same : i ∈ T.path x u ↔ i ∈ T.path x w := Set.ext_iff.mp eq i
  simp only [Tree.path,Tree.arm,Set.mem_union,Set.mem_sdiff] at same
  tauto

private theorem anchor [Fintype V] (root : ∃ z ∈ H, T.P z = ∅) (x : V) :
    ∃ y ∈ H, (T.P y = ∅ ∨ y ∈ T.P x) ∧ ∀ z ∈ H, z ∈ T.P x → z ∈ T.P y := by
  let C := {z | z ∈ H ∧ z ∈ T.P x}
  by_cases live : C.Nonempty
  · obtain ⟨y,⟨hy,yx⟩,best⟩ := Set.exists_max_image C T.ht C.toFinite live
    exact ⟨y,hy,Or.inr yx,fun z hz zx ↦ T.chain zx yx (best z ⟨hz,zx⟩)⟩
  obtain ⟨y,hy,empty⟩ := root
  exact ⟨y,hy,Or.inl empty,fun z hz zx ↦ (live ⟨z,hz,zx⟩).elim⟩

theorem regions_of_least [Fintype V] {f : V → V} (root : ∃ z ∈ H, T.P z = ∅)
    (least : Least T H f) : T.Regions H f := by
  refine ⟨?_,?_,?_⟩
  · intro x y none
    exact same least root (fun z hz common sub ↦ (none z hz (between_of common sub)).elim)
  · intro x _ z hz _
    obtain ⟨w,hw,onPath,clear⟩ := nearest hz T x
    exact ⟨w,hw,onPath,same least root clear⟩
  intro x
  obtain ⟨y,hy,base,covers⟩ := anchor root x
  refine ⟨T.P y,Or.inr ⟨y,hy,rfl⟩,?_,covers,?_,?_⟩
  · rcases base with empty|yx
    · rw [empty]
      exact Set.empty_subset _
    exact T.nested yx
  · intro i hi
    have ok := (least i (T.active hi.1)).1
    refine ⟨T.nested hi.1 ok.1,?_⟩
    rcases base with empty|yx
    · rw [empty]
      exact Set.notMem_empty _
    have yy := T.active yx
    exact ok.2 y hy (junction (show i ∈ T.arm x y from hi) ⟨yx,yy⟩)
      (fun eq ↦ hi.2 (eq ▸ yy))
  intro i hi j hj
  refine same_arm_of least (x := x) (y := y) ?_ hi hj
  intro u hu z hz
  constructor
  · rintro ⟨zu,_⟩
    have zx := T.nested hu.1 zu
    exact ⟨zx,covers z hz zx⟩
  exact fun h ↦ ⟨junction hu h,fun eq ↦ hu.2 (eq ▸ h.2)⟩

theorem regions : Regions := by
  intro V _ T H root
  obtain ⟨f,least⟩ := pick T H
  exact ⟨f,regions_of_least root least⟩

end GroupOptimization.GeneralDeltaIP.ForestLift
