import GeneralDeltaChallenges.WallGraphCopy

/-! # Connectivity under relabelling an induced subgraph -/

namespace GroupOptimization.GeneralDeltaIP.WallGraph

open Interior
open scoped Classical

/-- Pull back potentials along the copy, or extend them from the source vertices. -/
theorem copyTied : CopyTied := by
  intro M V K U a b A c d B i j copy S sub
  have adj (u : V) (hu : u ∈ A) (v : V) (hv : v ∈ A) :
      Adj a b Set.univ u v ↔ Adj c d Set.univ (i u) (i v) := by
    constructor
    · rintro ⟨e, _, edge⟩
      have he : e ∈ insideEdges a b A := by
        rcases edge with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨hu, hv⟩
        exact ⟨hv, hu⟩
      obtain ⟨k, hk, rfl⟩ := copy.covered e he
      refine ⟨k, Set.mem_univ _, ?_⟩
      rw [join, copy.left k hk, copy.right k hk]
      exact edge.imp (fun h ↦ ⟨congrArg i h.1, congrArg i h.2⟩)
        (fun h ↦ ⟨congrArg i h.1, congrArg i h.2⟩)
    rintro ⟨k, _, edge⟩
    have hk : k ∈ insideEdges c d B := by
      rcases edge with ⟨l, r⟩ | ⟨l, r⟩
      · exact ⟨l.symm ▸ copy.bij.mapsTo hu, r.symm ▸ copy.bij.mapsTo hv⟩
      exact ⟨l.symm ▸ copy.bij.mapsTo hv, r.symm ▸ copy.bij.mapsTo hu⟩
    obtain ⟨ha, hb⟩ := copy.sub k hk
    rw [join, copy.left k hk, copy.right k hk] at edge
    exact ⟨j k, Set.mem_univ _, edge.imp
      (fun h ↦ ⟨copy.bij.injOn ha hu h.1, copy.bij.injOn hb hv h.2⟩)
      (fun h ↦ ⟨copy.bij.injOn ha hv h.1, copy.bij.injOn hb hu h.2⟩)⟩
  constructor
  · rintro tied w step _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩
    exact tied (w ∘ i) (fun x hx y hy h ↦ step _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
      ((adj x (sub hx) y (sub hy)).mp h)) _ hu _ hv
  intro tied w step u hu v hv
  let f : A → U := fun x ↦ i x
  have inj : Function.Injective f := fun x y h ↦ Subtype.ext (copy.bij.injOn x.property y.property h)
  let p := Function.extend f (fun x ↦ w x.val) 0
  have same (x : V) (hx : x ∈ S) : p (i x) = w x := inj.extend_apply _ _ ⟨x, sub hx⟩
  rw [← same u hu, ← same v hv]
  refine tied p ?_ _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩
  rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ h
  rw [same x hx, same y hy]
  exact step x hx y hy ((adj x (sub hx) y (sub hy)).mpr h)

end GroupOptimization.GeneralDeltaIP.WallGraph
