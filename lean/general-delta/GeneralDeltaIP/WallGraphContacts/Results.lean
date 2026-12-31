import GeneralDeltaChallenges.WallGraphContacts
import GeneralDeltaIP.WallGraphSector.Results
import GeneralDeltaIP.BoxTiles.Results

/-! # Connecting disjoint branch sets through separate contacts -/

namespace GroupOptimization.GeneralDeltaIP.WallGraph

theorem splitContact : SplitContact := by
  intro M V a b Z L R dis contact
  obtain ⟨tied, ⟨x, xz, xl⟩, ⟨y, yz, yr⟩⟩ := contact
  have single : Tied a b Set.univ {x} := by
    intro w _ i hi j hj
    rw [Set.mem_singleton_iff.mp hi, Set.mem_singleton_iff.mp hj]
  let S := sector a b Set.univ (Z \ R) {x}
  have comp : Component a b Set.univ (Z \ R) {x} S :=
    makeComponent a b _ _ _ (Set.singleton_subset_iff.mpr ⟨xz, Set.disjoint_left.mp dis xl⟩)
      single
  have xs := comp.contains (Set.mem_singleton x)
  refine ⟨S, fun _ h ↦ (comp.within h).1, comp.tied, ⟨x, xs, xl⟩,
    Set.disjoint_left.mpr (fun _ h ↦ (comp.within h).2), ?_⟩
  by_contra missing
  have all : Z ⊆ S := by
    apply tied.closed S xz xs
    intro u _ us v vz edge
    apply comp.extend u us v _ edge
    refine ⟨vz, fun vr ↦ missing ?_⟩
    obtain ⟨e, _, ⟨l, r⟩ | ⟨l, r⟩⟩ := edge
    · exact ⟨e, .inl ⟨l.symm ▸ us, r.symm ▸ vr⟩⟩
    exact ⟨e, .inr ⟨l.symm ▸ vr, r.symm ▸ us⟩⟩
  exact (comp.within (all yz)).2 yr

private theorem asBox {M V : Type} {a b : M → V} {S : Set V}
    (h : Tied a b Set.univ S) : BoxGrid.Tied a b S := by
  intro w edge
  apply h w
  rintro u hu v hv ⟨e, _, ⟨l, r⟩ | ⟨l, r⟩⟩
  · rw [← l, ← r]
    exact edge e (l.symm ▸ hu) (r.symm ▸ hv)
  rw [← l, ← r]
  exact (edge e (l.symm ▸ hv) (r.symm ▸ hu)).symm

theorem joinClique : JoinClique := by
  intro M V a b p A B tied apart contact disjoint outside
  choose S sub conn meets avoids bridge using fun (i j : Fin p) (ne : i ≠ j) ↦
    splitContact a b (B (i,j)) (A i) (A j) (apart ne) (contact (i,j))
  let U (i : Fin p) := A i ∪ {v | ∃ j, ∃ ne : i ≠ j, v ∈ S i j ne}
  have base (i : Fin p) : A i ⊆ U i := Set.subset_union_left
  have added (i j : Fin p) (ne : i ≠ j) : S i j ne ⊆ U i :=
    fun _ h ↦ .inr ⟨j, ne, h⟩
  have avoidsOther (i j k : Fin p) (ne : i ≠ j) (diff : i ≠ k) :
      Disjoint (S i j ne) (A k) := by
    by_cases same : j = k
    · subst k
      exact avoids i j ne
    exact (outside (i,j) k diff same).mono_left (sub i j ne)
  have nonempty (i : Fin p) : (A i).Nonempty := by
    obtain ⟨v, _, h⟩ := (contact (i,i)).2.1
    exact ⟨v, h⟩
  refine BoxGrid.cliqueMinor a b U ?_ (fun i ↦ (nonempty i).mono (base i)) ?_ ?_
  · intro i j v vi vj
    by_contra diff
    rcases vi with vi | ⟨k, ik, vi⟩ <;> rcases vj with vj | ⟨l, jl, vj⟩
    · exact Set.disjoint_left.mp (apart diff) vi vj
    · exact Set.disjoint_left.mp (avoidsOther j l i jl (Ne.symm diff)) vj vi
    · exact Set.disjoint_left.mp (avoidsOther i k j ik diff) vi vj
    have separate : (i,k) ≠ (j,l) := fun eq ↦ diff (congrArg Prod.fst eq)
    exact Set.disjoint_left.mp (disjoint separate) (sub i k ik vi) (sub j l jl vj)
  · intro i
    apply asBox
    intro w eq
    obtain ⟨x, hx⟩ := nonempty i
    have constant (v : V) (hv : v ∈ U i) : w v = w x := by
      rcases hv with hv | ⟨j, ne, hv⟩
      · exact tied i w (fun s hs t ht ↦ eq s (base i hs) t (base i ht)) v hv x hx
      have inc := Set.union_subset (added i j ne) (base i)
      exact ((conn i j ne).merge (tied i) (meets i j ne)) w
        (fun s hs t ht ↦ eq s (inc hs) t (inc ht)) v (.inl hv) x (.inr hx)
    exact fun u hu v hv ↦ (constant u hu).trans (constant v hv).symm
  intro i j ne
  obtain ⟨e, ⟨l, r⟩ | ⟨l, r⟩⟩ := bridge i j ne
  · exact ⟨e, .inl ⟨added i j ne l, base j r⟩⟩
  exact ⟨e, .inr ⟨base j l, added i j ne r⟩⟩

end GroupOptimization.GeneralDeltaIP.WallGraph
