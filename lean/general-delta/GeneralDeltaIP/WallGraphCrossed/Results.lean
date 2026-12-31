import GeneralDeltaChallenges.WallGraphRays
import GeneralDeltaIP.WallGraphVents.Results
import GeneralDeltaIP.WallGraphCoordinates.Results
import GeneralDeltaIP.WallGraphRim.Results

/-! # Extending opposite compass paths through the four corner rays -/

namespace GroupOptimization.GeneralDeltaIP.WallGraph

open Tracks

theorem crossed_of_rays (extensions : Rays) : Crossed := by
  intro M V a b X h g W R D d x y w i j fit aligned ground confined cross
  obtain ⟨S, sy, T, ty, apart, ⟨ts, s0, s2⟩, ⟨tt, t1, t3⟩⟩ := cross
  let L := fun k ↦ cloth W (ray h i j g x y w k)
  obtain ⟨tied, separate, ends, hor, vert, left, right, top, bottom⟩ :=
    extensions a b X h g W R d x y w i j fit aligned
  have wall (k) : L k ⊆ Set.range W.nodes := Set.image_subset_range _ _
  have attach (U : Set V) (k : Fin 4) (hit : ∃ v ∈ U, endPoint R k v) :
      (U ∩ L k).Nonempty ∧ yard R D ∩ L k ⊆ U := by
    obtain ⟨v, hv, p, hp, ep⟩ := hit
    refine ⟨⟨v, hv, (ends k v ⟨_, ep⟩).mpr ⟨p, hp, ep⟩⟩, ?_⟩
    rintro z ⟨zy, zl⟩
    obtain ⟨q, hq, eq⟩ := (ends k z (confined ⟨zy, wall k zl⟩)).mp zl
    have same := ((corners g fit.high fit.odd).1 k).unique hq hp
    rw [← eq, same, ep]
    exact hv
  obtain ⟨m0, a0⟩ := attach S 0 s0
  obtain ⟨m2, a2⟩ := attach S 2 s2
  obtain ⟨m1, a1⟩ := attach T 1 t1
  obtain ⟨m3, a3⟩ := attach T 3 t3
  have extend (U : Set V) (k l : Fin 4) (conn : Tied a b Set.univ U)
      (mk : (U ∩ L k).Nonempty) (ml : (U ∩ L l).Nonempty) :
      Tied a b Set.univ (U ∪ (L k ∪ L l)) := by
    obtain ⟨v, vu, vl⟩ := ml
    rw [← Set.union_assoc]
    exact (conn.merge (tied k) mk).merge (tied l) ⟨v, .inl vu, vl⟩
  have avoid (U Z : Set V) (k : Fin 4) (sub : U ⊆ yard R D)
      (off : Disjoint U Z) (touch : yard R D ∩ L k ⊆ Z) : Disjoint U (L k) :=
    Set.disjoint_left.mpr fun _ hu hl ↦ Set.disjoint_left.mp off hu (touch ⟨sub hu, hl⟩)
  have clear : Disjoint (T ∪ (L 3 ∪ L 1)) (S ∪ (L 0 ∪ L 2)) := by
    apply Set.disjoint_union_left.mpr
    refine ⟨Set.disjoint_union_right.mpr ⟨apart.symm, Set.disjoint_union_right.mpr
      ⟨avoid T S 0 ty apart.symm a0, avoid T S 2 ty apart.symm a2⟩⟩,
      Set.disjoint_union_right.mpr ⟨?_, ?_⟩⟩
    · exact (Set.disjoint_union_right.mpr ⟨avoid S T 3 sy apart a3, avoid S T 1 sy apart a1⟩).symm
    exact Set.disjoint_union_left.mpr
      ⟨Set.disjoint_union_right.mpr ⟨separate (by decide), separate (by decide)⟩,
        Set.disjoint_union_right.mpr ⟨separate (by decide), separate (by decide)⟩⟩
  have uses (U : Set V) (sub : U ⊆ yard R D) (k l : Fin 4) :
      U ∪ (L k ∪ L l) ⊆ Set.range W.nodes ∪ vents W D (Set.range R.nodes) := by
    apply Set.union_subset
    · exact sub.trans ((ventYard a b X h g W R D ground confined).trans
        (Set.union_subset_union aligned.sub le_rfl))
    exact (Set.union_subset (wall k) (wall l)).trans Set.subset_union_left
  have lanes (z) (mem : W.nodes z ∈ yard R D) :
      laneH x y w (owner W.d z) ∧ laneV x y w (owner W.d z) := by
    have inside := confined ⟨mem, Set.mem_range_self _⟩
    have patch := (coordinates a b X h g i j W R aligned).2.1 inside
    rw [patchRead] at patch
    have xl := fit.smallX
    have xr := fit.bigX
    have yt := fit.smallY
    have yb := fit.bigY
    unfold laneH laneV
    omega
  obtain ⟨u, ux, ul⟩ := left
  obtain ⟨v, vx, vr⟩ := right
  obtain ⟨p, py, pt⟩ := top
  obtain ⟨q, qy, qb⟩ := bottom
  refine ⟨_, _, clear, ⟨extend T 3 1 tt m3 m1, uses T ty 3 1, ?_,
    ⟨u, ux, .inr (.inl ul)⟩, ⟨v, vx, .inr (.inr vr)⟩⟩,
    extend S 0 2 ts m0 m2, uses S sy 0 2, ?_,
    ⟨p, py, .inr (.inl pt)⟩, ⟨q, qy, .inr (.inr qb)⟩⟩
  · exact fun z hz ↦ hz.elim (fun hit ↦ (lanes z (ty hit)).1) (hor z)
  exact fun z hz ↦ hz.elim (fun hit ↦ (lanes z (sy hit)).2) (vert z)

end GroupOptimization.GeneralDeltaIP.WallGraph
