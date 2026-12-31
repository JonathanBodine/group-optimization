import GeneralDeltaChallenges.WallGraphCarry
import GeneralDeltaIP.WallGraphCloth.Results

/-! # Lifting a bar and its two wings to disjoint strands -/

namespace GroupOptimization.GeneralDeltaIP.WallGraph

open Tracks GroupOptimization.GeneralDeltaIP.Wall

variable {M V : Type} {a b : M → V} {X : Set M} {h : ℕ}
    {W : Drawing a b X h} {E : Set V} {F S T : Set (Site h)}
    {P Q : Site h → Prop} {f : Site h → ℕ} {l u : ℕ}

private theorem barStrand (bar : Bar F P f l u) (relax : ∀ v, P v → Q v) :
    Strand W E Q f l u (cloth W F) := by
  have ends (k : ℕ) (hit : ∃ v ∈ F, f v = k) :
      ∃ v, f v = k ∧ W.nodes (.inl v) ∈ cloth W F := by
    obtain ⟨v, hv, eq⟩ := hit
    exact ⟨v, eq, .inl v, hv, rfl⟩
  refine ⟨(clothTied a b X h W F bar.tied).1,
    (Set.image_subset_range _ _).trans Set.subset_union_left, ?_,
    ends l bar.start, ends u bar.finish⟩
  intro m hm
  apply relax
  apply bar.within
  apply ((anchorRead a b X h W m).2 F).1.mp hm
  rcases m with v | ⟨i,j⟩
  · exact rfl
  exact Or.inl rfl

private theorem wingsStrand {v z : Site h} {m n : Tracks.Mark W.d} {J : Set V}
    (off : Disjoint E (Set.range W.nodes)) (av : anchorAt W m v) (az : anchorAt W n z)
    (tied : Tied a b Set.univ J) (jm : W.nodes m ∈ J) (jn : W.nodes n ∈ J)
    (sub : J ⊆ insert (W.nodes m) (insert (W.nodes n) E))
    (dis : Disjoint F (S ∪ T)) (wings : Wings S T P f l u v z)
    (relax : ∀ x y, far 1 x y → P y → Q x) :
    ∃ K, Disjoint (cloth W F) K ∧ Strand W E Q f l u K := by
  have pm (U : Set (Site h)) (hv : v ∈ U) : W.nodes m ∈ pad W U :=
    ((anchorRead a b X h W m).2 U).2.mpr ⟨v, av, hv⟩
  have pn (U : Set (Site h)) (hz : z ∈ U) : W.nodes n ∈ pad W U :=
    ((anchorRead a b X h W n).2 U).2.mpr ⟨z, az, hz⟩
  have hits : (J ∩ pad W S).Nonempty ∧ (J ∩ pad W T).Nonempty := by
    rcases wings.holds with ⟨vs, zt⟩ | ⟨vt, zs⟩
    · exact ⟨⟨_, jm, pm S vs⟩, ⟨_, jn, pn T zt⟩⟩
    exact ⟨⟨_, jn, pn S zs⟩, ⟨_, jm, pm T vt⟩⟩
  let K := J ∪ pad W S ∪ pad W T
  have conn : Tied a b Set.univ K := by
    obtain ⟨x, xj, xt⟩ := hits.2
    exact (tied.merge (clothTied a b X h W S wings.first).2 hits.1).merge
      (clothTied a b X h W T wings.last).2 ⟨x, .inl xj, xt⟩
  have mono (U : Set (Site h)) (inc : U ⊆ S ∪ T) : pad W U ⊆ pad W (S ∪ T) := by
    intro x hx
    obtain ⟨k, rfl⟩ := Set.image_subset_range _ _ hx
    obtain ⟨p, hp, pu⟩ := ((anchorRead a b X h W k).2 U).2.mp hx
    exact ((anchorRead a b X h W k).2 _).2.mpr ⟨p, hp, inc pu⟩
  have cover : K ⊆ pad W (S ∪ T) ∪ E := by
    rintro x ((xj | xs) | xt)
    · rcases sub xj with rfl | rfl | xe
      · exact .inl (pm _ (wings.holds.elim (fun p ↦ .inl p.1) (fun p ↦ .inr p.1)))
      · exact .inl (pn _ (wings.holds.elim (fun p ↦ .inr p.2) (fun p ↦ .inl p.2)))
      exact .inr xe
    · exact .inl (mono S Set.subset_union_left xs)
    exact .inl (mono T Set.subset_union_right xt)
  have ends (k : ℕ) (hit : ∃ x ∈ S ∪ T, f x = k) :
      ∃ x, f x = k ∧ W.nodes (.inl x) ∈ K := by
    obtain ⟨x, xs | xt, eq⟩ := hit
    · exact ⟨x, eq, .inl (.inr ⟨.inl x, xs, rfl⟩)⟩
    exact ⟨x, eq, .inr ⟨.inl x, xt, rfl⟩⟩
  refine ⟨K, ?_, conn, cover.trans (Set.union_subset_union (Set.image_subset_range _ _) le_rfl),
    ?_, ends l wings.start, ends u wings.finish⟩
  · apply Set.disjoint_left.mpr
    intro x hx hk
    rcases cover hk with p | e
    · exact Set.disjoint_left.mp (noTouch a b X h W _ _ dis) hx p
    exact Set.disjoint_left.mp off e (Set.image_subset_range _ _ hx)
  intro k hk
  have p := (cover hk).resolve_right (fun e ↦ Set.disjoint_left.mp off e (Set.mem_range_self _))
  obtain ⟨x, ax, hx⟩ := ((anchorRead a b X h W k).2 _).2.mp p
  exact relax _ _ ((anchorRead a b X h W k).1 x ax) (wings.within x hx)

theorem carryAcross : CarryAcross := by
  intro M V a b X h W E x y w v z m n J off av az tied jm jn sub across
  have hor (s t : Site h) (near : far 1 s t) (inside : sideH x y w t) : laneH x y w s := by
    unfold far within close at near
    unfold sideH at inside
    unfold laneH
    omega
  have vert (s t : Site h) (near : far 1 s t) (inside : sideV x y w t) : laneV x y w s := by
    unfold far within close at near
    unfold sideV at inside
    unfold laneV
    omega
  have self (s : Site h) : far 1 s s := by unfold far within close; omega
  rcases across with ⟨F, S, T, dis, bar, wings⟩ | ⟨F, S, T, dis, bar, wings⟩
  · obtain ⟨K, apart, vk⟩ := wingsStrand off av az tied jm jn sub dis wings vert
    exact ⟨_, K, apart, barStrand bar (fun s ↦ hor s s (self s)), vk⟩
  obtain ⟨K, apart, hk⟩ := wingsStrand off av az tied jm jn sub dis wings hor
  exact ⟨K, _, apart.symm, hk, barStrand bar (fun s ↦ vert s s (self s))⟩

end GroupOptimization.GeneralDeltaIP.WallGraph
