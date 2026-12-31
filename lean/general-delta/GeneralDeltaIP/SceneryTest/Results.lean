import GeneralDeltaChallenges.SceneryFar
import GeneralDeltaIP.Scenery.Results
import GeneralDeltaIP.SceneryDivide.Results

/-! # Testing the exposed relation against edges on the near side -/

namespace GroupOptimization.GeneralDeltaIP.Scenery

open Relations Replication
open scoped Classical

variable {E V N F I : Type} {G : Scene E V} {S : Set E} {D : Set V}
    {q : N → V} {u : F → E} {i : I → E}

private def visible (G : Scene E V) (S : Set E) (u : F → E) : Set (F ⊕ I) :=
  {j | Sum.elim (fun f ↦ u f ∉ S ∩ G.graph) (fun _ ↦ True) j}

private theorem masked (far : Far G S D q u) (near : Near G D i)
    (x y t : Bits V) (z : Bits E) (hz : z ∈ G.hidden)
    (inside : ∀ v ∉ D, t v = x v)
    (outside : ∀ v ∈ D ∪ Set.range q, t v = y v) :
    Device.keep (visible G S u) (read (ZMod 2) (Sum.elim u i) (wave G G.graph t z)) =
      Sum.elim (wave G (G.graph \ S) y z ∘ u) (Clique.cuts (G.a ∘ i) (G.b ∘ i) x) := by
  funext j
  change (visible G S u).indicator (wave G G.graph t z ∘ Sum.elim u i) j = _
  cases j with
  | inl f =>
    by_cases hg : u f ∈ G.graph
    · by_cases hs : u f ∈ S
      · have erase : Sum.inl f ∉ visible (I := I) G S u := fun h ↦ h ⟨hs,hg⟩
        rw [Set.indicator_of_notMem erase]
        simp [wave,hg,hs,G.quiet y _ hg,G.privateZero z hz _ hg]
      have keep : Sum.inl f ∈ visible (I := I) G S u := fun h ↦ hs h.1
      obtain ⟨a,b⟩ := far.outer f ⟨hg,hs⟩
      rw [Set.indicator_of_mem keep]
      simp [wave,hg,hs,outside _ a,outside _ b]
    have keep : Sum.inl f ∈ visible (I := I) G S u := fun h ↦ hg h.2
    have eq := boundaryValues G t y (fun v hv ↦ outside v (far.border hv))
    rw [Set.indicator_of_mem keep]
    simp [wave,hg,eq]
  | inr j =>
    obtain ⟨hg,a,b⟩ := near j
    have keep : Sum.inr j ∈ visible G S u := trivial
    rw [Set.indicator_of_mem keep]
    change wave G G.graph t z (i j) = x (G.a (i j)) + x (G.b (i j))
    simp [wave,hg,inside _ a,inside _ b]

theorem testOf (sample : Sample) : Test := by
  intro E V N F I _ _ _ G S D q u i far near
  refine ⟨_,?_,sample (total G) (visible G S u) (Sum.elim u i)⟩
  intro w
  constructor
  · rintro ⟨_,⟨v,hv,rfl⟩,rfl⟩
    obtain ⟨x,z,hz,rfl⟩ := (totalSpec G v).mp hv
    refine ⟨⟨(wave G (G.graph \ S) x z ∘ u,x),?_⟩,?_⟩
    · exact (viewSpec G (G.graph \ S) u q _ _).mpr ⟨x,z,hz,rfl,rfl⟩
    exact (masked far near x x x z hz (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)).symm
  rintro ⟨⟨⟨v,x⟩,hv⟩,rfl⟩
  obtain ⟨y,z,hz,rfl,eq⟩ := (viewSpec G (G.graph \ S) u q v (x ∘ q)).mp hv
  let t : Bits V := fun a ↦ if a ∈ D then y a else x a
  refine ⟨_,⟨_,(totalSpec G _).mpr ⟨t,z,hz,rfl⟩,rfl⟩,?_⟩
  apply masked far near x y t z hz
  · exact fun _ h ↦ ite_eq_right h
  rintro a (ha | ⟨j,rfl⟩)
  · exact ite_eq_left ha
  exact (ite_eq_right (far.miss j)).trans (congrFun eq.symm j)

end GroupOptimization.GeneralDeltaIP.Scenery
