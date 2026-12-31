import GeneralDeltaChallenges.AngularBridge
import GeneralDeltaIP.WallGraphSector.Results

/-! # Joining two sets using only the selected edges -/

namespace GroupOptimization.GeneralDeltaIP.Angular

open WallGraph Traversal

private theorem singleton {E V : Type} (a b : E → V) (Z : Set E) (x : V) :
    Tied a b Z {x} := by
  rintro w _ u (rfl : u = x) v (rfl : v = u)
  rfl

theorem bridgeCut : BridgeCut := by
  rintro E V a b Z A B S apart tied ⟨s,sa,ss⟩ ⟨t,tb,ts⟩
  by_contra no
  -- The last visit to A starts a fresh segment. Its tail stays connected
  -- after appending any next vertex along a selected edge.
  let K : Set V := {x | ∃ C, x ∈ C ∧ Tied a b Z C ∧ meets A C ∧ Disjoint C B ∧
    ∀ y, Adj a b Z x y → Tied a b Z (insert y (C \ A))}
  have base (x : V) (hx : x ∈ A) : x ∈ K := by
    have sub : ({x} : Set V) ⊆ A := Set.singleton_subset_iff.mpr hx
    refine ⟨{x},Set.mem_singleton x,singleton a b Z x,⟨x,hx,Set.mem_singleton x⟩,
      apart.mono_left sub,?_⟩
    intro y _
    rw [Set.sdiff_eq_empty.mpr sub]
    simpa using singleton a b Z y
  have all : S ⊆ K := by
    apply tied.closed K ss (base s sa)
    rintro x _ ⟨C,hx,connected,start,stop,tail⟩ y _ ⟨e,he,link⟩
    by_cases ha : y ∈ A
    · exact base y ha
    have xb := Set.disjoint_left.mp stop hx
    have edge : Adj a b Z x y := by
      rcases he with (hz | inside) | inside
      · exact ⟨e,hz,link⟩
      · rcases link with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
        · exact (ha inside.2).elim
        exact (ha inside.1).elim
      rcases link with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · exact (xb inside.1).elim
      exact (xb inside.2).elim
    have extend := tail y edge
    have yb : y ∉ B := fun h ↦ no ⟨C,connected,start,stop,x,hx,y,h,edge,extend⟩
    obtain ⟨u,hu,cu⟩ := start
    refine ⟨insert y C,Set.mem_insert _ _,connected.adjoin hx edge,
      ⟨u,hu,Set.mem_insert_of_mem _ cu⟩,?_,?_⟩
    · apply Set.disjoint_left.mpr
      rintro z (rfl|hz)
      · exact yb
      exact Set.disjoint_left.mp stop hz
    intro z adj
    have eq : insert y C \ A = insert y (C \ A) := by
      ext w
      simp only [Set.mem_sdiff,Set.mem_insert_iff]
      grind
    rw [eq]
    exact extend.adjoin (Set.mem_insert _ _) adj
  obtain ⟨C,hc,_,_,stop,_⟩ := all ts
  exact Set.disjoint_left.mp stop hc tb

theorem bridgeEdge : BridgeEdge := by
  intro E V a b Z A B C bridge
  obtain ⟨x,hx,y,_,⟨e,he,link⟩,_⟩ := bridge.last
  have start : x ∈ vertices a b Z := by
    rcases link with ⟨h,_⟩ | ⟨_,h⟩
    · exact Or.inl ⟨e,he,h⟩
    exact Or.inr ⟨e,he,h⟩
  apply bridge.tied.closed _ hx start
  rintro i _ _ j _ ⟨f,hf,⟨_,h⟩ | ⟨h,_⟩⟩
  · exact Or.inr ⟨f,hf,h⟩
  exact Or.inl ⟨f,hf,h⟩

end GroupOptimization.GeneralDeltaIP.Angular
