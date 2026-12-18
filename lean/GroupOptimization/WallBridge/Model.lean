module

public import GroupOptimization.Statements.LinkageWall
import all GroupOptimization.Digraph.WallSubdivision

/-!
# Routing a subdivision with prescribed branch vertices

The sectors used in Paper II, the cycle theorem (`wall:sets`) will be constructed in the
elementary wall. A prescribed branch in that elementary wall must go to
its own image in the original host. LinkageWall's path extraction applies after
lifting each transit and its allowed interior through the subdivision.
-/

namespace GroupOptimization.WallBridge

open DirectedPaths LinkageWall

variable {U V W : Type*} {G : Digraph U} {H : Digraph V} {D : Digraph W}

/-- A positive length walk from x to y with all intermediate vertices in A. -/
@[expose] public def Transit (H : Digraph V) (A : Set V) (x y : V) : Prop :=
  ∃ l : List V, (x :: (l ++ [y])).IsChain H.Adj ∧ ∀ v ∈ l, v ∈ A

namespace Transit

variable {A : Set V} {x y z : V}

public theorem edge (h : H.Adj x y) : Transit H A x y :=
  LinkageWall.Passage.arc h

public theorem join (p : Transit H A x y) (hy : y ∈ A) (q : Transit H A y z) :
    Transit H A x z := by
  obtain ⟨l,hc,hp⟩ := p
  obtain ⟨m,hd,hq⟩ := q
  refine ⟨l ++ y :: m,?_,?_⟩
  · have h := List.IsChain.append_overlap (l₁ := x :: l) (l₂ := [y]) (l₃ := m ++ [z])
      hc hd (by simp)
    simpa [List.append_assoc] using h
  · intro v hv
    rcases List.mem_append.mp hv with hl | hr
    · exact hp _ hl
    exact (List.mem_cons.mp hr).elim (fun h ↦ h ▸ hy) (hq _)

end Transit

end GroupOptimization.WallBridge
