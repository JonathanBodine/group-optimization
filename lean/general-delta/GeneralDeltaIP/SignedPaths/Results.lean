import GeneralDeltaIP.SignedPaths.Basic

/-! # Splitting and concatenating signed paths -/

namespace GroupOptimization.GeneralDeltaIP.Signed

theorem splitTrip : SplitTrip := by
  intro V G w x y z b S d h hz
  exact h.split hz

theorem mergeTrip : MergeTrip := by
  intro V G w x y z b c S T d e h k sub
  exact h.merge k sub

namespace Path

variable {V : Type} {G : Net V} {x y z : V} {b c : ZMod 2} {S T : Set V}

theorem nil (x : V) : Path G x x 0 {x} := Trip.nil x

theorem step (adj : G.adj x y b) (away : x ∉ S) (tail : Path G y z c S) :
    Path G x z (b+c) (insert x S) := Trip.step adj away tail

theorem edge (h : G.adj x y b) : Path G x y b {x,y} := Trip.edge 0 h

theorem left (h : Path G x y b S) : x ∈ S := Trip.left h

theorem right (h : Path G x y b S) : y ∈ S := Trip.right h

theorem same (h : Path G x y b S) (eq : x = y) : b = 0 ∧ S = {x} := by
  obtain ⟨hb,hS,_⟩ := Trip.same h eq
  exact ⟨hb,hS⟩

theorem reverse (h : Path G x y b S) : Path G y x b S :=
  Trip.reverse h (fun _ _ ↦ rfl)

theorem merge (h : Path G x y b S) (k : Path G y z c T) (sub : S ∩ T ⊆ {y}) :
    Path G x z (b+c) (S ∪ T) := Trip.merge h k sub

theorem split (h : Path G x y b S) (hz : z ∈ S) :
    ∃ a c L R, Path G x z a L ∧ Path G z y c R ∧
      L ∪ R = S ∧ L ∩ R = {z} ∧ a+c = b := by
  obtain ⟨a,c,L,R,l,r,hL,hR,union,meet,parity,_⟩ := Trip.split h hz
  exact ⟨a,c,L,R,hL.path,hR.path,union,meet,parity⟩

theorem cost (h : Path G x y b S) (w : Cost V) : ∃ d, Trip G w x y b S d :=
  Trip.recost h w

end Path

end GroupOptimization.GeneralDeltaIP.Signed
