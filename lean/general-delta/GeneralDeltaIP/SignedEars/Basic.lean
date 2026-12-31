import GeneralDeltaChallenges.SignedEars
import GeneralDeltaIP.SignedPaths.Results

/-! # Reachability via simple signed paths -/

namespace GroupOptimization.GeneralDeltaIP.Signed

variable {V : Type} {G : Net V} {A B D S : Set V} {x y z : V}
    {w : Cost V} {d : ℕ} {b : ZMod 2}

theorem Trip.finite (h : Trip G w x y b S d) : S.Finite := by
  induction h with
  | nil => exact Set.finite_singleton _
  | step _ _ _ ih => exact ih.insert _

theorem Path.finite (h : Path G x y b S) : S.Finite := Trip.finite h

theorem Trip.reaches (h : Trip G w x y b S d) (sub : S ⊆ D) : Reaches G D x y := by
  induction h with
  | nil => exact .refl
  | step adj _ tail ih =>
    have rest := (Set.insert_subset_iff.mp sub).2
    exact Relation.ReflTransGen.head ⟨⟨_,adj⟩,rest tail.left⟩ (ih rest)

namespace Joined

theorem refl (hx : x ∈ D) : Joined G D x x :=
  ⟨_,_,Set.singleton_subset_iff.mpr hx,Path.nil x⟩

theorem single (edge : G.adj x y b) (hx : x ∈ D) (hy : y ∈ D) : Joined G D x y :=
  ⟨_,_,Set.insert_subset_iff.mpr ⟨hx,Set.singleton_subset_iff.mpr hy⟩,Path.edge edge⟩

theorem left (h : Joined G D x y) : x ∈ D := by
  obtain ⟨_,_,sub,p⟩ := h
  exact sub p.left

theorem right (h : Joined G D x y) : y ∈ D := by
  obtain ⟨_,_,sub,p⟩ := h
  exact sub p.right

theorem symm (h : Joined G D x y) : Joined G D y x := by
  obtain ⟨_,_,sub,p⟩ := h
  exact ⟨_,_,sub,p.reverse⟩

theorem mono (h : Joined G A x y) (sub : A ⊆ B) : Joined G B x y := by
  obtain ⟨_,_,small,p⟩ := h
  exact ⟨_,_,small.trans sub,p⟩

theorem reaches (h : Joined G D x y) : Reaches G D x y := by
  obtain ⟨_,_,sub,p⟩ := h
  exact Trip.reaches p sub

/-- A repeated endpoint only needs the initial part of the existing path. -/
theorem extend (h : Joined G D x y) (edge : G.adj y z b) (hz : z ∈ D) :
    Joined G D x z := by
  obtain ⟨_,S,sub,p⟩ := h
  by_cases mem : z ∈ S
  · obtain ⟨_,_,_,_,first,_,rfl,_,_⟩ := p.split mem
    exact ⟨_,_,Set.subset_union_left.trans sub,first⟩
  exact ⟨_,_,Set.insert_subset_iff.mpr ⟨hz,sub⟩,
    (Path.step (G.symm edge) mem p.reverse).reverse⟩

end Joined

theorem route : Route := by
  intro V G D x y hx
  refine ⟨fun h ↦ ?_,Joined.reaches⟩
  induction h with
  | refl => exact Joined.refl hx
  | tail _ edge ih =>
    obtain ⟨⟨_,adj⟩,mem⟩ := edge
    exact ih.extend adj mem

theorem Joined.trans (h : Joined G D x y) (k : Joined G D y z) : Joined G D x z :=
  (route G D x z h.left).mp (Relation.ReflTransGen.trans h.reaches k.reaches)

theorem Connected.union (ha : Connected G A) (hb : Connected G B) (meet : (A ∩ B).Nonempty) :
    Connected G (A ∪ B) := by
  obtain ⟨z,za,zb⟩ := meet
  have toZ (u) (hu : u ∈ A ∪ B) : Joined G (A ∪ B) u z := by
    rcases hu with left | right
    · exact (ha u left z za).mono Set.subset_union_left
    exact (hb u right z zb).mono Set.subset_union_right
  exact fun x hx y hy ↦ (toZ x hx).trans (toZ y hy).symm

end GroupOptimization.GeneralDeltaIP.Signed
