import GeneralDeltaChallenges.Obstruction
import GeneralDeltaIP.Connections.Results
import GroupOptimization.Digraph.Menger

/-! # Surviving switches in the exterior

Project a state separator to its physical sites. Follow the first
approach through the open connection, then take the mates of the
second approach in reverse. All steps respect the terminal rule
and avoid the separator, so set Menger gives the linkage.
-/

namespace GroupOptimization.GeneralDeltaIP.Flow

open DirectedPaths Finset Relation
open scoped Classical

theorem outside_display {I V : Type} (f : I → Dart V) (W : Set V) {w : ℕ}
    (τ : Terminals V w) : Displays f (outsideGraph f W τ) := by
  refine ⟨fun _ _ e ↦ e.1, ?_⟩
  rintro x y ⟨⟨i, edge⟩, src, dst⟩
  refine ⟨⟨i, ?_⟩, ?_, ?_⟩
  · rcases edge with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inr ⟨rfl, rfl⟩
    exact Or.inl ⟨mate_twice _, mate_twice _⟩
  · intro h
    obtain ⟨j, eq⟩ := dst h
    exact ⟨j, (congrArg mate eq).trans (mate_twice _)⟩
  intro h
  obtain ⟨j, eq⟩ := src h
  exact ⟨j, congrArg mate eq⟩

namespace SwitchTest

variable {I V : Type} {f : I → Dart V} {W : Set V} {w : ℕ} {τ : Terminals V w}
    {X : Finset V} {d : Bool} {s x y : State V}

/-- Retain the safety of both endpoints so the same relation
applies to the return part of the walk. -/
private abbrev Reach (f : I → Dart V) (W : Set V) (τ : Terminals V w) (X : Finset V) :=
  ReflTransGen fun x y ↦ (outsideGraph f W τ).Adj x y ∧ x.1 ∉ X ∧ y.1 ∉ X

private theorem enter (hs : s ∈ terminals τ d) (safe : s.1 ∉ X)
    (path : Transit f (openSites W X) s x) : Reach f W τ X s x := by
  suffices Reach f W τ X s x ∧ x.1 ∉ X ∧ (x.1 ∈ W → ∃ i, x = τ i) from this.1
  induction path with
  | refl =>
    obtain ⟨j, _, rfl⟩ := mem_image.mp hs
    exact ⟨.refl, safe, fun _ ↦ ⟨(d, j), rfl⟩⟩
  | tail _ edge ih =>
    obtain ⟨arc, out, ok⟩ := edge
    exact ⟨ih.1.tail ⟨⟨arc, ih.2.2, fun hit ↦ (out hit).elim⟩, ih.2.1, ok⟩,
      ok, fun hit ↦ (out hit).elim⟩

private theorem reverse_path (path : Reach f W τ X x y) :
    Reach f W τ X (mate y) (mate x) := by
  induction path with
  | refl => exact .refl
  | tail _ edge ih =>
    exact ih.head ⟨(outside_display f W τ).2 edge.1, edge.2.2, edge.2.1⟩

private theorem avoid {Z : Finset (State V)} (safe : x.1 ∉ sites Z)
    (path : Reach f W τ (sites Z) x y) : WalkAvoiding (outsideGraph f W τ) x y Z := by
  induction path with
  | refl =>
    have miss : x ∉ Z := fun hit ↦ safe (mem_image_of_mem _ hit)
    exact ⟨⟨[x], by simp, by simp⟩, rfl, rfl, by simpa [DirWalk.Avoids]⟩
  | @tail u v _ edge ih =>
    obtain ⟨p, start, rfl, ok⟩ := ih
    have chain : (p.verts ++ [v]).IsChain (outsideGraph f W τ).Adj := by
      apply p.chain.append (by simp)
      simpa [List.getLast?_eq_some_getLast p.nonempty, DirWalk.finish] using edge.1
    let q : DirWalk (outsideGraph f W τ) := ⟨_, by simp, chain⟩
    refine ⟨q, (List.head_append_of_ne_nil p.nonempty).trans start,
      List.getLast_append_singleton _, ?_⟩
    intro z hz
    rcases List.mem_append.mp hz with hz | hz
    · exact ok z hz
    rw [List.mem_singleton.mp hz]
    exact fun hit ↦ edge.2.2 (mem_image_of_mem _ hit)

theorem linkage {U : Type} [Fintype U] {D : Digraph U} {S T : Finset U} {n : ℕ}
    (paths : ∀ Z : Finset U, Z.card < n → ∃ s ∈ S, ∃ t ∈ T, WalkAvoiding D s t Z) :
    Joins D S T n := (setMenger D S T n).mpr paths

theorem join [Fintype V] {q : ℕ}
    (test : ∀ X : Finset V, X.card < q →
      ∃ x y, approach f W (terminals τ d) X x ∧ approach f W (terminals τ d) X y ∧
        Connect f (openSites W X) x (mate y)) :
    Joins (outsideGraph f W τ) (terminals τ d) ((terminals τ d).image mate) q := by
  apply linkage
  intro Z small
  obtain ⟨x, y, ⟨s, hs, safe, first⟩, ⟨t, ht, live, last⟩, middle⟩ :=
    test (sites Z) (card_image_le.trans_lt small)
  have left := enter hs safe (first.trans middle.2)
  have right := reverse_path (enter ht live last)
  exact ⟨s, hs, mate t, mem_image_of_mem _ ht, avoid safe (left.trans right)⟩

end SwitchTest

theorem switchTest : SwitchTest := by
  intro I V _ f W w τ d q test
  exact SwitchTest.join test

end GroupOptimization.GeneralDeltaIP.Flow
