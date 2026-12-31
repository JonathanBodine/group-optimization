import GeneralDeltaChallenges.PhysicalTracks
import GeneralDeltaIP.RobustMarks.Remove
import GeneralDeltaIP.ClipMinimal.Lists

/-! # The two directed readings of a physical path

Use a Boolean to distinguish a path from the mates in reverse order.
Physical simplicity keeps the two readings vertex-disjoint, even
when the original path consists of just one state.
-/

namespace GroupOptimization.GeneralDeltaIP.Flow.Readings

open DirectedPaths Finset
open scoped Classical

variable {I V : Type} {D : Digraph (State V)} {f : I → Dart V}
    {r n : ℕ} {L : Fin r → List (State V)}

def readPath (P : List (State V)) : Bool → List (State V)
  | false => P
  | true => P.reverse.map mate

private theorem on_site {x : State V} {P : List (State V)} {d : Bool}
    (h : x ∈ readPath P d) : x.1 ∈ used P := by
  apply List.mem_toFinset.mpr
  cases d with
  | false => exact List.mem_map.mpr ⟨x, h, rfl⟩
  | true =>
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp h
    exact List.mem_map.mpr ⟨y, List.mem_reverse.mp hy, rfl⟩

private theorem no_both {P : List (State V)} (nd : (P.map Prod.fst).Nodup)
    {x} (hx : x ∈ P) (hm : x ∈ P.reverse.map mate) : False := by
  obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hm
  exact mate_distinct y (List.inj_on_of_nodup_map nd hx (List.mem_reverse.mp hy) rfl)

private theorem separate (paths : PhysicalPaths D L) :
    Pairwise fun a b : Fin r × Bool ↦
      (readPath (L a.1) a.2).Disjoint (readPath (L b.1) b.2) := by
  rintro ⟨i, d⟩ ⟨j, c⟩ ne x hx hy
  by_cases eq : i = j
  · subst j
    have nd := (paths.1 i).2.2
    cases d <;> cases c
    · exact ne rfl
    · exact no_both nd hx hy
    · exact no_both nd hy hx
    · exact ne rfl
  exact disjoint_left.mp (paths.2 eq) (on_site hx) (on_site hy)

theorem linkage (display : Displays f D) (paths : PhysicalPaths D L) :
    ∃ n, ∃ (Q : Linkage D n) (e : (Fin r × Bool) ≃ Fin n),
      ∀ i d, (Q.paths (e (i, d))).verts = readPath (L i) d := by
  have valid (a : Fin r × Bool) :
      ∃ p : DirPath D, p.verts = readPath (L a.1) a.2 := by
    obtain ⟨i, d⟩ := a
    obtain ⟨ne, chain, simple⟩ := paths.1 i
    have nd : (L i).Nodup := List.Nodup.of_map _ simple
    cases d with
    | false => exact ⟨⟨⟨_, ne, chain⟩, nd⟩, rfl⟩
    | true =>
      have inj : Function.Injective (mate (V := V)) :=
        Function.LeftInverse.injective (g := mate) mate_twice
      have flip : ((L i).reverse.map mate).IsChain D.Adj := by
        rw [List.isChain_map, List.isChain_reverse]
        exact chain.imp_of_mem_imp (fun _ _ _ _ h ↦ display.2 h)
      exact ⟨⟨⟨_, by simp [ne], flip⟩, List.Nodup.map inj (by simpa using nd)⟩, rfl⟩
  choose p hp using valid
  let e := Fintype.equivFin (Fin r × Bool)
  have dis : Pairwise fun i j ↦ (p (e.symm i)).verts.Disjoint (p (e.symm j)).verts := by
    intro i j ne
    rw [hp, hp]
    exact separate paths (e.symm.injective.ne ne)
  exact ⟨_, ⟨fun i ↦ p (e.symm i), dis⟩, e, fun i d ↦ by simpa using hp (e.symm (e (i, d)))⟩

theorem symmetric (display : Displays f D) {Q : Linkage D n} {e : (Fin r × Bool) ≃ Fin n}
    (eq : ∀ i d, (Q.paths (e (i, d))).verts = readPath (L i) d) :
    Displays f Q.arcGraph := by
  constructor
  · rintro x y ⟨i, arc⟩
    exact display.1 (Clip.chain_iff.mp (Q.paths i).chain x y arc)
  rintro x y ⟨i, arc⟩
  obtain ⟨⟨j, d⟩, rfl⟩ := e.surjective i
  have flip : ((Q.paths (e (j, d))).verts.reverse.map mate).IsChain Q.arcGraph.Adj := by
    have chain := Clip.self_chain Q (e (j, !d))
    rw [eq] at chain ⊢
    cases d
    · exact chain
    simpa [readPath, Function.comp_def, mate_twice] using chain
  rw [List.isChain_map, List.isChain_reverse] at flip
  exact Clip.chain_iff.mp flip x y arc

end GroupOptimization.GeneralDeltaIP.Flow.Readings
