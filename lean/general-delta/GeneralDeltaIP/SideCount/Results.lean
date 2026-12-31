import GeneralDeltaIP.Tracks.Anchor
import GeneralDeltaIP.ClipTracks.Results
import GeneralDeltaIP.CommonSide.Results
import GeneralDeltaIP.TimeSheets.Results

/-! # One strict time side at a time

A track that does not jump across zero is forward closed on the
negative side and backward closed on the positive side. This is
the reverse of the closure properties on the routing.
-/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Flow

open Finset Matrix Module Cap
open scoped Classical

open DirectedPaths LinkageWall FenceClosure

variable {I V : Type} {f : I → Dart V} {D G H : Digraph (State V)}
  {x y : State V} {S : Finset (State V)} {R : Finset V} {u : State V → ℤ}
  {n r m b c z K : ℕ} {P : Linkage D m} {Q : Linkage D r}

def Tracks.Clean (Q : Linkage D r) (u : State V → ℤ) : Prop :=
  ∀ x, Q.UsesVertex x → tin u x ≤ 0 → 0 ≤ tout u x → ¬ tin u x < tout u x

theorem Tracks.cut_clean (clean : Tracks.Clean Q u) (timed : Timed H u P)
    (sub : Q.arcGraph ≤ H) (d : Bool) :
    ∃ l, ∃ E : Linkage D l, OnSide Q (side u d) E ∧ E.arcGraph = spanIn Q.arcGraph (side u d) := by
  apply clipTracks
  cases d
  · left
    intro x y a hx
    have sy : tin u y < 0 := (timed.free (sub a)).trans_lt hx
    show tout u y < 0
    by_contra! bad
    obtain ⟨i,h⟩ := a
    exact clean y ⟨i,List.mem_of_mem_tail (List.of_mem_zip h).2⟩ sy.le bad (sy.trans_le bad)
  right
  intro x y a hy
  have sx : 0 < tout u x := lt_of_lt_of_le hy (timed.free (sub a))
  show 0 < tin u x
  by_contra! bad
  obtain ⟨i,h⟩ := a
  exact clean x ⟨i,(List.of_mem_zip h).1⟩ bad sx.le (bad.trans_lt sx)

def sideHits {U : Type} {D : Digraph U} (P : Linkage D m) (Q : Linkage D r) (z : ℕ) (A : Set U) :=
  univ.filter fun j ↦ z ≤ (univ.filter fun i ↦
    ∃ x ∈ (P.paths i).verts, x ∈ (Q.paths j).verts ∧ x ∈ A).card

theorem sideCount (sparse : SparseSheet f R b c z K) (hz : 0 < z)
    (region : D ≤ inside f R) (anc : Anchored f R b c Q) (sub : Q.arcGraph ≤ H)
    (clean : Tracks.Clean Q u) (timed : Timed H u P) (min : RelMinimal P Q.arcGraph) (d : Bool) :
    (sideHits P Q z (side u d)).card ≤ 2^m * (K*m) := by
  obtain ⟨sheet,k,C,_,cut,small⟩ := sideMinimal P timed min d
  obtain ⟨l,E,cut',same⟩ := Tracks.cut_clean clean timed sub d
  rw [← same] at small
  by_contra! large
  obtain ⟨pos,contacts⟩ := commonSide (K := K) cut cut' hz large
  exact sparse.inside_arms region sheet (Tracks.clipped cut) (Tracks.clipped cut') pos
    (anc.cut cut') small contacts

end GroupOptimization.GeneralDeltaIP.Flow
