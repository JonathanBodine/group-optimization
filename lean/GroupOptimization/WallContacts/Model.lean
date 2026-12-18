module

public import GroupOptimization.WallVisits.Main
public import GroupOptimization.Digraph.ResidualOrdering

/-!
# Subpaths of distinct members and spare paths

Paper II, Lemma C.2. The two families in the hypothesis are the
specified subpaths. Only the v selected traversals can be shortened
again. The s spare members of the same family are kept whole.
-/

@[expose] public section

namespace GroupOptimization.WallBridge.Contacts

open DirectedPaths FenceClosure OrderedReturns FenceTraversals Elementary

variable {V : Type*} {D : Digraph V} {p q r k w : ℕ}

def Pieces (P : Linkage D p) (U : Linkage D r) :=
  ∃ e : Fin p ↪ Fin r, ∀ i, (P.paths i).IsSubpath (U.paths (e i))

def Crosses (P : Linkage D p) (Q : Linkage D q) :=
  ∀ i j, ∃ x ∈ (P.paths i).verts, x ∈ (Q.paths j).verts

/-- L consists of whole lines. T and S use disjoint indices of Q.
Even where a spare path could meet a line away from the selected
traversals, it must avoid the entire inclusive contact hull. -/
def Supply (P : Linkage D p) (Q : Linkage D q) (u v s : ℕ) :=
  ∃ (L : Linkage D u) (T : Linkage D v) (S : Linkage D s),
    Subfamily L P ∧ OrderedTraversals L T ∧
    (∃ (e : Fin v ↪ Fin q) (f : Fin s ↪ Fin q), (∀ i j, e i ≠ f j) ∧
      (∀ i, (T.paths i).IsSubpath (Q.paths (e i))) ∧ (∀ j, S.paths j = Q.paths (f j))) ∧
    (∀ x, S.UsesVertex x → ¬ T.UsesVertex x) ∧
    ∀ i x, S.UsesVertex x → x ∉ contactHull (L.paths i) {y | T.UsesVertex y}

theorem supply {u v s : ℕ} {P : Linkage D p} {Q : Linkage D q}
    (L : Linkage D u) (T : Linkage D v) (S : Linkage D s)
    (hl : Subfamily L P) (ht : OrderedTraversals L T)
    (e : Fin v ↪ Fin q) (f : Fin s ↪ Fin q) (hne : ∀ i j, e i ≠ f j)
    (he : ∀ i, (T.paths i).IsSubpath (Q.paths (e i)))
    (hf : ∀ j, S.paths j = Q.paths (f j))
    (miss : ∀ i x, S.UsesVertex x → x ∉ contactHull (L.paths i) {y | T.UsesVertex y}) :
    Supply P Q u v s := by
  refine ⟨L,T,S,hl,ht,⟨e,f,hne,he,hf⟩,?_,miss⟩
  rintro x ⟨j,hj⟩ ⟨i,hi⟩
  rw [hf j] at hj
  exact Q.disjoint (hne i j) ((he i).sublist.subset hi) hj

abbrev Args := ℕ × ℕ × ℕ

def size (a : Args) := a.1 + a.2.1 + a.2.2

end GroupOptimization.WallBridge.Contacts
