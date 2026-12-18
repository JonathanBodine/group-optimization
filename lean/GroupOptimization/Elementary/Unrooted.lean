module

public import GroupOptimization.Elementary.Bramble
public import GroupOptimization.Digraph.Menger
public import GroupOptimization.EP.MinimalLinkageWall
public import GroupOptimization.EP.BrambleDichotomy
public import Mathlib.Computability.Primrec.Basic

/-!
# Paper II, Theorem 7.2

The tower height is fixed before choosing the order or the graph.
Its evaluation is primitive recursive. Work directly at the requested
wall order and discard loops only while applying the LinkageWall and BrambleWall
lemmas. Every simple path of the original graph is still present.
-/

namespace GroupOptimization.Elementary

open DirectedPaths LinkageWall BrambleWall
open scoped Classical

universe u

public theorem tower_primrec (h : ℕ) : Primrec (tower h) := by
  induction h with
  | zero => exact Primrec.nat_add.comp Primrec.id (Primrec.const 2)
  | succ h ih =>
    have hp : Primrec₂ ((· ^ ·) : ℕ → ℕ → ℕ) := Primrec₂.unpaired'.1 Nat.Primrec.pow
    exact hp.comp (Primrec.const 2) ih

private theorem join_chain {V : Type*} {R S : V → V → Prop} {l : List V}
    (hr : l.IsChain R) (hs : l.IsChain S) : l.IsChain (fun x y ↦ R x y ∧ S x y) := by
  induction l with
  | nil => simp
  | cons a l ih =>
    cases l with
    | nil => simp
    | cons b l =>
      rw [List.isChain_cons_cons] at hr hs ⊢
      exact ⟨⟨hr.1, hs.1⟩, ih hr.2 hs.2⟩

private def eraseLoops {V : Type*} (D : Digraph V) : SimpleDigraph V :=
  ⟨⟨fun x y ↦ D.Adj x y ∧ x ≠ y⟩, fun _ h ↦ h.2 rfl⟩

private theorem bramble {V : Type*} [DecidableEq V] {D : Digraph V} {B : Finset (Finset V)}
    (hb : SimpleIsIntersectingBramble D B) : SimpleIsIntersectingBramble (eraseLoops D).val B := by
  refine ⟨fun b h ↦ ⟨(hb.1 b h).1, ?_⟩, hb.2⟩
  intro x hx y hy
  obtain ⟨p, hp, hq, hi⟩ := (hb.1 b h).2 _ hx _ hy
  have hn : p.verts.Pairwise (· ≠ ·) := p.nodup
  let r : DirPath (eraseLoops D).val :=
    ⟨⟨p.verts, p.nonempty, join_chain p.chain hn.isChain⟩, p.nodup⟩
  exact ⟨r, hp, hq, hi⟩

/-- One positive, primitive recursive, fixed-height bound over all finite digraphs. -/
public theorem unrooted :
    ∃ h : ℕ, Primrec (tower h) ∧ (∀ q, 0 < tower h q) ∧
      ∀ q : ℕ, 2 ≤ q → ∀ (V : Type u) [Fintype V] [DecidableEq V]
        (D : Digraph V) (B : Finset (Finset V)),
        SimpleIsIntersectingBramble D B → SimpleHittingNumberGe B (tower h q) →
        Nonempty (WallSubdivision D q) := by
  have x := Small.base (s := id (α := ℕ))
  obtain ⟨h, hh⟩ := x.hitting x.contactRows x.contactCols
  refine ⟨h, tower_primrec h, fun q ↦ lt_of_lt_of_le (by decide) (two_le h q), ?_⟩
  intro q hq V _ _ D B hb large
  obtain ⟨z,K,ez,eK,hz,hK,contacts⟩ := LinkageWall.explicit.{u} q hq
  obtain ⟨T,eT,_,alt⟩ := BrambleWall.explicit.{u} q z K hq hz hK
  have le : T ≤ tower h q := by rw [eT, ez, eK]; exact hh q
  have hit : SimpleHittingNumberGe B T := fun X hx ↦ le.trans (large X hx)
  let L := eraseLoops D
  have wall : Nonempty (WallSubdivision L.val q) := by
    rcases alt V L B (bramble hb) hit with w | ⟨A,p,r,P,Q,hp,wl,anchor,minimal,common⟩
    · exact w
    exact contacts V L A p r P Q hp wl anchor minimal common
  exact wall.map fun w ↦ w.map (Function.Embedding.refl V) fun e ↦ e.1

end GroupOptimization.Elementary
