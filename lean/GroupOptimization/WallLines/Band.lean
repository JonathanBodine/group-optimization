module

public import GroupOptimization.WallLines.Clips
import all GroupOptimization.Digraph.OrderedTraversalFence

/-!
# The middle band and its contact orders

Use the least closed integer interval containing every vertex time of
the selected blocks. In fact any interval containing them works. Only
the central u clusters of each block are needed to select the lines.
-/

namespace GroupOptimization.WallBridge.Lines

open DirectedPaths OrderedReturns FenceTraversals Blocks Finset

variable {V : Type*} [DecidableEq V] {D : Digraph V} {W p u h n g r k : ℕ}
    {P : Chain D W p} {F : Linkage D W} {R : Linkage D r} {T : Timing P R}
    {Z : Set V} {A : Linkage D k} {B : Linkage D g}
    (L : Layout T h u g) (e : Fin n ↪o Fin h)

private theorem lift_rank {U S : DirPath D} {x y : V} (clip : IsClip U S Z)
    (hx : x ∈ U.verts) (hy : y ∈ U.verts)
    (h : Visits.rank U y ≤ Visits.rank U x) :
    Visits.rank S y ≤ Visits.rank S x := by
  obtain ⟨_,hh,_⟩ := infix_offset clip.1
  change pos S y ≤ pos S x
  rw [hh _ hx,hh _ hy]
  exact Nat.add_le_add_left h _

public theorem prepared (hf : Rails P F) (N : Normal P)
    (hz : Covers L e Z) {a : Fin k ↪ Fin W}
    (hA : ∀ i, IsClip (A.paths i) (F.paths (a i)) Z)
    (hB : ∀ i, IsClip (B.paths i) (R.paths (L.kept i)) Z) :
    Nonempty (Frame P Z A B n u) := by
  let box i := (L.block (e i)).central L.pos
  have order i j (h : i < j) : (box i).start+u ≤ (box j).start := by
    have := L.order _ _ (e.strictMono h)
    dsimp [box,Window.central]
    omega
  have zone i : (box i).area P ⊆ Z := fun _ h ↦ hz i (center _ _ h)
  refine ⟨⟨box,order,zone,?_,?_,?_⟩⟩
  · intro i j b
    obtain ⟨v,hv,hx⟩ := hf.visit N (a b) ((box i).idx j)
    exact ⟨v,((hA b).2 _).mpr ⟨hv,zone i ⟨j,(P.cluster _).incoming _ hx⟩⟩,hx⟩
  · rintro i j h b x y hx hy ⟨l,hl⟩ ⟨m,hm⟩
    by_contra! le
    have hh := hf.order N (a b) (((hA b).2 y).mp hy).1 (((hA b).2 x).mp hx).1 hm hl
      (lift_rank (hA b) hx hy le)
    change (box j).start+m.val ≤ (box i).start+l.val at hh
    have := order _ _ h
    omega
  intro i j h b x y hx hy h₁ h₂
  by_contra! le
  have hh := T.mono (L.kept b) (((hB b).2 y).mp hy).1 (((hB b).2 x).mp hx).1
    (lift_rank (hB b) hx hy le)
  exact (L.reverse _ _ (e.strictMono h) y (center _ _ h₂) x (center _ _ h₁)).not_ge hh

end GroupOptimization.WallBridge.Lines
