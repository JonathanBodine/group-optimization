module

public import GroupOptimization.WallLines.Trail
import all GroupOptimization.Digraph.OrderedTraversalFence
import all GroupOptimization.EP.MinimalLinkageWall

/-!
# Middle blocks and their transversals

For any set of u+s forward paths we can build one horizontal per block.
It meets at least the first u selected paths. Its contacts with the two
opposite families follow the block order and its reverse, respectively.
-/

namespace GroupOptimization.WallBridge.Lines

open DirectedPaths FenceClosure OrderedReturns FenceTraversals Blocks Finset

variable {V : Type*} [DecidableEq V] {D : Digraph V} {W p n f g u v s : ℕ}

public structure Frame (P : Chain D W p) (Z : Set V) (A : Linkage D f) (B : Linkage D g)
    (n u : ℕ) where
  box : Fin n → Window p u
  order : ∀ i j, i < j → (box i).start+u ≤ (box j).start
  zone : ∀ i, (box i).area P ⊆ Z
  covers : ∀ i j a, ∃ x ∈ (A.paths a).verts, x ∈ (P.cluster ((box i).idx j)).inputs
  forward : ∀ i j, i < j → ∀ a x y, x ∈ (A.paths a).verts → y ∈ (A.paths a).verts →
    x ∈ (box i).area P → y ∈ (box j).area P →
      Visits.rank (A.paths a) x < Visits.rank (A.paths a) y
  backward : ∀ i j, i < j → ∀ b x y, x ∈ (B.paths b).verts → y ∈ (B.paths b).verts →
    x ∈ (box j).area P → y ∈ (box i).area P →
      Visits.rank (B.paths b) x < Visits.rank (B.paths b) y

public theorem ordered_paths {P : Chain D W p} {Z : Set V}
    {A : Linkage D f} {B : Linkage D g}
    (C : Frame P Z A B n u) (N : Normal P) (c : Fin (u+s) ↪ Fin f) :
    ∃ T : Linkage D n,
      (∀ i (j : Fin u), Meets (T.paths i) (A.paths (c (j.castAdd s)))) ∧
      (∀ a i j, i<j → PrecedesOn (A.paths a) (T.paths i) (T.paths j)) ∧
      (∀ b i j, i<j → PrecedesOn (B.paths b) (T.paths j) (T.paths i)) ∧
      T.arcGraph ≤ P.graph ∧ ∀ x, T.UsesVertex x → x ∈ Z := by
  choose x xa xi using fun i (j : Fin u) ↦ C.covers i j (c (j.castAdd s))
  choose Q _ visits stay using fun i ↦ trail N (C.box i) (x i) (xi i)
  let path i : DirPath D := castPath (Q i) (fun e ↦ P.sub (arc_adj e))
  have distinct : Pairwise fun i j ↦ (path i).verts.Disjoint (path j).verts := by
    intro i j h v hi hj
    rcases h.lt_or_gt with ht|ht
    · exact Set.disjoint_left.mp (Window.separate P (C.order i j ht)) (stay i v hi) (stay j v hj)
    exact Set.disjoint_left.mp (Window.separate P (C.order j i ht)) (stay j v hj) (stay i v hi)
  let T : Linkage D n := ⟨path,distinct⟩
  refine ⟨T,fun i j ↦ ⟨x i j,visits i j,xa i j⟩,?_,?_,?_,?_⟩
  · exact fun a i j h ↦ LinkageWall.precedes (fun x y hx hi hy hj ↦
      C.forward i j h a x y hx hy (stay i x hi) (stay j y hj))
  · exact fun b i j h ↦ LinkageWall.precedes (fun x y hx hj hy hi ↦
      C.backward i j h b x y hx hy (stay j x hj) (stay i y hi))
  · rintro _ _ ⟨i,e⟩
    exact arc_adj (P := (Q i).toDirWalk) e
  rintro x ⟨i,hx⟩
  exact C.zone i (stay i x hx)

@[expose] public def Choice {f g : ℕ} (H : Digraph V) (Z : Set V)
    (A : Linkage D f) (B : Linkage D g) (u v s : ℕ) : Prop :=
  ∃ (L : Linkage D u) (T : Linkage D v) (M : Linkage D s),
    OrderedSelection L T M ∧
    ((Subfamily L A ∧ Subfamily M B) ∨ (Subfamily L B ∧ Subfamily M A)) ∧
    T.arcGraph ≤ H ∧ ∀ x, T.UsesVertex x → x ∈ Z

end GroupOptimization.WallBridge.Lines
