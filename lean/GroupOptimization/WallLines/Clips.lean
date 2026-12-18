module

public import GroupOptimization.WallLines.Choose
import all GroupOptimization.WallContacts.Sample
import all GroupOptimization.Digraph.OrderedTraversalFence
import all GroupOptimization.EP.MinimalLinkageWall

/-!
# Actual clips to the middle band

Each kept return supplies its entire intersection with the band.
Among the forward paths discard at most 2r that hit the two cuts.
The suffix properties are applied in the chain graph.
-/

namespace GroupOptimization.WallBridge.Lines

open DirectedPaths OrderedReturns FenceTraversals LinkageWall Blocks Finset

variable {V : Type*} [DecidableEq V] {D : Digraph V} {W p u h n g r k : ℕ}
    {P : Chain D W p} {F : Linkage D W} {R : Linkage D r} {T : Timing P R}
    {Z : Set V} {α ω : ℤ}

@[expose] public def Covers (L : Layout T h u g) (e : Fin n ↪o Fin h) (Z : Set V) :=
  ∀ i, (L.block (e i)).area P ⊆ Z

omit [DecidableEq V] in
public theorem inside (B : Window p (u+4)) (hu : 0 < u) :
    (B.central hu).start = B.start+2 := rfl

public theorem center (B : Window p (u+4)) (hu : 0 < u) :
    (B.central hu).area P ⊆ B.area P :=
  Window.subset (by rw [inside]; omega) (by rw [inside]; omega)

public theorem subset_arcs {A : Linkage D k} {a : Fin k ↪ Fin W}
    (h : ∀ i, IsClip (A.paths i) (F.paths (a i)) Z) :
    A.arcGraph ≤ F.arcGraph ∧ ∀ x, A.UsesVertex x → x ∈ Z := by
  refine ⟨?_,?_⟩
  · rintro x y ⟨i,he⟩
    exact ⟨_,Contacts.belongs (h i).1 he⟩
  rintro x ⟨i,hx⟩
  exact (((h i).2 _).mp hx).2

private theorem cut_stable (hf : Rails P F) {i : Fin W} {b : ℤ}
    (ha : (F.paths i).toDirWalk.Avoids (T.X b)) :
    Stable (F.paths i) (fun x ↦ T.d x ≤ b) := by
  intro x y hx hy hxy
  let Q := (castLink F hf.arcs).paths i
  have s := (T.cut b).2 Q ha
    (⟨pos Q x,List.idxOf_lt_length_of_mem hx⟩ : Fin Q.verts.length)
    (⟨pos Q y,List.idxOf_lt_length_of_mem hy⟩ : Fin Q.verts.length) hxy
  rwa [lookup (P := Q) hx,lookup (P := Q) hy] at s

public theorem forward_clips (L : Layout T h u g) (hf : Rails P F) (N : Normal P)
    {e : Fin n ↪o Fin h} (hn : 0 < n) (hz : Covers L e (T.d ⁻¹' Set.Icc α ω)) :
    ∃ (A : Linkage D (W-2*r)) (a : Fin (W-2*r) ↪ Fin W),
      (∀ i, (F.paths (a i)).toDirWalk.Avoids (T.X (α-1) ∪ T.X ω)) ∧
      ∀ i, IsClip (A.paths i) (F.paths (a i)) (T.d ⁻¹' Set.Icc α ω) := by
  classical
  let X := T.X (α-1) ∪ T.X ω
  let bad := univ.filter fun i ↦ ¬ (F.paths i).toDirWalk.Avoids X
  have size : bad.card ≤ 2*r := (bad_paths F X).trans ((card_union_le ..).trans
    (by have := (T.cut (α-1)).1; have := (T.cut ω).1; omega))
  have big : W-2*r ≤ badᶜ.card := by rw [card_compl,Fintype.card_fin]; omega
  let a := badᶜ.orderEmbOfCardLe big
  have clip (i) : ∃ path, IsClip path (F.paths (a i)) (T.d ⁻¹' Set.Icc α ω) := by
    have miss : (F.paths (a i)).toDirWalk.Avoids X := by
      by_contra h
      exact mem_compl.mp (badᶜ.orderEmbOfCardLe_mem big i) (mem_filter.mpr ⟨mem_univ _,h⟩)
    apply clip_exists
    · let j : Fin n := ⟨0,hn⟩
      let B := L.block (e j)
      obtain ⟨x,hx,hb⟩ := hf.visit N (a i) B.first
      exact ⟨x,hx,hz j ⟨_,(P.cluster B.first).incoming _ hb⟩⟩
    apply cut_convex
    · exact cut_stable hf (fun _ hv h ↦ miss _ hv (mem_union_left _ h))
    exact cut_stable hf (fun _ hv h ↦ miss _ hv (mem_union_right _ h))
  choose Q hQ using clip
  refine ⟨ofPieces F a.toEmbedding Q (fun i ↦ (hQ i).1),a.toEmbedding,?_,hQ⟩
  intro i
  exact of_not_not fun h ↦ mem_compl.mp (badᶜ.orderEmbOfCardLe_mem big i)
    (mem_filter.mpr ⟨mem_univ _,h⟩)

public theorem return_clips (L : Layout T h u g)
    {e : Fin n ↪o Fin h} (hn : 0 < n) (hz : Covers L e (T.d ⁻¹' Set.Icc α ω)) :
    ∃ B : Linkage D g, ∀ i, IsClip (B.paths i) (R.paths (L.kept i)) (T.d ⁻¹' Set.Icc α ω) := by
  have clip i : ∃ path, IsClip path (R.paths (L.kept i)) (T.d ⁻¹' Set.Icc α ω) := by
    let j : Fin n := ⟨0,hn⟩
    obtain ⟨x,hx,hb⟩ := L.meets (e j) i
    exact clip_exists ⟨x,hx,hz j (center _ _ hb)⟩
      (mono_convex (fun _ _ ha hb h ↦ T.mono _ ha hb h) _ _)
  choose Q hQ using clip
  exact ⟨ofPieces R L.kept Q (fun i ↦ (hQ i).1),hQ⟩

end GroupOptimization.WallBridge.Lines
