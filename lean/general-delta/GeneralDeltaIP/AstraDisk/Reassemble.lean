import GeneralDeltaIP.AstraDisk.Halves

/-! # Restoring the split graph after redrawing the remaining halves -/

set_option autoImplicit false
noncomputable section
namespace GroupOptimization.GeneralDeltaIP.Astra.Disk

open Set Metric Function
open scoped Classical

variable {E I : Type} {a b m : E → Plane} {J K : E × Bool → Set Plane}
    {H B F : Set E} {e f : E} {W : Set Plane} {S : I → Set E} {N : Set Sphere}

lemma SplitGraph.reassemble (g : SplitGraph a b m J H W)
    (h : e ∈ H) (ne : a e ≠ b e)
    {L : Halves (H \ {e}) → Set Plane}
    (r : Drawing (moveEnd (a e) (b e) ∘ startHalf a b (H \ {e}))
      (endHalf m (H \ {e})) L ((W ∪ m '' (H \ {e})) \ {a e})) :
    SplitGraph (moveEnd (a e) (b e) ∘ a) (moveEnd (a e) (b e) ∘ b)
      m (restore (H \ {e}) J L) (H \ {e}) (moveEnd (a e) (b e) '' W) := by
  rw [moveEnd.image (g.left h) (g.right h) ne]
  have eq : W \ {a e} ∪ m '' (H \ {e}) = (W ∪ m '' (H \ {e})) \ {a e} := by
    ext z
    constructor
    · rintro (w|w)
      · exact ⟨.inl w.1,w.2⟩
      refine ⟨.inr w,?_⟩
      obtain ⟨f,p,rfl⟩ := w
      intro n
      exact g.fresh f p.1 ((show m f = a e from n).symm ▸ g.left h)
    rintro ⟨w|w,d⟩
    · exact .inl ⟨w,d⟩
    exact .inr w
  refine ⟨g.finite.sdiff,fun f m w ↦ g.fresh f m.1 w.1,g.marks.mono sdiff_subset,?_,?_,?_,?_⟩
  · intro i k
    rw [firstEnd.map,← moveEnd.image (g.left h) (g.right h) ne]
    exact mem_image_of_mem _ (g.ends i k.1)
  · intro i k
    rw [firstEnd.map,restore.live i k]
    exact r.edge ⟨i,k⟩
  · intro i k
    rw [firstEnd.map,restore.live i k,eq,inter_comm]
    exact r.vertices ⟨i,k⟩
  intro i j p q d
  rw [restore.live i p,restore.live j q,eq]
  exact r.meet ⟨i,p⟩ ⟨j,q⟩ (fun n ↦ d (congrArg Subtype.val n))

lemma circles.unique (g : SplitGraph a b m J H W) (sub : ∀ i, S i ⊆ H)
    (c : circles J S) {i j : I} (p : e ∈ S i) (q : e ∈ S j) : i = j := by
  by_contra ne
  exact Set.disjoint_left.mp (c.2 i j ne) (graphTrace.inc p (g.mark (sub i p)))
    (graphTrace.inc q (g.mark (sub i p)))

lemma circles.transport {C D : I → Set Plane} {A : Set Plane} {i : I}
    (dis : ∀ j k, j ≠ k → Disjoint (C j) (C k))
    (fixed : ∀ j, j ≠ i → D j = C j ∧ Disjoint A (C j))
    (move : D i ⊆ A ∪ C i) : ∀ j k, j ≠ k → Disjoint (D j) (D k) := by
  have sep (j) (n : j ≠ i) : Disjoint (D i) (D j) := by
    rw [(fixed j n).1]
    exact Disjoint.mono_left move (disjoint_union_left.mpr ⟨(fixed j n).2,dis i j n.symm⟩)
  intro j k ne
  by_cases u : j = i
  · subst j
    exact sep k ne.symm
  by_cases v : k = i
  · subst k
    exact (sep j ne).symm
  rw [(fixed j u).1,(fixed k v).1]
  exact dis j k ne

end GroupOptimization.GeneralDeltaIP.Astra.Disk
