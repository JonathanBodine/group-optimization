import GeneralDeltaIP.AstraDisk.Reassemble

/-! # One localized contraction, preserving the entire family of cycles -/

set_option autoImplicit false
noncomputable section
namespace GroupOptimization.GeneralDeltaIP.Astra.Disk

open Set Metric Function
open scoped Classical

variable {E I : Type} {a b m : E → Plane} {J K : E × Bool → Set Plane}
    {H B F : Set E} {e f : E} {W : Set Plane} {S : I → Set E} {N : Set Sphere}

lemma SplitGraph.collapse [Finite E] (g : SplitGraph a b m J H W)
    (sub : ∀ i, S i ⊆ H) (c : circles J S) {i : I} (mem : e ∈ S i)
    (more : (S i \ {e}).Nonempty) (op : IsOpen N) (inN : OnePoint.some '' edgeTrace J e ⊆ N) :
    ∃ K, SplitGraph (moveEnd (a e) (b e) ∘ a) (moveEnd (a e) (b e) ∘ b)
      m K (H \ {e}) (moveEnd (a e) (b e) '' W) ∧
      (∀ u : E × Bool, u.1 ∈ H \ {e} →
        (OnePoint.some '' K u) \ N = (OnePoint.some '' J u) \ N ∧
        (firstEnd a b u ≠ a e → K u = J u)) ∧
      circles K (fun j ↦ S j \ {e}) ∧
      ∀ j p q, p ∉ N → q ∉ N →
        (SameSide (graphTrace J (S j)) p q ↔ SameSide (graphTrace K (S j \ {e})) p q) := by
  have he := sub i mem
  have ne := g.nonloop mem (sub i) more (c.1 i)
  obtain ⟨U,s,T,t⟩ := (g.detached he ne).cutoff op inN
  obtain ⟨V,v⟩ := t.grow op inN
  obtain ⟨Y,r⟩ := v.repair
  let A := H \ {e}
  let L := reseal (startHalf a b A) (a e) T Y
  let K := restore A J L
  refine ⟨K,g.reassemble he ne r.drawing,?_,?_⟩
  · intro u k
    unfold K
    rw [restore.live u k]
    exact ⟨r.outside ⟨u,k⟩,r.same ⟨u,k⟩⟩
  have new (j) : graphTrace K (S j \ {e}) = arcs L (parts A (S j)) := by
    unfold K A
    rw [halves.delete (sub j),halves.restore]
  have old (j) (d : j ≠ i) : graphTrace J (S j) = arcs (halves A J) (parts A (S j)) := by
    have off : e ∉ S j := fun p ↦ d (c.unique g sub p mem)
    exact (congrArg (graphTrace J) (sdiff_singleton_eq_self off).symm).trans
      (halves.delete (sub j) e)
  have fixed (j) (d : j ≠ i) : graphTrace K (S j \ {e}) = graphTrace J (S j) ∧
      Disjoint (shade V) (graphTrace J (S j)) := by
    have dis := (c.2 i j d.symm).mono_left (graphTrace.inc mem)
    rw [old j d] at dis
    rw [old j d,new]
    exact r.disjointCycle dis
  have mv : graphTrace K (S i \ {e}) ⊆ shade V ∪ graphTrace J (S i) := by
    rw [new,halves.insert (sub i) mem]
    exact (r.support _).trans (union_subset_union Subset.rfl subset_union_right)
  have ci := c.1 i
  rw [halves.insert (sub i) mem] at ci
  obtain ⟨next,side⟩ := r.circle ci
  refine ⟨⟨?_,circles.transport c.2 fixed mv⟩,?_⟩
  · intro j
    by_cases d : j = i
    · subst j
      rw [new]
      exact next
    rw [(fixed j d).1]
    exact c.1 j
  intro j p q u w
  by_cases d : j = i
  · subst j
    rw [new,halves.insert (sub i) mem]
    exact side p q u w
  rw [(fixed j d).1]

end GroupOptimization.GeneralDeltaIP.Astra.Disk
