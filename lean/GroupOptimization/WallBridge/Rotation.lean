module

public import GroupOptimization.WallBridge.Sector

/-!
# A cycle of well-linked sets in a cylindrical wall

Use a sector for each cluster. The horizontal gaps across its boundary
give the connecting linkage. All claims refer to the original host,
including interiors of subdivided edges.
-/

@[expose] public section

namespace GroupOptimization.WallBridge.Sector

open DirectedPaths LinkageWall

variable {V : Type*} {D : Digraph V} {p w : ℕ}
    (hw : 2 ≤ w) (T : WallSubdivision D (p*w)) (i : Fin p)

theorem turn (a b u : Fin w) :
    Through D (span T (horizontal hw i a) ∪ span T (vertical i a b u) ∪
        span T (horizontal hw i b)) (T.branch (entry hw i a)) (T.branch (exit hw i b)) := by
  have hs := registered hw i a b u
  have ha : Through D (span T (horizontal hw i a)) (T.branch (entry hw i a))
      (T.branch (outNail (line i a,lane i a b u))) :=
    Zigzag.row_step T _ _ _ hs.1 (fun _ hr hl ht ↦ ⟨⟨hl,ht.trans hs.2⟩,hr⟩)
  have hb : Through D (span T (horizontal hw i b))
      (T.branch (inNail (line i b,lane i a b u))) (T.branch (exit hw i b)) :=
    Zigzag.row_step T _ _ _ hs.2 (fun _ hr hl ht ↦ ⟨⟨hs.1.trans hl,ht⟩,hr⟩)
  by_cases he : a = b
  · subst b
    refine Through.mono (A := span T (horizontal hw i a))
      (Zigzag.row_step T _ _ _ (width hw i).le (fun _ hr hl ht ↦ ⟨⟨hl,ht⟩,hr⟩))
      Set.subset_union_right
  have hm : Zigzag.Across (vertical i a b u) (line i a,lane i a b u)
      (line i b,lane i a b u) := by
    rcases lt_or_gt_of_ne he with hl|hl
    · refine Zigzag.down (r := line i a) (s := line i b) hl ?_ (fun _ h _ _ ↦ h)
      change (2*w*i.val + 2*u.val + (if a.val ≤ b.val then 0 else 1))%2 = 0
      rw [Nat.mul_assoc,ite_eq_left (show a.val ≤ b.val from hl.le)]
      omega
    refine Zigzag.up (r := line i a) (s := line i b) hl ?_ (fun _ h _ _ ↦ h)
    change (2*w*i.val + 2*u.val + (if a.val ≤ b.val then 0 else 1))%2 = 1
    rw [Nat.mul_assoc,ite_eq_right (show ¬a.val ≤ b.val from hl.not_ge)]
    omega
  have ht := span_transit T hm rfl rfl
  exact ((ha.mono Set.subset_union_left).trans (ht.mono Set.subset_union_right)
    |>.mono Set.subset_union_left).trans (hb.mono Set.subset_union_right)

def panel : Panel D w where
  area := span T (region hw i)
  src := (entry hw i).trans T.branch
  dst := (exit hw i).trans T.branch
  entering a := span T (horizontal hw i a)
  leaving a := span T (horizontal hw i a)
  left _ := span_mono T (fun _ h ↦ h.1)
  right _ := span_mono T (fun _ h ↦ h.1)
  first _ := span_branch T ⟨start hw i,rfl⟩
  last _ := span_branch T ⟨finish hw i,rfl⟩
  diff _ _ h := distinct_ends hw i i
    (congrArg (fun v : WallVert (p*w) ↦ v.1.2) (T.branch.injective h))
  disjointIn := fun _ _ h ↦ span_disjoint T (row_disjoint hw i h)
  disjointOut := fun _ _ h ↦ span_disjoint T (row_disjoint hw i h)
  crossing a b := ⟨fun u ↦ span T (vertical i a b u),
    fun u ↦ span_mono T (placed hw i a b u),
    fun _ _ h ↦ span_disjoint T (col_disjoint i a b h),turn hw T i a b⟩

theorem side_diff (j : Fin p) (a b : Fin w) : exit hw i a ≠ entry hw j b :=
  fun h ↦ distinct_ends hw j i (congrArg (fun v : WallVert (p*w) ↦ v.1.2) h.symm)

def connector : Linkage D w where
  paths a := T.arcPath (edge hw i a)
  disjoint := fun _ _ h ↦ paths_disjoint T _ _
    ((exit hw i).injective.ne h) (side_diff hw i _ _ _)
    (side_diff hw i _ _ _).symm ((entry hw _).injective.ne h)

theorem far (j : Fin p) (h : i ≠ j) (v : V)
    (ha : (connector hw T i).UsesVertex v) : ¬ (connector hw T j).UsesVertex v := by
  obtain ⟨a,ha⟩ := ha
  rintro ⟨b,hb⟩
  have e₁ : exit hw i a ≠ exit hw j b := by
    intro e
    have ht : hi hw i = hi hw j := congrArg (fun v : WallVert (p*w) ↦ v.1.2) e
    exact h (unique hw (finish hw i) (by rw [ht]; exact finish hw j))
  have e₂ : entry hw (after i) a ≠ entry hw (after j) b := by
    intro e
    have ht : lo hw (after i) = lo hw (after j) := congrArg (fun v : WallVert (p*w) ↦ v.1.2) e
    exact h (next_injective (unique hw (start hw _) (by rw [ht]; exact start hw _)))
  exact paths_disjoint T (edge hw i a) (edge hw j b) e₁
    (side_diff hw i _ _ _) (side_diff hw j _ _ _).symm e₂ ha hb

def rotation [Fintype V] [DecidableEq V] (hp : 2 ≤ p) : VertexCycle D w p where
  cluster j := (panel hw T j).cluster
  distinct := fun _ _ h ↦ span_disjoint T (disjoint hw h)
  link j _ := connector hw T j
  from_out j _ := Finset.image_congr (fun a _ ↦ (T.endpoints (edge hw j a)).1)
  to_in j _ := Finset.image_congr (fun a _ ↦ (T.endpoints (edge hw j a)).2)
  avoids j _ a t v hv := by
    by_cases h : j = t
    · subst t
      exact enters T (edge hw j a) (A := region hw j)
        (fun he ↦ next_ne j hp (unique hw (start hw _) he)) hv
    exact leaves T (edge hw j a) (A := region hw t)
      (fun he ↦ h (unique hw (finish hw _) he)) hv
  separate j _ t _ := far hw T j t

end GroupOptimization.WallBridge.Sector
