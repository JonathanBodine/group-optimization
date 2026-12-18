module

public import GroupOptimization.WallSweep.Choice
import all GroupOptimization.WallContacts.Sample
import all GroupOptimization.EP.MinimalLinkageWall
import all GroupOptimization.Digraph.OrderedTraversalFence

/-!
# Realizing the two outcomes of the mark sweep

The mark on a pair of paths records its least contact time. Thus
later marks bound even the extra visits of a whole spare path.
-/

namespace GroupOptimization.WallBridge.Sweep

open DirectedPaths FenceClosure OrderedReturns FenceTraversals LinkageWall

variable {V : Type*} {D : Digraph V}
    {p q u v s : ℕ} {P : Linkage D p} {Q : Linkage D q} {t : V → ℤ}

structure Marks (P : Linkage D p) (Q : Linkage D q) (t : V → ℤ) where
  point : Fin p → Fin q → V
  row : ∀ i j, point i j ∈ (P.paths i).verts
  col : ∀ i j, point i j ∈ (Q.paths j).verts
  least : ∀ i j x, x ∈ (P.paths i).verts → x ∈ (Q.paths j).verts → t (point i j) ≤ t x

def Marks.times (A : Marks P Q t) (i : Fin p) (j : Fin q) := t (A.point i j)

private theorem gap (i : Fin v) (j : Fin s) :
    Fin.castAddEmb s i < Fin.natAddEmb v j :=
  show i.val < v+j.val from i.isLt.trans_le (Nat.le_add_right _ _)

variable [DecidableEq V]

/-- The rows supply the lines. Clip the columns using both cutoffs.
Contacts then follow increasing interval order on each row. -/
theorem on_rows (A : Marks P Q t) (S : Strips A.times u (v+s)) (hu : 0 < u)
    (mono : ∀ i, MonotoneOnPath (P.paths i) t)
    (low : ∀ i, Stable (Q.paths (S.path i)) fun x ↦ t x ≤ S.left i)
    (high : ∀ i, Stable (Q.paths (S.path i)) fun x ↦ t x ≤ S.right i) :
    Contacts.Supply P Q u v s := by
  let band i := t ⁻¹' Set.Icc (S.left i+1) (S.right i)
  have hit i j : A.point (S.line j) (S.path i) ∈ band i :=
    ⟨Int.add_one_le_iff.mpr (S.marks i j).1,(S.marks i j).2⟩
  have clips i : ∃ path, IsClip path (Q.paths (S.path i)) (band i) := by
    apply clip_exists ⟨_,A.col _ _,hit i ⟨0,hu⟩⟩
    exact cut_convex (by simpa only [Int.add_sub_cancel] using low i) (high i)
  choose path clip using clips
  let head : Fin v ↪ Fin (v+s) := Fin.castAddEmb s
  let tail : Fin s ↪ Fin (v+s) := Fin.natAddEmb v
  let L := restrictL P S.line
  let T := ofPieces Q (head.trans S.path) (fun i ↦ path (head i)) (fun i ↦ (clip (head i)).1)
  let W := restrictL Q (tail.trans S.path)
  refine Contacts.supply L T W ⟨S.line,fun _ ↦ rfl⟩ ⟨?_,?_⟩
    (head.trans S.path) (tail.trans S.path) (fun i j ↦ S.path.injective.ne (gap i j).ne)
    (fun i ↦ (clip (head i)).1) (fun _ ↦ rfl) ?_
  · intro j i
    exact ⟨_,A.row (S.line j) (S.path (head i)),
      ((clip (head i)).2 _).mpr ⟨A.col _ _,hit (head i) j⟩⟩
  · intro j i i' lt
    apply precedes
    intro x y hx xi hy yi
    by_contra! rev
    have upper := (((clip (head i)).2 _).mp xi).2.2
    have lower := Int.add_one_le_iff.mp (((clip (head i')).2 _).mp yi).2.1
    exact lower.not_ge ((mono (S.line j) hy hx rev).trans
      (upper.trans (S.ordered (head i) (head i') lt)))
  rintro j x ⟨a,hx⟩ h
  obtain ⟨hL,_,y,hy,⟨i,hi⟩,hxy⟩ := hull_iff.mp h
  have bound := (mono (S.line j) hL hy hxy).trans (((clip (head i)).2 _).mp hi).2.2
  have ge := A.least (S.line j) (S.path (tail a)) x hL hx
  exact (S.marks (tail a) j).1.not_ge (ge.trans (bound.trans (S.ordered _ _ (gap i a))))

/-- The columns supply the lines. Clip rows by monotonicity and order the
traversals in reverse. Each upper cutoff is stable on all selected columns,
so the entire inclusive hull lies below the highest retained cutoff. -/
theorem on_columns (A : Marks P Q t) (S : Strips (Function.swap A.times) u (v+s)) (hu : 0 < u)
    (mono : ∀ i, MonotoneOnPath (P.paths i) t)
    (high : ∀ i j, Stable (Q.paths (S.line j)) fun x ↦ t x ≤ S.right i) :
    Contacts.Supply Q P u v s := by
  let band i := t ⁻¹' Set.Icc (S.left i+1) (S.right i)
  have hit i j : A.point (S.path i) (S.line j) ∈ band i :=
    ⟨Int.add_one_le_iff.mpr (S.marks i j).1,(S.marks i j).2⟩
  have clips i : ∃ path, IsClip path (P.paths (S.path i)) (band i) :=
    clip_exists ⟨_,A.row _ _,hit i ⟨0,hu⟩⟩ (mono_convex (mono _) _ _)
  choose path clip using clips
  let head : Fin v ↪ Fin (v+s) := Fin.revPerm.toEmbedding.trans (Fin.castAddEmb s)
  let tail : Fin s ↪ Fin (v+s) := Fin.natAddEmb v
  let L := restrictL Q S.line
  let T := ofPieces P (head.trans S.path) (fun i ↦ path (head i)) (fun i ↦ (clip (head i)).1)
  let W := restrictL P (tail.trans S.path)
  refine Contacts.supply L T W ⟨S.line,fun _ ↦ rfl⟩ ⟨?_,?_⟩
    (head.trans S.path) (tail.trans S.path) (fun i j ↦ S.path.injective.ne (gap i.rev j).ne)
    (fun i ↦ (clip (head i)).1) (fun _ ↦ rfl) ?_
  · intro j i
    exact ⟨_,A.col (S.path (head i)) (S.line j),
      ((clip (head i)).2 _).mpr ⟨A.row _ _,hit (head i) j⟩⟩
  · intro j i i' lt
    apply precedes
    intro x y hx xi hy yi
    by_contra! rev
    have upper := (((clip (head i')).2 _).mp yi).2.2
    have lower := Int.add_one_le_iff.mp (((clip (head i)).2 _).mp xi).2.1
    have prev : head i' < head i := Fin.rev_lt_rev.mpr lt
    exact lower.not_ge ((high (head i') j hy hx rev upper).trans (S.ordered _ _ prev))
  rintro j x ⟨a,hx⟩ h
  obtain ⟨hL,⟨y,hy,⟨i,hi⟩,hxy⟩,_⟩ := hull_iff.mp h
  have bound := high (head i) j hy hL hxy (((clip (head i)).2 _).mp hi).2.2
  have ge := A.least (S.path (tail a)) (S.line j) x hx hL
  exact (S.marks (tail a) j).1.not_ge (ge.trans (bound.trans (S.ordered _ _ (gap i.rev a))))

end GroupOptimization.WallBridge.Sweep
