import GeneralDeltaIP.MeshArrangement.Panels

/-! # Producing all the candidate rectangles in one mesh -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Flow

open Finset Matrix Module Cap
open scoped Classical

open Relation DirectedPaths

variable {U I V : Type} {f : I → Dart V} {D : Digraph (State V)}
    {A B C : Set V} {x y z : State V} {R X : Finset V}
    {h w m n b c s k : ℕ} {M : Mesh f h w}
variable {P Q : Panel h w m n} {a t q : ℕ} {i j : Fin h} {u v : Fin w}

private theorem fitPanels (M : Mesh f h w) (pos : 2 ≤ h) {l : ℕ}
    (wide : t*n + 79*(t*l) < w) (high : 2*(l+1) + m + 2*(l+1) ≤ h)
    (deep : 4*(8*k)+2 ≤ m) (even : m % 2 = 0) (many : l < n)
    (persist : Persistent f R (t*l)) (fixed : FixedMesh M R (t*l) 78) :
    Arrangement f k l t := by
  have ends (i : Fin t) : i.val*n+n ≤ t*n :=
    (Nat.succ_mul _ _).symm.le.trans (Nat.mul_le_mul_right _ i.isLt)
  let B (i : Fin t) : Panel h w m n :=
    ⟨2*(l+1),i.val*n,by omega,(ends i).trans (by omega),by omega,by omega⟩
  have gap {i j : Fin t} (ij : i < j) :
      Disjoint ((B i).strip M) ((B j).strip M) :=
    (B i).strip_gap (B j) M
      ((Nat.succ_mul _ _).symm.le.trans (Nat.mul_le_mul_right _ ij))
  apply arrangePanels M pos wide persist fixed B (fun _ ↦ ⟨le_rfl,high,many⟩)
    (fun _ _ ↦ rfl) _ ends deep even
  intro i j ne
  exact (lt_or_gt_of_ne ne).elim gap (fun ji ↦ (gap ji).symm)

theorem meshArrangement : MeshArrangement := by
  intro k l t _
  let m := 4*(8*k)+2
  let n := l+1
  let s := t*n + 79*(t*l) + (2*(l+1) + m + 2*(l+1)) + 2
  refine ⟨t*l,s,by unfold s; omega,?_⟩
  intro I V _ f R persist M fixed
  refine fitPanels (n := n) (m := m) M ?_ ?_ ?_ le_rfl ?_ (Nat.lt_succ_self _) persist fixed
  all_goals simp only [s,m]; omega

end GroupOptimization.GeneralDeltaIP.Flow
