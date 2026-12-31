import GeneralDeltaChallenges.Buffers
import GeneralDeltaIP.PanelBasics.Results

/-! # Physical separation at the upper and lower sides of a panel -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Flow

open Finset Matrix Module Cap
open scoped Classical

open Relation DirectedPaths

variable {U I V : Type} {f : I → Dart V} {D : Digraph (State V)}
    {A B C : Set V} {x y z : State V} {R X : Finset V}
    {h w m n b c s k : ℕ} {M : Mesh f h w}
variable {P Q : Panel h w m n} {a t q : ℕ} {i j : Fin h} {u v : Fin w}

namespace Panel

theorem beyond (P : Panel h w m n) (M : Mesh f h w) {r : Fin h}
    (outside : r.val < P.top ∨ P.top + m ≤ r.val) (u : Fin w) :
    Disjoint (M.cell (r,u)) (P.room M) := by
  apply Set.disjoint_left.mpr
  intro z hz inRoom
  obtain ⟨⟨i,j⟩,_,hz',_⟩ := P.in_zone M inRoom
  have eq : r = P.atRow i := congrArg Prod.fst (M.separate hz hz')
  rw [eq] at outside
  simp only [atRow] at outside
  omega

theorem incoming (P : Panel h w m n) (M : Mesh f h w) (j : Fin n) :
    Disjoint (M.cell (P.index (P.upper,j)) \ {(M.root (P.index (P.upper,j))).1})
      (P.room M) := by
  apply Set.disjoint_left.mpr
  rintro z ⟨hz,ne⟩ inRoom
  obtain ⟨i,_,hz',special⟩ := P.in_zone M inRoom
  obtain rfl := P.index_inj (M.separate hz' hz)
  exact ne (special rfl)

end Panel

end GroupOptimization.GeneralDeltaIP.Flow
