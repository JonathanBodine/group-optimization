import GeneralDeltaIP.PanelTravel.Leave

/-! # Access to both ends of a clean column from the panel ports -/

namespace GroupOptimization.GeneralDeltaIP.Flow.Panel

open Finset
open scoped Classical

variable {I V : Type} {f : I → Dart V} {h w m n : ℕ}

theorem entry (P : Panel h w m n) (M : Mesh f h w) (pos : 2 ≤ h)
    {l : ℕ} (pad : P.Padded l) {Y : Finset V} (bound : Y.card ≤ l)
    {v : Fin w} (clean : Disjoint (M.line v) (Y : Set V)) (d : Bool) :
    approach f (P.room M) (terminals (P.ports M) d) Y (M.foot pos v d) := by
  obtain ⟨j, safe⟩ := P.clearColumn M bound pad.2.2
  refine ⟨P.ports M (d,j), mem_image.mpr ⟨j, mem_univ _, rfl⟩, ?_⟩
  have free (i : Fin m) : (M.root (P.index (i,j))).1 ∉ Y :=
    Set.disjoint_left.mp safe ⟨P.atRow i, M.mem (P.index (i,j))⟩
  cases d with
  | false =>
    exact ⟨free P.upper, P.leaveUp M pos pad bound clean (r := P.atRow P.upper)
      rfl safe (P.incoming M j)⟩
  | true =>
    refine ⟨free P.lower, P.leaveDown M pos pad bound clean (r := P.atRow P.lower) ?_ safe⟩
    have := P.tall
    simp only [atRow, lower]
    omega

end GroupOptimization.GeneralDeltaIP.Flow.Panel
