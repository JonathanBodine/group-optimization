import GeneralDeltaIP.Paper3.WallProgramSplit
import GeneralDeltaIP.Paper3.WallProgramProgress

/-! # Compiling the search with two remaining graph operations

Depth depends only on the fixed cap and distance bounds. Each step
tries the two disjoint subgrids and a balanced subgrid. A failed
branch is harmless since a positive reply is independently checked.
-/

noncomputable section

set_option autoImplicit false

namespace GroupOptimization.GeneralDeltaIP.Paper.S3.Subwall.Program

open Matrix GroupSFM GroupSFM.Machine GroupConstrainedIP
open scoped Classical

open WallGraph GeneralDeltaIP.Wall Replication Relations Function OddPivot

open Cap

theorem recurse (balance : BalanceCode) (route : RouteCode) (D k : ℕ)
    {Ω : Type} {E : Env Ω} {G : Ω → Host} {u : ∀ i, Node (G i) k}
    {r : Ω → ℕ} {H : ∀ i, Matrix (Fin (r i)) (Fin (G i).N) ℤ}
    (U : SP E fun i ↦ (u i).data) (A : SP E fun i ↦ .integerMatrix (H i))
    (cap : ∀ i, rho (Cap.rowSpace (H i)) ≤ D) :
    ∃ out, SP E out ∧ ∀ i, reply (u i) (Cap.rowSpace (H i)) (out i) := by
  induction k with
  | zero =>
    obtain ⟨R,v⟩ := route U
    exact leaf U A v
  | succ k ih =>
    have f : SP E (fun i ↦ indices (u i).f) := U.snd.fst
    have cut : SP E (fun i ↦ .integerMatrix ((H i).submatrix id (u i).f)) := A.pickColumns f
    have proj (i) : Cap.rowSpace ((H i).submatrix id (u i).f) = copies (Cap.rowSpace (H i)) (u i).f :=
      span_read _ _
    obtain ⟨_,b,e⟩ := graphCode U
    obtain ⟨w,x,h⟩ := outsideWord (D := D) cut b f.len fun i ↦ by
      rw [proj]
      exact (copies_le _ (u i).inj).1.trans (cap i)
    obtain ⟨c,t,g⟩ := balance k U x
    refine merge (H := fun i ↦ Cap.rowSpace (H i))
      (fun i ↦ (u i).squareCrop false) (fun i ↦ (u i).squareCrop true) c ?_
      (ih (childCode U (squareCode false U))) (ih (childCode U (squareCode true U)))
      (ih (childCode U t))
    intro i
    have yes := h i
    rw [proj,e] at yes
    exact progress yes.1 yes.2 (c i) (g i)

theorem reduction : Reduction := by
  intro balance route D B Ω E G u r H U A cap near
  obtain ⟨out,o,h⟩ := recurse balance route D (2*D+2*B) U A cap
  choose ok y eq ans done using h
  exact ⟨y,(o.congr eq).snd,fun i ↦ ans i (done i
    ((read_cost (cap i) (u i).inj (near i)).trans (Nat.le_add_right _ 2)))⟩

end GroupOptimization.GeneralDeltaIP.Paper.S3.Subwall.Program
