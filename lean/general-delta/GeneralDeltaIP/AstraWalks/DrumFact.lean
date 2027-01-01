import GeneralDeltaChallenges.AstraWalksSector

/-! # J.5. Zero-label fence from a rooted wall -/
noncomputable section
namespace GroupOptimization.GeneralDeltaIP.AstraWalks.Returns
open GeneralDeltaIP.Flow GainGraphs Finset Marks DirectedPaths FenceClosure Orbits
open scoped Classical

variable {V I G : Type} {f : I → Dart V} {γ δ : I → G} {X R : Finset V} {S : Finset I}
  {x y z : State V} {T : Finset (State V)} {i : I} {φ : State V → G}
  {Ω : Finset V → Finset (State V)} {D : Digraph (State V)} {r w n m b p : ℕ}


open Atoms
variable {a d e j : Cell r w} {h : a.Next d} {k : e.Next j} {F : Mosaic D r w}
  {s l q : ℕ} {A B : Set V} {C : Set (Cell r w)}




theorem budget_pos (g m : ℕ) (hg : 2 ≤ g) : m ≤ budget g m := by
  have z : m ≤ pieces g m := by
    unfold pieces
    nlinarith [Nat.zero_le (g*m^2)]
  unfold budget
  exact z.trans ((Nat.le_succ _).trans (Nat.le_mul_of_pos_left _ (by positivity)))

theorem margin_hg (g b : ℕ) : 2*(faults b+1) ≤ marginSize g b ∧ 3 ≤ marginSize g b := by
  unfold marginSize; omega

theorem order_hg (g b : ℕ) : budget g (faults b) < orderSize g b := by
  unfold orderSize; omega

end GroupOptimization.GeneralDeltaIP.AstraWalks.Returns
