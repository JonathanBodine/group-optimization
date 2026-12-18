import GroupOptimization.Minimization.HeightOutput

/-! # Concatenating computed arrays -/

namespace GroupOptimization.GroupSFM.Machine.Run

open Polyhedra

variable {Ω : Type*} {E : Env Ω} {p q : Ω → ℕ}

/-- Concatenate two arrays with the identity encoding. -/
theorem appendArray {a : ∀ u, Fin (p u) → Value} {b : ∀ u, Fin (q u) → Value}
    (ha : SP E (fun u ↦ .vec (p u) (a u))) (hb : SP E (fun u ↦ .vec (q u) (b u))) :
    SP E (fun u ↦ .vec (p u + q u) (Fin.append (a u) (b u))) :=
  concat (U := fun _ ↦ Value) (encode := fun _ ↦ id) (x := a) (y := b) ha hb

theorem appendHeights {a : ∀ u, Vec ℤ (p u)} {b : ∀ u, Vec ℤ (q u)}
    (ha : SP E (fun u ↦ .heights (a u))) (hb : SP E (fun u ↦ .heights (b u))) :
    SP E (fun u ↦ .heights (Fin.append (a u) (b u))) := by
  refine (ha.appendArray hb).congr fun u ↦ congrArg (Value.vec _) ?_
  funext i
  induction i using Fin.addCases <;> simp

end GroupOptimization.GroupSFM.Machine.Run
