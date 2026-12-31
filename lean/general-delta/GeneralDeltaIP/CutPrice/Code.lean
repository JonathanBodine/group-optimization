import GeneralDeltaIP.CutPrice.Pair
import GeneralDeltaIP.Complement.Results

/-! # Completing an independent presentation of both projections -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Gain.Cut

open Finset Matrix Module Cap
open scoped Classical

open GroupSFM GroupSFM.Machine GroupConstrainedIP TrimodularIP.Margin

variable {Ω : Type} {src : Ω → Value} {n p : Ω → ℕ}
  {H : ∀ i, Matrix (Fin (p i)) (Fin (n i)) ℤ}
  {s : ∀ i, Fin (n i) → Bool} {L R : ∀ i, Block (n i)}

theorem complete (seed : Binary src (fun _ ↦ Seed.seed true))
    (data : Binary src (fun i ↦ .integerMatrix (H i)))
    (bits : Binary src (fun i ↦ mask (s i)))
    (left : Binary src (fun i ↦ (L i).input)) (right : Binary src (fun i ↦ (R i).input))
    (basis : ∀ i, LinearIndependent ℚ (overQ (H i)).row)
    (l : ∀ i, Projects (rowSpace (H i)) (s i) false (L i))
    (r : ∀ i, Projects (rowSpace (H i)) (s i) true (R i)) :
    ∃ B : ∀ i, Block (n i), Binary src (fun i ↦ (B i).input) ∧
      ∀ i, LinearIndependent ℚ (overQ (B i).T).row ∧
        rowSpace (B i).T = separate (rowSpace (H i)) (s i) ∧
        (B i).extra = (glued (s i) (L i) (R i)).input := by
  have both := stackCode seed left.fst right.fst
  obtain ⟨_,P,prog,ok⟩ := complementCode seed data both basis
  refine ⟨fun i ↦ ⟨_,stack (H i) (P i),(glued (s i) (L i) (R i)).input⟩,
    (stackCode seed data prog).pair (bits.pair (left.pair right)), fun i ↦ ⟨(ok i).full,?_,rfl⟩⟩
  have incl := (separate_eq (rowSpace (H i)) (s i)).1
  have eq : rowSpace (L i).T ⊔ rowSpace (R i).T = separate (rowSpace (H i)) (s i) :=
    glued_space (l i) (r i)
  exact (ok i).span.trans (by rw [Complement.stack_space,eq,sup_eq_right.mpr incl])

end GroupOptimization.GeneralDeltaIP.Gain.Cut
