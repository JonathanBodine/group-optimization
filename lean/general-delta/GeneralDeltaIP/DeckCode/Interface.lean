import GeneralDeltaChallenges.Proposals
import TrimodularIP.SearchCode.Compose

/-! # One proposal for a fixed set of pins and two guesses -/

namespace GroupOptimization.GeneralDeltaIP.Stable

open Finset GroupSFM.Machine TrimodularIP.Margin
open scoped Classical

def DealCode (K r : ℕ) : Prop :=
  ∀ {Ω : Type} {src : Ω → Value} {n : Ω → ℕ}
    {G : ∀ i, Graph (Fin (n i))} {A : ∀ i, Finset (Fin (n i))}
    {w : ∀ i, Fin (n i) → ℤ} {P Y U : ∀ i, Finset (Fin (n i))},
    Binary src (fun i ↦ input (G i) (A i) (w i)) →
    Binary src (fun i ↦ (Numbering.fin (n i)).bits (P i)) →
    Binary src (fun i ↦ (Numbering.fin (n i)).bits (Y i)) →
    Binary src (fun i ↦ (Numbering.fin (n i)).bits (U i)) →
    (∀ i, Pack (G i) (A i) r) → (∀ i, P i ⊆ A i) → (∀ i, (P i).card ≤ K) →
    ∃ a : ∀ i, Proposal (Fin (n i)),
      (∀ i, Deal (G i) (A i) (w i) (P i) (Y i) (U i) (a i)) ∧
      Binary src (fun i ↦ (a i).encode (Numbering.fin (n i)))

end GroupOptimization.GeneralDeltaIP.Stable
