import GeneralDeltaChallenges.Proposals
import GeneralDeltaIP.StableAlternative.Results
import GeneralDeltaIP.PerturbWeights.Results
import GeneralDeltaIP.PinnedSets.Basic
import GeneralDeltaIP.Improve.Results

/-! # A deck contains a successful guess for every labelled optimum -/

namespace GroupOptimization.GeneralDeltaIP.Stable

open Finset
open scoped Classical

variable {n m : ℕ} {G : Graph (Fin n)} {A P Y U T : Finset (Fin n)} {w : Fin n → ℤ}

theorem makeDeal {S : Fin m → Finset (Fin n)} {Z : Bid.Solution (Fin n) m}
    (fixed : pinned G A w P (Y ∩ P) T)
    (ok : Independent G (Y ∩ P) → T ∩ P = Y ∩ P)
    (rep : Bid.Covers G A w P S)
    (bound : Bid.Bound w (budget w) P (coeff Y U) S Z) :
    Deal G A w P Y U ⟨T, Bid.adjust w Z⟩ := by
  refine ⟨fixed, ok, ?_⟩
  intro B D sameY sameU p box gap
  refine Bid.improve G A P B D w p (coeff Y U) S rep box gap ?_ Z bound
  intro i hi
  have hy : i ∈ B ↔ i ∈ Y := by simpa [hi] using congrArg (fun R ↦ i ∈ R) sameY
  have hu : i ∈ D ↔ i ∈ U := by simpa [hi] using congrArg (fun R ↦ i ∈ R) sameU
  simp [coeff, hy, hu]

/-- A deck need only enumerate the two intersections with the price support. -/
private theorem exact_guess {K : ℕ} {a : Fin m → Proposal (Fin n)}
    (deck : Deck K G A w a) (inside : P ⊆ A) (size : P.card ≤ K) (Y U : Finset (Fin n)) :
    ∃ j, Deal G A w P Y U (a j) := by
  obtain ⟨j, fixed, ok, price⟩ := deck P inside size (Y ∩ P) (U ∩ P)
    ((card_le_card inter_subset_right).trans size)
    ((card_le_card inter_subset_right).trans size)
  simp only [inter_assoc, inter_self] at fixed ok price
  exact ⟨j, fixed, ok, price⟩

theorem decksFind (g : ℕ) : ∃ K : ℕ, ∀ {n m : ℕ} (G : Graph (Fin n)) (A : Finset (Fin n))
    (w : Fin n → ℤ) (a : Fin m → Proposal (Fin n)), Deck K G A (tilt w) a → Finds g G A w a := by
  obtain ⟨K, alternatives⟩ := stableAlternative g
  refine ⟨K, ?_⟩
  intro n m G A w a deck H _ _ l Y order best
  obtain ⟨P, inside, size, fixed | gap⟩ := alternatives G A (tilt w) l Y order best
  · obtain ⟨j, guess⟩ := exact_guess deck inside size Y ∅
    have ind : Independent G (Y ∩ P) :=
      fun _ hi _ hj ↦ best.2.1 (mem_inter.mp hi).1 (mem_inter.mp hj).1
    have upper := fixed _ guess.fixed.1 guess.fixed.2.1 (guess.respects ind)
    have lower := guess.fixed.compare best.1 best.2.1 rfl
    exact ⟨j, .inl ((perturbWeights w _ _).1 (le_antisymm upper lower))⟩
  obtain ⟨U, p, closed, box, beats⟩ := gap
  obtain ⟨j, guess⟩ := exact_guess deck inside size Y U
  exact ⟨j, .inr (priceGap G A Y U (a j).price best.1 best.2.1 closed
    (guess.price Y U rfl rfl p box beats))⟩

end GroupOptimization.GeneralDeltaIP.Stable
