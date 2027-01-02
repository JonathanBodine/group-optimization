import GroupOptimization.DeltaModularIP.Shared.Segments.Separated
import GroupOptimization.DeltaModularIP.Shared.Track.Lists

/-! # Two repeated rounds suffice for a simultaneous track assignment -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Segments

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Border Timed Signal Mates PairDual Track

variable {I J K L R C S T E F V W : Type}
    {a b k m n r s t h d l : ℕ}

theorem layoutsOf (same : (
    ∀ {K : Type} [Fintype K] {n k : ℕ}, Fintype.card K ≤ k →
      ∀ f : Fin (n+1) × Fin (k^(n+1)+1) → K, ∃ u v, u < v ∧
        ∀ i, f (i,u) = f (i,v))) (away : (
    ∀ {n r d : ℕ} {S T K : Type} {P : Road n S T}
      (L : Plan (rounds P r) K d) (u v : Fin r), path P → u < v →
      (∀ i, L.place (i,u) = L.place (i,v)) →
      ∀ i j, i ≠ j → parity i = parity j → L.place (i,u) = L.place (j,u) →
        separate (fun x ↦ (L.pos (side u v x)).val) i j)) (pick : (
    ∀ {n r d k : ℕ} {S T K : Type} {P : Road n S T}
      (L : Plan (rounds P r) K d) (u v : Fin r) (_e : K × Fin 2 ↪ Fin k), u < v →
      (∀ i, L.place (i,u) = L.place (i,v)) → compatible L →
      (∀ i j, i ≠ j → parity i = parity j → L.place (i,u) = L.place (j,u) →
        separate (fun x ↦ (L.pos (side u v x)).val) i j) →
      Nonempty (Layout P k))) :
    ∀ h : ℕ, ∃ k : ℕ, ∀ {n : ℕ} (P : Road n (Fin h) (Fin h)),
      path P → admissible P → Nonempty (Layout P k) := by
  intro h
  obtain ⟨k,assign⟩ := prepare h
  refine ⟨k*2,?_⟩
  intro n P inc good
  let r := k^(n+1)+1
  have validR : valid (rounds P r) := good _ _ _ _
  obtain ⟨K,_,d,L,bd,_,agree⟩ := assign (S := Fin h) (T := Fin h)
    (Fintype.card_fin _).le (Fintype.card_fin _).le _ validR
  obtain ⟨u,v,lt,eq⟩ := same (n := n) bd L.place
  obtain ⟨e⟩ : Nonempty (K × Fin 2 ↪ Fin (k*2)) := by
    apply Embedding.nonempty_of_card_le
    simpa only [Fintype.card_prod,Fintype.card_fin] using Nat.mul_le_mul_right 2 bd
  exact pick L u v e lt eq agree (away L u v inc lt eq)

end GroupOptimization.DeltaModularIP.Shared.Segments

end

/-! # The two readings can be placed consecutively on compatible tracks -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Segments

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

theorem separated :
    open Relations Border Timed Signal Mates PairDual Track in
    ∀ {n r d : ℕ} {S T K : Type} {P : Road n S T}
      (L : Plan (rounds P r) K d) (u v : Fin r), path P → u < v →
      (∀ i, L.place (i,u) = L.place (i,v)) →
      ∀ i j, i ≠ j → parity i = parity j → L.place (i,u) = L.place (j,u) →
        separate (fun x ↦ (L.pos (side u v x)).val) i j := separatedOf earlyLate

theorem selectSegments :
    open Relations Border Timed Signal Mates PairDual Track in
    ∀ {n r d k : ℕ} {S T K : Type} {P : Road n S T}
      (L : Plan (rounds P r) K d) (u v : Fin r) (_e : K × Fin 2 ↪ Fin k), u < v →
      (∀ i, L.place (i,u) = L.place (i,v)) → compatible L →
      (∀ i j, i ≠ j → parity i = parity j → L.place (i,u) = L.place (j,u) →
        separate (fun x ↦ (L.pos (side u v x)).val) i j) →
      Nonempty (Layout P k) := selectOf earlyLate

theorem layouts :
    open Relations Border Timed Signal Mates PairDual Track in
    ∀ h : ℕ, ∃ k : ℕ, ∀ {n : ℕ} (P : Road n (Fin h) (Fin h)),
      path P → admissible P → Nonempty (Layout P k) := layoutsOf common separated selectSegments

end GroupOptimization.DeltaModularIP.Shared.Segments

end
