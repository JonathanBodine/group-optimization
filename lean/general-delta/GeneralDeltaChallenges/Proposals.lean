import GeneralDeltaChallenges.Improve
import GeneralDeltaChallenges.PerturbWeights

/-! # Enumerating ordinary candidates and adjusted profits -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Stable

open Finset Matrix
open scoped Classical

open GroupSFM.Machine GroupConstrainedIP

structure Proposal (V : Type) where
  set : Finset V
  price : V → ℤ

variable {V : Type} [DecidableEq V] [Fintype V] {m : ℕ}

def Proposal.encode (L : Numbering V) (a : Proposal V) :=
  Value.pair (L.bits a.set) (L.weights a.price)

def catalogue (L : Numbering V) (a : Fin m → Proposal V) :=
  Value.vec m fun j ↦ (a j).encode L

structure Deal (G : Graph V) (A : Finset V) (w : V → ℤ) (P Y₀ U₀ : Finset V)
    (a : Proposal V) : Prop where
  fixed : pinned G A w P (Y₀ ∩ P) a.set
  respects : Independent G (Y₀ ∩ P) → a.set ∩ P = Y₀ ∩ P
  price : ∀ Y U, Y ∩ P = Y₀ ∩ P → U ∩ P = U₀ ∩ P →
    ∀ p, priced P (budget w) p → beats G A Y U (w+p) → beats G A Y U a.price

def Deck (K : ℕ) (G : Graph V) (A : Finset V) (w : V → ℤ) (a : Fin m → Proposal V) :=
  ∀ P ⊆ A, P.card ≤ K → ∀ Y U : Finset V, Y.card ≤ K → U.card ≤ K →
    ∃ i, Deal G A w P Y U (a i)

def Finds (g : ℕ) {n : ℕ} (G : Graph (Fin n)) (A : Finset (Fin n)) (w : Fin n → ℤ)
    (a : Fin m → Proposal (Fin n)) :=
  ∀ {H : Type} [AddCommGroup H] [Fintype H] (l : Fin n → H) (Y : Finset (Fin n)),
    Fintype.card H ≤ g → wins G A (tilt w) l Y →
      ∃ j, (a j).set = Y ∨ goodPrice G A (a j).price Y

def CatalogueCode : Prop :=
  ∀ g r : ℕ, ∃ (q : ICode) (d e : ℕ),
    ∀ {n : ℕ} (G : Graph (Fin n)) (A : Finset (Fin n)) (w : Fin n → ℤ),
      Pack G A r → let x := input G A w
      Runs q d e (Gain.cost x) x fun out ↦ ∃ m : ℕ, ∃ a : Fin m → Proposal (Fin n),
        Finds g G A w a ∧ out = catalogue (Numbering.fin n) a

end GroupOptimization.GeneralDeltaIP.Stable
