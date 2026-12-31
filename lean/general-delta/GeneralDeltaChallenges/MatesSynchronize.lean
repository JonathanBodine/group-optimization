import GeneralDeltaChallenges.MatesSum
import GeneralDeltaChallenges.MatesBook
import GeneralDeltaChallenges.MatesFill

/-! # Synchronized matching coordinates and prefixes -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Mates

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Border Timed Signal

variable {I J K L R C S T E F V W : Type}
    {a b k m n r s t h d l : ℕ}

abbrev Arg (T : Type) (d : ℕ) := ZMod 2 × Fin d × Bits T

def charge (D : Book n S T d) (i : Label n) : Arg T d → Bits (Fin d) :=
  fun r ↦ (r.1 + D.shift i r.2.1 r.2.2) • D.weight i

def letter (D : Book n S T d) (i : Label n) :=
  (D.shift i,D.weight i,prefixAt (fun j ↦ charge D (j,i.2)) i.1)

def header (D : Book n S T d) :=
  (D.blank,D.report,fun b : Bool ↦ ∑ j, charge D (j,b))

structure Embeds (M : Matching n) (N : Matching m) (D : Book n S T d)
    (E : Book m S T d) (g : Label n → Label m) : Prop extends Aligned M N g where
  head : header D = header E
  same : ∀ i, letter D i = letter E (g i)

def BookWords : Prop :=
  ∀ {S T : Type} [Fintype S] [Fintype T] {d : ℕ}
    (n : ℕ → ℕ) (M : ∀ i, Matching (n i)) (D : ∀ i, Book (n i) S T d)
    (k : ℕ), (∀ i, (breaks (M i)).ncard ≤ k) →
    ∃ i j, i < j ∧ ∃ g, Embeds (M i) (M j) (D i) (D j) g

def Conserved : Prop :=
  ∀ {S T : Type} {n m d : ℕ} {M : Matching n} {N : Matching m}
    {D : Book n S T d} {E : Book m S T d} {g : Label n → Label m},
    Embeds M N D E g → (∀ i, ¬primary N i → E.weight i = 0) →
    ∀ v t z, joined N g v →
      balance E.weight (residual E v t z) = balance D.weight (residual D (v ∘ g) t z)

end GroupOptimization.GeneralDeltaIP.Mates
