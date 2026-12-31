import GeneralDeltaChallenges.BoxPricing
import GeneralDeltaIP.SmallSets.Results

/-! # Enumerating literal bounds by small sets of literal and digit pairs -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Stable.Box.Guess

open Finset
open Clause (Literal)
open scoped Classical

def width (k : ℕ) := k + k + 1

def slots (n k : ℕ) := (Numbering.fin n).node.prod (Numbering.fin (width k))

variable {n k : ℕ}

/-- Start with the loose bound and add the correction for each selected digit.
Only sets choosing at most one digit per literal are needed for coverage. -/
def decode (S : Finset (Literal (Fin n) × Fin (width k))) (i : Literal (Fin n)) : ℤ :=
  2 * (k : ℤ) + ∑ j : Fin (width k),
    if (i,j) ∈ S then 2 * ((j.val : ℤ) - k - k) + 1 else 0

def guesses (n k K : ℕ) (j : Fin (((slots n k).n + 1)^K)) :=
  decode (k := k) (smallSet (slots n k) K j)

private theorem digit {C : System (Fin n)} {x : Fin n → ℤ} (ok : holds C x)
    (i : Literal (Fin n)) : ∃ j : Fin (width C.k), (j.val : ℤ) = atLit x i + C.k := by
  have bound (u) := (ok.1 u).trans (C.box u)
  have high := bound i
  have low : -atLit x i ≤ (C.k : ℤ) := by
    have h := bound (i.1, !i.2)
    cases hs : i.2 <;> simpa [atLit, act, hs] using h
  refine ⟨⟨(atLit x i + C.k).toNat, by unfold width; omega⟩, ?_⟩
  simp only
  omega

theorem covers (K : ℕ) (C : System (Fin n)) (x : Fin n → ℤ) (ok : holds C x)
    (P : Finset (Literal (Fin n))) (size : P.card ≤ K) :
    ∃ j, guesses n C.k K j = limits C x P := by
  choose d hd using digit ok
  let S := P.image fun i ↦ (i, d i)
  obtain ⟨j, hj⟩ := smallSet_covers (slots n C.k) K S (card_image_le.trans size)
  refine ⟨j, ?_⟩
  rw [guesses, hj]
  funext i
  have mem (a) : (i,a) ∈ S ↔ i ∈ P ∧ d i = a := by
    constructor
    · intro h
      obtain ⟨b, hb, eq⟩ := mem_image.mp h
      obtain ⟨rfl, h'⟩ := Prod.mk.inj eq
      exact ⟨hb, h'⟩
    · rintro ⟨h, rfl⟩
      exact mem_image_of_mem _ h
  by_cases hi : i ∈ P
  · simp [decode, limits, mem, hi, hd i]
    ring
  simp [decode, limits, mem, hi]

end GroupOptimization.GeneralDeltaIP.Stable.Box.Guess
