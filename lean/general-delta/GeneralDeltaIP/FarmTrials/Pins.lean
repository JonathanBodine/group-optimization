import GeneralDeltaIP.FarmTrials.Tilt
import GeneralDeltaIP.GuessBounds.Basic

/-! # Guessing unit neighbourhoods on a bounded number of coordinates -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Terrain.Sorted.Farm.Trials

open Finset Stable Stable.Box
open Stable.Clause (Literal)

variable {n s t k : ℕ} {x z : Fin n → ℤ}

def cap (k : ℕ) (d : Literal (Fin n) → ℤ) (b : Bool) (i : Fin n) :=
  min (2 * (k:ℤ)) (d (i,b))

def low (k : ℕ) (d : Literal (Fin n) → ℤ) := -(cap k d false)
def high (k : ℕ) (d : Literal (Fin n) → ℤ) := cap k d true

abbrev count (n k t : ℕ) := ((Guess.slots n k).n + 1)^(2*t)

def limitsAt (n k t : ℕ) := Guess.guesses n k (2*t)

theorem separates (F : Farm n s) (k : ℕ) (d : Literal (Fin n) → ℤ) :
    F.Separates (low k d) (high k d) (digits n k) (scale n k) := by
  have bound (u : Fin n → ℤ) (h : ∀ i, low k d i ≤ u i ∧ u i ≤ high k d i) :
      restricts k u := by
    intro i
    have a := h i
    simp only [high,low,cap,Pi.neg_apply] at a
    rw [abs_le]
    omega
  exact fun x y _ _ hx hy ↦ unique (bound x hx) (bound y hy)

private def cube (n k : ℕ) : System (Fin n) where
  k := k
  upper := fun _ ↦ k
  bound := fun _ _ ↦ 2 * (k:ℤ)
  box := fun _ ↦ le_rfl
  symm := fun _ _ ↦ rfl

/-- Pin both signs to the unit neighbourhood. The outward sign suffices
for optimality, and the other sign preserves the temporary maximizer. -/
theorem pin (bound : ∀ i, |x i| ≤ 2 * (k:ℤ) - 1) (even : ∀ i, x i % 2 = 0)
    (near : ∀ i, |z i - x i| ≤ 1) (T : Finset (Fin n)) (size : T.card ≤ t) :
    ∃ j : Fin (count n k t), let d := limitsAt n k t j
      (∀ i, low k d i ≤ z i ∧ z i ≤ high k d i) ∧
      ∀ u : Fin n → ℤ, (∀ i, low k d i ≤ u i ∧ u i ≤ high k d i) →
        ∀ i ∈ T, (z i - x i) * (u i - z i) ≤ 0 := by
  let a := fun i ↦ x i / 2
  have ok : holds (cube n k) a := by
    constructor
    · rintro ⟨i,b⟩
      have h := abs_le.mp (bound i)
      cases b <;> simp only [atLit,act,cube,a,Bool.false_eq_true,↓reduceIte] <;> omega
    intro i j e
    exact False.elim (lt_irrefl _ e.2)
  have small : (T ×ˢ (univ : Finset Bool)).card ≤ 2*t := by
    rw [card_product,card_univ,Fintype.card_bool]
    omega
  obtain ⟨j,hj⟩ := Guess.covers (2*t) _ _ ok _ small
  refine ⟨j,?_⟩
  dsimp only [limitsAt]
  erw [hj]
  constructor
  · intro i
    have h := abs_le.mp (bound i)
    have e := even i
    have b := abs_le.mp (near i)
    by_cases hi : i ∈ T <;>
      simp [high,low,cap,limits,atLit,act,cube,a,hi] <;> omega
  intro u hu i hi
  have b := abs_le.mp (near i)
  have e := even i
  have h := hu i
  simp [high,low,cap,limits,atLit,act,cube,a,hi] at h
  rw [mul_nonpos_iff]
  omega

end GroupOptimization.GeneralDeltaIP.Terrain.Sorted.Farm.Trials
