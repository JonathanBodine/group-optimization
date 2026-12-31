import GeneralDeltaIP.OrderPorts.Roots
import GeneralDeltaIP.OrderPorts.Normalize

/-!
# Comparing vertices by admissible potentials

Order vertices by every tied potential with allowed tiny readings. A
monotone potential with tiny readings again has allowed readings, because
each of its strict comparisons must be witnessed with that sign. A paid
reading forces a strict increase, as otherwise negation is monotone too.
-/

namespace GroupOptimization.GeneralDeltaIP.Packing.OrderPort

open Finset Assembly StarRefinement Signed

variable {I : Type} {a n v K : ℕ} {D : Ports I a n} {G : Graph v a}
  {P : (Fin n → ℝ) → Prop}


def Fits (D : Ports I a n) (G : Graph v a) (p : Fin v → ℤ) : Prop :=
  Tied D G p ∧ ∀ i, D.allow i (D.read (tension G p) i) ∧ Tiny (D.read (tension G p) i)

def compares (D : Ports I a n) (G : Graph v a) (x y : Fin v) : Prop :=
  ∀ p, Fits D G p → p x ≤ p y

abbrev order (D : Ports I a n) (G : Graph v a) : Preorder (Fin v) where
  le := compares D G
  lt x y := compares D G x y ∧ ¬ compares D G y x
  le_refl _ _ _ := le_rfl
  le_trans _ _ _ h g p hp := (h p hp).trans (g p hp)

def Preserves (D : Ports I a n) (G : Graph v a) (p : Fin v → ℤ) : Prop :=
  ∀ x y, compares D G x y → p x ≤ p y

variable {p : Fin v → ℤ}

theorem preserves_tied (mono : Preserves D G p) : Tied D G p := by
  intro i f eq
  exact le_antisymm (mono _ _ fun q fit ↦ (fit.1 i f eq).le)
    (mono _ _ fun q fit ↦ (fit.1 i f eq).ge)

private theorem witness (mono : Preserves D G p) {x y : Fin v} (lt : p x < p y) :
    ∃ q, Fits D G q ∧ q x < q y := by
  by_contra! rev
  exact lt.not_ge (mono y x rev)

variable (h : D.Valid (.cographic v G) K P) (base : Fin v)
include h base

theorem allow_of_mono (mono : Preserves D G p) (i : I)
    (tiny : Tiny (D.read (tension G p) i)) : D.allow i (D.read (tension G p) i) := by
  apply allow_of_signs _ h i (balanced_read _ _ _) tiny
  · intro j pos
    rw [read_tension h base, sub_pos] at pos
    obtain ⟨q, fit, lt⟩ := witness mono pos
    exact ⟨_, (fit.2 i).1, (fit.2 i).2, by rw [read_tension h base, sub_pos]; exact lt⟩
  · intro j neg
    rw [read_tension h base, sub_neg] at neg
    obtain ⟨q, fit, lt⟩ := witness mono neg
    exact ⟨_, (fit.2 i).1, (fit.2 i).2, by rw [read_tension h base, sub_neg]; exact lt⟩

theorem paid_increase (fit : Fits D G p) {i : I}
    (paid : D.Paid i (D.read (tension G p) i)) :
    ∃ x y, compares D G x y ∧ p x < p y := by
  by_contra! rev
  have mono : Preserves D G (-p) := fun x y xy ↦ neg_le_neg (rev x y xy)
  have flip : D.read (tension G (-p)) i = -D.read (tension G p) i := by
    funext j
    rw [Pi.neg_apply, read_tension h base, read_tension h base, Pi.neg_apply, Pi.neg_apply]
    omega
  apply paid.2
  rw [← flip]
  apply allow_of_mono h base mono i
  rw [flip]
  exact fun j ↦ by simpa using (fit.2 i).2 j

end GroupOptimization.GeneralDeltaIP.Packing.OrderPort
