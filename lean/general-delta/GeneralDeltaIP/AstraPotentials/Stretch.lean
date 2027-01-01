import GeneralDeltaIP.AstraPotentials.Height
import GeneralDeltaIP.AstraPotentials.Gap

/-! # Unbounded motion outside a vacant band preserves all small readings -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Astra.Potentials

open Matrix Polyhedra IP GroupConstrainedIP GroupSFM GroupSFM.Machine
open scoped Classical

open Finset Paper.S6 Paper.S6.Potential FlowPrivate ResiduePatterns Stable Stable.Box
open Stable.Clause (Literal)

variable {n : ℕ}


namespace Limits

variable {A : Limits n} {t : Entries} {x : Vec ℤ n} {i j : Literal (Fin n)} {b : ℤ}


variable {l r h : ℤ}

def expandAt (l r : ℤ) (x : Vec ℤ n) := fun i ↦ stretch l r (x i)

theorem literal_stretch (hl : 0 ≤ l) (i : Literal (Fin n)) :
    atLit (expandAt l r x) i = stretch l r (atLit x i) := by
  unfold atLit act expandAt
  split
  · rfl
  exact (stretch_neg _ _ hl).symm

theorem literal_band (e : ∀ i, band l h (x i)) (j : Literal (Fin n)) :
    band l h (atLit x j) := by
  unfold atLit act
  split
  · exact e _
  exact band_neg (e _)

theorem site_stretch (hl : 0 ≤ l) (p : Site n) :
    value (expandAt l r x) p = stretch l r (value x p) := by
  cases p with
  | none => exact (stretch_zero _ hl).symm
  | some i => exact literal_stretch hl i

theorem site_band (hl : 0 ≤ l) (e : ∀ i, band l h (x i)) (p : Site n) :
    band l h (value x p) := by
  cases p with
  | none => exact .inl (by simpa [value] using hl)
  | some i => exact literal_band e i

theorem keep (hl : 0 ≤ l) (hr : 0 ≤ r) (e : ∀ i, band l h (x i))
    (p : Reading n) (small : |diff p x| ≤ h) : diff p (expandAt l r x) = diff p x := by
  unfold diff
  rw [site_stretch hl,site_stretch hl]
  exact stretch_diff hl hr (site_band hl e _) (site_band hl e _) small

theorem unchanged (hl : 0 ≤ l) (hr : 0 ≤ r) (e : ∀ i, band l (A.height t) (x i))
    (v : A.valid x) : A.valid (expandAt l r x) := by
  constructor
  · intro i b o
    rw [literal_stretch hl]
    have a := stretch_bound hl hr (literal_band e i) (v := 0)
      (.inl (by simpa using hl)) (abs_le.mp (singleHeight t o)).2
      (by simpa using v.1 i b o)
    rwa [stretch_zero r hl,sub_zero] at a
  intro i j ne b o
  rw [literal_stretch hl,literal_stretch hl]
  have a := stretch_bound hl hr (literal_band e i) (band_neg (literal_band e j))
    (abs_le.mp (doubleHeight t o)).2 (by simpa using v.2 i j ne b o)
  rwa [stretch_neg r _ hl,sub_neg_eq_add] at a

theorem enclosed {P : Vec ℤ n → Prop} (h : confined P) (v : A.valid x)
    (stay : ∀ y, A.valid y → (∀ p, |diff p x| ≤ (A.height t : ℤ) → diff p y = diff p x) → P y) :
    holds (A.system t) x := by
  obtain ⟨r,bound⟩ := h
  obtain ⟨l,hl,u,e⟩ := gap x (A.height t)
  have hr : 0 ≤ (r : ℤ) := Nat.cast_nonneg _
  have p := stay _ (unchanged (t := t) hl hr e v) (keep hl hr e)
  refine padded v fun i ↦ le_of_not_gt fun large ↦ ?_
  exact (bound _ p i).not_gt (stretch_large hl (u.trans_lt large))

end Limits

end GroupOptimization.GeneralDeltaIP.Astra.Potentials
