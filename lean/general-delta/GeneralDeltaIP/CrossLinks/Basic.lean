import GeneralDeltaChallenges.CrossLinks

/-! # Spatial edges choose both readings and fixed edges choose one -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Cross

open Finset Function Filter
open scoped Classical

open Relations Border Timed Sample

variable {I J K X Y R C S T V W : Type} {a b k m n r s t h d l : ℕ}

theorem read : Read := by
  intro R C S T P hp i j
  have all (b : Bool) : reading P.inner i j b = P.upper i j ∨
      reading P.inner i j b = P.lower i j := by
    obtain ⟨u,v,test⟩ := hp (fun _ : Unit ↦ i) (fun _ : Unit ↦ j)
      (fun _ ↦ 0) (fun _ ↦ if b then 0 else 1)
    have h := test () ()
    have sign : decide ((if b then (0 : ℤ) else 1) ≤ 0) = b := by cases b <;> decide
    simp only [table,sign] at h
    by_contra! bad
    exact (h.1 bad.1).not_ge (h.2 bad.2).le
  refine ⟨all,?_⟩
  intro edge
  have both := all true
  have one := all false
  have bit : ∀ a c d : ZMod 2, a + 1 = c ∨ a + 1 = d → a = c ∨ a = d →
      c ≠ d ∧ ∀ b : Bool, (if b then a + 1 else a) = if b = decide (a = d) then c else d := by
    decide
  unfold spatial at edge
  simpa only [hits,reading,edge,firstBit] using! bit (P.inner.base i j) (P.upper i j)
    (P.lower i j) (by simpa only [reading,edge,ite_true] using both) one

end GroupOptimization.GeneralDeltaIP.Cross
