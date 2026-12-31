import GeneralDeltaChallenges.SampleMoves
import GeneralDeltaIP.SampleProject.Results

/-! # Bounded local offsets stabilize -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Sample

open Finset Function Filter
open scoped Classical

open Relations

variable {I J K X Y : Type} {a b k m n r s t h d l : ℕ}

theorem boundedDiff (U : Ultrafilter X)
    (i j : X → ℤ) (d : ℤ) (small : ∀ᶠ x in U, |i x - j x| ≤ d) :
    ∃ t : ℤ, ∀ᶠ x in U, i x = j x + t := by
  let f (x : X) : Option (Fin (2*d.natAbs+1)) :=
    if h : |i x - j x| ≤ d then some ⟨(i x - j x + d).toNat,by
      rw [abs_le] at h
      omega⟩ else none
  obtain ⟨c,hc⟩ := stable U f
  obtain ⟨y,hy,ey⟩ := (small.and hc).exists
  refine ⟨i y - j y,?_⟩
  filter_upwards [small,hc] with x hx ex
  have e := ex.trans ey.symm
  simp only [f,dite_eq_left hx,dite_eq_left hy,Option.some.injEq] at e
  have ev := congrArg Fin.val e
  dsimp only at ev
  rw [abs_le] at hx hy
  omega

theorem offset : Offset := fun G ↦ boundedDiff G.one

end GroupOptimization.GeneralDeltaIP.Sample
