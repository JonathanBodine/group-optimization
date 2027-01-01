import GeneralDeltaIP.Paper5.Active

/-! # A first tensor slice with many nonzero diagonal entries -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Paper.S5

open Finset PolyHit
open scoped Classical

open Module Matrix
variable {V J K : Type} [Fintype V] [DecidableEq V] [Field K] {d k t : ℕ}

variable {p q : ℕ} [Fact p.Prime] [Fact q.Prime]

theorem highWeight {g : Finset V → ZMod q} (ne : p ≠ q) (deg : Degree d g)
    (first : g ∅ ≠ 0) (A : Matrix V V (ZMod p)) (diag : ∀ i, A i i ≠ 0)
    (high : d ≤ t) (pos : 1 ≤ t) (many : 16*(d+1)*t ≤ Fintype.card V) :
    ∃ X, g X ≠ 0 ∧ t ≤ (univ.filter fun i ↦ active (A i) X).card := by
  let B := univ.filter fun X ↦ g X ≠ 0
  let P := univ.filter fun i ↦ B.card < 2*(d+2)*(B.filter (active (A i))).card
  let E := (univ \ P).filter fun i ↦ ∃ X ∈ B, active (A i) X
  let Z := (univ \ P) \ E
  by_contra! bad
  have sparse (X) (hx : X ∈ B) : (univ.filter fun i ↦ active (A i) X).card ≤ t :=
    (bad X (mem_filter.mp hx).2).le
  have nz : 0 < B.card := card_pos.mpr ⟨∅,mem_filter.mpr ⟨mem_univ _,first⟩⟩
  have sizeP : P.card ≤ 2*(d+2)*t := popularRows A B nz sparse
  have dense : 2 ^ Fintype.card V ≤ 2 ^ d * B.card := by
    convert denseCube deg first using 1
    unfold B
    congr 3
  have sizeE : E.card ≤ (d+1)*t := by
    apply activeCover A B E dense _ (fun i hi ↦ (mem_filter.mp hi).2) sparse
    intro i hi
    exact le_of_not_gt fun h ↦ (mem_sdiff.mp (mem_filter.mp hi).1).2
      (mem_filter.mpr ⟨mem_univ _,h⟩)
  have zero (i) (hi : i ∈ Z) (X) (hx : X ∈ B) : ¬active (A i) X := by
    obtain ⟨u,v⟩ := mem_sdiff.mp hi
    exact fun a ↦ v (mem_filter.mpr ⟨u,X,hx,a⟩)
  have sizeZ : Z.card ≤ (d+1)*(2*d) := by
    apply inactiveCover A B Z dense diag zero
    intro i hi
    by_contra! large
    obtain ⟨X,hx,u⟩ := linearTest ne deg first (A i)
      (U := univ.filter fun v ↦ A i v ≠ 0) (fun v hv ↦ (mem_filter.mp hv).2)
      (by convert large using 1; congr 2)
    exact zero i hi X (mem_filter.mpr ⟨mem_univ _,hx⟩) u
  have a : Z.card = Fintype.card V - P.card - E.card := by
    rw [show Z = (univ \ P) \ E from rfl,card_sdiff_of_subset (filter_subset _ _),
        card_sdiff_of_subset (subset_univ _),card_univ]
  have b : (d+1)*(2*d) ≤ (d+1)*(2*t) := Nat.mul_le_mul_left _ (by omega)
  have c : 2*(d+2)*t + (d+1)*t + (d+1)*(2*t) < 16*(d+1)*t := by
    nlinarith
  omega

end GroupOptimization.GeneralDeltaIP.Paper.S5
