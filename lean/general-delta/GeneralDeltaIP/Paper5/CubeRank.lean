import GeneralDeltaIP.Paper5.Fourier
import Mathlib.LinearAlgebra.Matrix.Rank

/-! # The Boolean points annihilated by a matrix and the support of its columns -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Paper.S5

open Finset PolyHit
open scoped Classical

open Module Matrix
variable {V J K : Type} [Fintype V] [DecidableEq V] [Field K] {d k t : ℕ}

variable [Fintype J]

omit [DecidableEq V] in
theorem columnCover (A : Matrix J V K) (small : ∀ i, (univ.filter fun j ↦ A j i ≠ 0).card ≤ t)
    (all : ∀ j, ∃ i, A j i ≠ 0) : Fintype.card J ≤ A.rank * t := by
  obtain ⟨I,g,inj,span,ind⟩ := exists_linearIndependent' K A.col
  let _ : Finite I := Finite.of_injective g inj
  let _ := Fintype.ofFinite I
  have rank : A.rank = Fintype.card I := by
    rw [rank_eq_finrank_span_cols,← span,finrank_span_eq_card ind]
  let S (i : I) := univ.filter fun j ↦ A j (g i) ≠ 0
  have cover : (univ : Finset J) ⊆ univ.biUnion S := by
    intro j _
    obtain ⟨i,n⟩ := all j
    have h : A.col i ∈ Submodule.span K (Set.range (A.col ∘ g)) := by
      rw [span]
      exact Submodule.subset_span ⟨_,rfl⟩
    obtain ⟨c,e⟩ := (Submodule.mem_span_range_iff_exists_fun K).mp h
    by_contra bad
    have z (x : I) : A j (g x) = 0 := by
      by_contra m
      exact bad (mem_biUnion.mpr ⟨x,mem_univ _,mem_filter.mpr ⟨mem_univ _,m⟩⟩)
    apply n
    change A.col i j = 0
    rw [← e]
    simp [Finset.sum_apply,z]
  calc
    _ = (univ : Finset J).card := card_univ.symm
    _ ≤ _ := card_le_card cover
    _ ≤ ∑ i : I, (S i).card := card_biUnion_le
    _ ≤ ∑ _ : I, t := sum_le_sum fun i _ ↦ small (g i)
    _ = _ := by simp [rank]

def silent (A : Matrix J V K) (X : Finset V) := ∀ j, ∑ v ∈ X, A j v = 0

theorem cubeNull (A : Matrix J V K) :
    2 ^ A.rank * (univ.filter (silent A)).card ≤ 2 ^ Fintype.card V := by
  obtain ⟨I,g,inj,span,ind⟩ := exists_linearIndependent' K A.col
  let _ : Finite I := Finite.of_injective g inj
  let _ := Fintype.ofFinite I
  let S := univ.image g
  have rank : A.rank = S.card := by
    rw [rank_eq_finrank_span_cols,← span,finrank_span_eq_card ind]
    simp [S,card_image_of_injective _ inj]
  let M := A.submatrix id g
  have inject : Function.Injective M.mulVec := mulVec_injective_iff.mpr ind
  let bit (X : Finset V) (i : I) : K := if g i ∈ X then 1 else 0
  have part (X : Finset V) (j : J) : (M *ᵥ bit X) j = ∑ v ∈ X ∩ S, A j v := by
    have eq : X ∩ S = (univ.filter fun i ↦ g i ∈ X).image g := by
      ext v
      simp [S]
      grind
    rw [eq,sum_image inj.injOn,sum_filter]
    simp [mulVec,dotProduct,bit,M]
  let B := univ.filter (silent A)
  have sub : B.card ≤ (univ \ S).powerset.card := by
    refine card_le_card_of_injOn (fun X ↦ X \ S) (fun X _ ↦ mem_powerset.mpr
      (sdiff_subset_sdiff (subset_univ X) Subset.rfl)) ?_
    intro X hx Y hy eq
    change X \ S = Y \ S at eq
    have bx := (mem_filter.mp hx).2
    have by' := (mem_filter.mp hy).2
    have same : bit X = bit Y := by
      apply inject
      ext j
      have total (U : Finset V) (h : silent A U) :
          (M *ᵥ bit U) j + ∑ v ∈ U \ S, A j v = 0 := by
        rw [part,sum_inter_add_sum_sdiff]
        exact h j
      have e := total X bx
      rw [eq] at e
      exact add_right_cancel (e.trans (total Y by').symm)
    ext v
    by_cases m : v ∈ S
    · obtain ⟨i,_,rfl⟩ := mem_image.mp m
      have e := congrFun same i
      by_cases u : g i ∈ X <;> by_cases w : g i ∈ Y <;> simp [bit,u,w] at e ⊢
    simpa [m] using (show v ∈ X \ S ↔ v ∈ Y \ S by rw [eq])
  rw [rank]
  refine (Nat.mul_le_mul_left _ sub).trans_eq ?_
  rw [card_powerset,card_sdiff_of_subset (subset_univ S),card_univ,
    ← pow_add,Nat.add_sub_of_le (card_le_univ _)]

end GroupOptimization.GeneralDeltaIP.Paper.S5
