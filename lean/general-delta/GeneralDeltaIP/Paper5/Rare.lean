import GeneralDeltaIP.Paper5.CubeRank

/-! # The rank of the rows rarely activated by a polynomial test -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Paper.S5

open Finset PolyHit
open scoped Classical

open Module Matrix
variable {V J K : Type} [Fintype V] [DecidableEq V] [Field K] {d k t : ℕ}

def active (r : V → K) (X : Finset V) := ∑ v ∈ X, r v ≠ 0

omit [DecidableEq V] [Fintype V] in
theorem silentMass (A : Matrix (Fin k) V K) (B : Finset (Finset V))
    (pos : 0 < k) (rare : ∀ i, 2*k*(B.filter (active (A i))).card ≤ B.card) :
    B.card ≤ 2 * (B.filter (silent A)).card := by
  let M := univ.biUnion (fun i ↦ B.filter (active (A i)))
  have count : 2*M.card ≤ B.card := by
    apply Nat.le_of_mul_le_mul_left _ pos
    calc
      _ = (2*k) * M.card := by ring
      _ ≤ 2*k * ∑ i, (B.filter (active (A i))).card := Nat.mul_le_mul_left _ card_biUnion_le
      _ = ∑ i, 2*k*(B.filter (active (A i))).card := mul_sum _ _ _
      _ ≤ ∑ _ : Fin k, B.card := sum_le_sum fun i _ ↦ rare i
      _ = _ := by simp
  have sub : B \ M ⊆ B.filter (silent A) := by
    intro X hx
    obtain ⟨m,n⟩ := mem_sdiff.mp hx
    exact mem_filter.mpr ⟨m,fun i ↦ by
      by_contra h
      exact n (mem_biUnion.mpr ⟨i,mem_univ _,mem_filter.mpr ⟨m,h⟩⟩)⟩
  have := (le_card_sdiff M B).trans (card_le_card sub)
  omega

theorem rareRank [Fintype J] (A : Matrix J V K) (B : Finset (Finset V))
    (dense : 2 ^ Fintype.card V ≤ 2 ^ d * B.card)
    (rare : ∀ i, 2*(d+2)*(B.filter (active (A i))).card ≤ B.card) :
    A.rank ≤ d+1 := by
  by_contra! big
  obtain ⟨I,g,inj,span,ind⟩ := exists_linearIndependent' K A.row
  let _ : Finite I := Finite.of_injective g inj
  let _ := Fintype.ofFinite I
  have rank : A.rank = Fintype.card I := by
    rw [rank_eq_finrank_span_row,← span,finrank_span_eq_card ind]
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Fin (d+2)) ≤ Fintype.card I by rw [Fintype.card_fin,← rank]; omega)
  let M := A.submatrix (g ∘ e) id
  have h : M.rank = d+2 := by
    have li : LinearIndependent K M.row := ind.comp e e.injective
    rw [rank_eq_finrank_span_row,finrank_span_eq_card li,Fintype.card_fin]
  have size := silentMass M B (by omega) (fun i ↦ rare (g (e i)))
  have sub : B.filter (silent M) ⊆ univ.filter (silent M) := filter_subset_filter _ (subset_univ _)
  let z := (univ.filter (silent M)).card
  have low : 2 ^ Fintype.card V ≤ 2 ^ d * (2 * z) :=
    dense.trans (Nat.mul_le_mul_left _ (size.trans (Nat.mul_le_mul_left _ (card_le_card sub))))
  have high := cubeNull M
  rw [h,pow_add] at high
  have bound : 2 * 2 ^ Fintype.card V ≤ 2 ^ Fintype.card V := by
    apply le_trans (Nat.mul_le_mul_left 2 low)
    convert high using 1
    unfold z
    ring
  have nz : 0 < 2 ^ Fintype.card V := by positivity
  omega

omit [DecidableEq V] in
theorem popularRows (A : Matrix V V K) (B : Finset (Finset V)) (nz : 0 < B.card)
    (sparse : ∀ X ∈ B, (univ.filter fun i ↦ active (A i) X).card ≤ t) :
    (univ.filter fun i ↦ B.card < 2*k*(B.filter (active (A i))).card).card ≤ 2*k*t := by
  let S := univ.filter fun i ↦ B.card < 2*k*(B.filter (active (A i))).card
  have total : ∑ i, (B.filter (active (A i))).card ≤ t * B.card := by
    calc
      _ = ∑ i, ∑ X ∈ B, if active (A i) X then (1 : ℕ) else 0 := by
        simp only [sum_boole,Nat.cast_id]
      _ = ∑ X ∈ B, ∑ i, if active (A i) X then (1 : ℕ) else 0 := sum_comm
      _ ≤ ∑ _X ∈ B, t := sum_le_sum fun X hx ↦ by
        rw [sum_boole,Nat.cast_id]
        exact sparse X hx
      _ = _ := by simp [mul_comm]
  apply Nat.le_of_mul_le_mul_right _ nz
  calc
    _ = ∑ _i ∈ S, B.card := by simp [S]
    _ ≤ ∑ i ∈ S, 2*k*(B.filter (active (A i))).card :=
      sum_le_sum fun i hi ↦ le_of_lt (mem_filter.mp hi).2
    _ ≤ ∑ i, 2*k*(B.filter (active (A i))).card :=
      sum_le_sum_of_subset (subset_univ _)
    _ = 2*k * ∑ i, (B.filter (active (A i))).card := (mul_sum _ _ _).symm
    _ ≤ 2*k * (t * B.card) := Nat.mul_le_mul_left _ total
    _ = _ := (mul_assoc _ _ _).symm

end GroupOptimization.GeneralDeltaIP.Paper.S5
