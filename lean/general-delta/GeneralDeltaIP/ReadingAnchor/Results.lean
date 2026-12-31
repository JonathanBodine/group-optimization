import GeneralDeltaChallenges.ReadingCap
import GeneralDeltaIP.ReadingBox.Results

/-! # A coordinate forced to vanish by the internal readings

On a smallest unbalanced set, the zero set of an annihilating vector
cannot be proper. A balancing of the zero set would extend to its
complement using the signs of the nonzero coordinates.
-/

namespace GroupOptimization.GeneralDeltaIP.Gain.Reading

open Finset Matrix
open Stable.Box (act atLit)
open Stable.Clause (Literal Balanced)
open scoped Classical

variable {N m : ℕ} {A : Matrix (Fin N) (Fin m) ℤ} {B S : Finset (Fin m)}
    {x : Fin m → ℤ}

private theorem cancel (null : ∀ e, internal A B e → (A *ᵥ x) e = 0)
    (i j : Literal (Fin m)) (hi : i.1 ∈ B) (hj : j.1 ∈ B)
    (ban : (physical A).ban i j) : atLit x i + atLit x j = 0 := by
  obtain ⟨ne, ⟨e,s⟩, eq⟩ := ban
  have h := null e ⟨s, i, j, hi, hj, ne, eq⟩
  rw [← unit_dot, ← unit_dot, ← add_dotProduct, ← eq]
  cases s
  · change -(A e) ⬝ᵥ x = 0
    rw [neg_dotProduct, show A e ⬝ᵥ x = 0 from h, neg_zero]
  exact h

private theorem zero_iff (i : Literal (Fin m)) : atLit x i = 0 ↔ x i.1 = 0 := by
  cases h : i.2 <;> simp [atLit, act, h]

private theorem pos_iff (i : Literal (Fin m)) (ne : x i.1 ≠ 0) :
    (decide (0 < x i.1) == i.2) = true ↔ 0 < atLit x i := by
  cases h : i.2 <;> simp [atLit, act, h]
  omega

private theorem extend (sub : S ⊆ B)
    (null : ∀ e, internal A B e → (A *ᵥ x) e = 0)
    (balanced : Balanced (physical A) (S.filter fun i ↦ x i = 0)) :
    Balanced (physical A) S := by
  obtain ⟨c, ok⟩ := balanced
  refine ⟨fun i ↦ if x i = 0 then c i else decide (0 < x i), ?_⟩
  intro i j hi hj ban
  have eq := cancel null i j (sub hi) (sub hj) ban
  have same : x i.1 = 0 ↔ x j.1 = 0 := by
    rw [← zero_iff i, ← zero_iff j]
    omega
  by_cases z : x i.1 = 0
  · have zj := same.mp z
    simp only [z, zj, ↓reduceIte]
    exact ok i j (mem_filter.mpr ⟨hi,z⟩) (mem_filter.mpr ⟨hj,zj⟩) ban
  have zj := mt same.mpr z
  simp only [z, zj, ↓reduceIte]
  intro colors
  have iff := pos_iff i z
  rw [colors, pos_iff j zj] at iff
  have ne := mt (zero_iff i).mp z
  omega

theorem anchor : Anchor := by
  intro N m A B odd
  let bad := B.powerset.filter fun S ↦ ¬ Balanced (physical A) S
  have mem : B ∈ bad := mem_filter.mpr ⟨mem_powerset.mpr le_rfl, odd⟩
  obtain ⟨S, hS, small⟩ := exists_min_image bad card ⟨B, mem⟩
  have sub := mem_powerset.mp (mem_filter.mp hS).1
  have fail := (mem_filter.mp hS).2
  have ne : S.Nonempty := by
    by_contra h
    apply fail
    exact ⟨fun _ ↦ false, fun _ _ hi ↦ (h ⟨_,hi⟩).elim⟩
  obtain ⟨i, hi⟩ := ne
  refine ⟨i, sub hi, fun x null ↦ ?_⟩
  let Z := S.filter fun j ↦ x j = 0
  have inside : Z ⊆ S := filter_subset _ _
  have hz : Z ∈ bad := mem_filter.mpr
    ⟨mem_powerset.mpr (inside.trans sub), mt (extend sub null) fail⟩
  have eq := eq_of_subset_of_card_le inside (small Z hz)
  exact (mem_filter.mp (show i ∈ Z from eq.symm ▸ hi)).2

end GroupOptimization.GeneralDeltaIP.Gain.Reading
