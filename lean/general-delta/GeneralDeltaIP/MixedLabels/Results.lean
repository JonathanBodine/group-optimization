import GeneralDeltaIP.MixedLabels.Selection
import GeneralDeltaIP.ArmComposition.Results

/-! # Mixed labels on a quiet arm

Select a displacement from a tiny lift towards the high endpoint.
Replacing that displacement at the endpoint by the prescribed lift of
the same trace gives a positive vector. Add the same opposite lift to
both endpoint vectors to compare their values and private label classes.
-/

namespace GroupOptimization.GeneralDeltaIP.Packing

open Gain

namespace MixedLabels

variable {G : Type} [AddCommGroup G] {A : Arm G} {m : ℕ}
  {t s : Transfer} {a b : G} {v w : ℤ}

/-- Replacing a displacement by a positive lift with the same trace
does not change its value or its label modulo the private subgroup. -/
private theorem compare (quiet : A.Quiet) {u z y r : Fin A.n → ℤ}
    (hu : A.Lift u) (rest : A.Lift (u - z)) (hy : A.Lift y) (hr : A.Lift r)
    (cancel : u ∘ A.σ + r ∘ A.σ = 0) (eq : z ∘ A.σ = y ∘ A.σ) :
    A.value z = A.value y ∧ A.label z - A.label y ∈ A.privateGroup := by
  have pos := hu.positive.add hr.positive
  have alt := (rest.positive.add hy.positive).add hr.positive
  have zero : (u + r) ∘ A.σ = 0 := cancel
  have other : (u - z + y + r) ∘ A.σ = 0 := by
    change u ∘ A.σ - z ∘ A.σ + y ∘ A.σ + r ∘ A.σ = 0
    rw [eq, sub_add_cancel, cancel]
  constructor
  · have first := quiet _ pos zero
    have second := quiet _ alt other
    simp only [map_add, map_sub] at first second
    omega
  · have diff := A.privateGroup.sub_mem (pos.private_label zero) (alt.private_label other)
    rw [← map_sub, show u + r - (u - z + y + r) = z - y by abel, map_sub] at diff
    exact diff

theorem natural (quiet : A.Quiet) (ht : Root t) (high : A.High m t) (hs : Tiny s)
    {i : ℕ} (hi : i + 2 ≤ m) (left : A.Attains s a v) (right : A.Attains ((i : ℤ) • t) b w) :
    ∃ c, A.Attains (s + (i : ℤ) • t) c (v + w) ∧ c - (a + b) ∈ A.privateGroup := by
  obtain ⟨x, hx, tx, rfl, rfl⟩ := left
  obtain ⟨y, hy, ty, rfl, rfl⟩ := right
  obtain ⟨⟨u, hu, tu⟩, ⟨r, hr, tr⟩⟩ := high
  obtain ⟨z, lift, rest, tz⟩ := select_moves ht hs hi hx tx hu tu
  have cancel : u ∘ A.σ + r ∘ A.σ = 0 := by rw [tu, tr, neg_smul, add_neg_cancel]
  obtain ⟨value, label⟩ := compare quiet hu rest hy hr cancel (tz.trans ty.symm)
  refine ⟨A.label (x + z), ⟨x + z, lift, ?_, rfl, by rw [map_add, value]⟩, ?_⟩
  · change x ∘ A.σ + z ∘ A.σ = _
    rw [tx, tz]
  rw [map_add, add_sub_add_left_eq_sub]
  exact label

end MixedLabels

theorem mixedLabels : MixedLabels := by
  intro G _ A quiet m t s ht high hs i hi a b v w left right
  by_cases pos : 0 ≤ i
  · rw [abs_of_nonneg pos] at hi
    lift i to ℕ using pos
    exact MixedLabels.natural quiet ht high hs (by omega) left right
  rw [abs_of_neg (lt_of_not_ge pos)] at hi
  have rev : A.High m (-t) := by
    constructor
    · rw [smul_neg, ← neg_smul]
      exact high.2
    rw [neg_smul, smul_neg, neg_neg]
    exact high.1
  have eq : i • t = ((-i).toNat : ℤ) • (-t) := by
    rw [Int.toNat_of_nonneg (by omega : 0 ≤ -i), neg_smul, smul_neg, neg_neg]
  rw [eq] at right ⊢
  exact MixedLabels.natural quiet ht.neg rev hs (by omega) left right

end GroupOptimization.GeneralDeltaIP.Packing
