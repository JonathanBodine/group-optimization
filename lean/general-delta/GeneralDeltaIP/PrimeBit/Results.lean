import GeneralDeltaChallenges.PrimeBit
import GeneralDeltaIP.CubeDegree.Results
import GroupOptimization.Local.LabelTest

/-! # A bounded-degree test over the prime field

Each squarefree term reads at most one membership bit per variable in
its support. The augmentation filtration bounds the degree of the test
for the sum of the terms, independently of the number of terms.
-/

namespace GroupOptimization.GeneralDeltaIP.PolyHit

open Finset GroupOptimization.Positive.Local GroupOptimization.Positive.Local.Prime
open scoped Classical

variable {V : Type} [DecidableEq V] [Fintype V] {d : ℕ}

/-- Each monomial of an absence polynomial depends only on the variables
in its support, including when some exponents exceed one. -/
theorem degree_of_low {K : Type} [CommRing K] {f : Finset V → K}
    (hf : Low univ d f) : Degree d f := by
  obtain ⟨P, hp, he⟩ := hf
  let term (a : V →₀ ℕ) (X : Finset V) :=
    P.coeff a * ∏ i ∈ a.support, absent X i ^ a i
  refine (Degree.sum (f := term) (s := P.support) ?_).congr ?_
  · intro a ha
    apply localDegree a.support
    · refine le_trans ?_ ((MvPolynomial.le_totalDegree ha).trans hp)
      calc
        _ = ∑ _i ∈ a.support, 1 := by simp
        _ ≤ _ := sum_le_sum fun _ hi ↦ Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hi)
    intro X Y h
    apply congrArg (P.coeff a * ·)
    exact prod_congr rfl fun i hi ↦ by simp only [absent, h i hi]
  intro X
  rw [← he X (mem_univ _), MvPolynomial.eval_eq]

/-- Use one singleton support per relevant variable, with empty padding. -/
theorem Uses.reads {K : Type} {f : Finset V → K} {T : Finset V} (hf : Uses T f)
    (ht : T.card ≤ d) : Reads univ d f := by
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card ↥T ≤ Fintype.card (Fin d) by simpa using ht)
  let C := fun i ↦ T.filter fun v ↦ ∃ h : v ∈ T, e ⟨v,h⟩ = i
  have unique (i) {x y} (hx : x ∈ C i) (hy : y ∈ C i) : x = y := by
    obtain ⟨hx', ex⟩ := (mem_filter.mp hx).2
    obtain ⟨hy', ey⟩ := (mem_filter.mp hy).2
    exact congrArg Subtype.val (e.injective (ex.trans ey.symm))
  refine ⟨C, ?_, ?_⟩
  · intro i X Y _ _
    rcases (X ∩ C i).eq_empty_or_nonempty with h | ⟨x, hx⟩
    · exact Or.inl (h.symm ▸ empty_subset _)
    refine Or.inr fun y hy ↦ ?_
    rwa [unique i (mem_inter.mp hy).2 (mem_inter.mp hx).2]
  intro X _ Y _ h
  apply hf X Y
  intro v hv
  have hv' : v ∈ C (e ⟨v,hv⟩) := mem_filter.mpr ⟨hv, hv, rfl⟩
  simpa [hv'] using congrArg (fun Z ↦ v ∈ Z) (h (e ⟨v,hv⟩))

private theorem centered_budget {K : Type} [AddCommGroup K] {p N : ℕ} [Fact p.Prime]
    (H : Filtration p K N) {f : Finset V → K} (hf : Degree d f) :
    Budget H univ d (fun X ↦ f X - f ∅) := by
  obtain ⟨w, hw, he⟩ := hf
  let s := univ.filter fun T : Finset V ↦ T.card ≤ d
  let term := fun T X : Finset V ↦ if T ⊆ X then w T else 0
  have local_read : ∀ T ∈ s, Reads univ d (term T) := by
    intro T ht
    apply Uses.reads (T := T) _ (mem_filter.mp ht).2
    intro X Y h
    have eq : T ⊆ X ↔ T ⊆ Y :=
      ⟨fun hx i hi ↦ (h i hi).mp (hx hi), fun hy i hi ↦ (h i hi).mpr (hy hi)⟩
    simp only [term, eq]
  refine ((Budget.const (H := H) (-f ∅)).add_sum local_read).congr ?_
  intro X _
  rw [sub_eq_add_neg, add_comm, he X, evaluate_short hw]

theorem primeBit : PrimeBit := by
  intro K _ _ p n _ kill d
  have spans : ∀ g : K, ∃ x : K → ℕ, (∑ i, x i • i) = g := by
    intro g
    refine ⟨fun i ↦ if i = g then 1 else 0, ?_⟩
    simp [ite_smul]
  let H := generated (p := p) (fun _ : K ↦ n) id kill spans
  refine ⟨d * weight p (fun _ : K ↦ n), ?_⟩
  intro V _ _ f hf
  have low := centered_budget H hf (k := 0) (Q := 1) (by simp)
  rw [Nat.sub_zero] at low
  let h := fun X ↦ 1 - atZero (basis p (f X - f ∅))
  refine ⟨h, degree_of_low ?_, ?_, ?_⟩
  · exact ((Low.const 1).sub low).congr fun X _ ↦ by simp [h]
  · simp [h, atZero_basis]
  intro X hx
  simp [h, atZero_basis, sub_eq_zero, hx]

end GroupOptimization.GeneralDeltaIP.PolyHit
