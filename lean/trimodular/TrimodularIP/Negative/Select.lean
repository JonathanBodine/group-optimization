import TrimodularIP.Negative.Prune

/-!
# Selecting a batch for height two

The auxiliary mark count u is one on every retained entry. Its support
can meet all the marks of a positive circuit only at price at least η.
-/

noncomputable section

namespace GroupOptimization.TrimodularIP.Negative

open Circuits Matrix Sites Representatives Marked Finset Function
open scoped Classical

variable {ι κ τ : Type} [Fintype ι] {V : Submodule ℝ (ι → ℝ)}
  {a b q : ι → ℤ} {x : ι → ℝ} {c : (ι → ℝ) →ₗ[ℝ] ℝ}

def epsilon : ℝ := 1 / 10^24

/-- The two conclusions of color selection in terms of the original
multiplicity row and the newly selected multiplicity row. -/
theorem select [Fintype τ] [Nonempty τ]
    (hcl : NoFourMarkClique) (hsw : ColoringSwitchMarks)
    (hv : UnitSpace V) (hc : Price V c) (ha : 0 ≤ a)
    (hb : ∀ q, Circuit V q → |a ⬝ᵥ q| ≤ 3)
    (h1 : ∀ q, Circuit V q → 0 ≤ q → a ⬝ᵥ q = 1 → 1 < c (realVec q))
    (r : τ → ι → ℤ) (hr : ∀ i, Circuit V (r i)) (hp : ∀ i, 0 ≤ r i)
    (h2 : ∀ i, a ⬝ᵥ r i = 2) (hcheap : ∀ i, c (realVec (r i)) ≤ epsilon) :
    ∃ (A : Finset τ) (u : ι → ℤ), A.Nonempty ∧ 0 ≤ u ∧
      Real.sqrt ((Fintype.card τ : ℝ) * Real.log (2 * Fintype.card τ)) ≤ 48 * A.card ∧
      (∀ i ∈ A, u ⬝ᵥ r i = 1) ∧
      ∀ q, Circuit V q → 0 ≤ q → u ⬝ᵥ q < a ⬝ᵥ q ∨
        (u ⬝ᵥ q = a ⬝ᵥ q ∧ (u ⬝ᵥ q = 0 ∨ eta ≤ c (realVec q))) := by
  obtain ⟨κ, inst, X, he⟩ := copies ha
  have hX : Marked.Bounded V X := fun q hq ↦ by rw [he]; exact hb _ hq
  have hcard (q) (hq : Circuit V q) (hn : 0 ≤ q) :
      a ⬝ᵥ q = ((indices X q).card : ℤ) := (he q).symm.trans (sum_eq_card hv hq hn X)
  have htwo (i) : (indices X (r i)).card = 2 := by
    exact_mod_cast (hcard _ (hr i) (hp i)).symm.trans (h2 i)
  choose f hf using fun i ↦ card_pos.mp (show 0 < (indices X (r i)).card by rw [htwo]; decide)
  obtain ⟨A,J,hA,hJ,hsize,hpair,hexp⟩ := colorClassSelection hcl hsw hv hX hc
    (fun q hq hn h ↦ h1 q hq hn (by rw [hcard _ hq hn,h]; norm_num)) f
  refine ⟨A,markRow X J,hA,markRow_nn _ _,hsize,?_,?_⟩
  · intro i hi
    have hmem : f i ∈ indices X (r i) ∩ J :=
      mem_inter.mpr ⟨hf i, hJ ▸ mem_image_of_mem _ hi⟩
    have hns : ¬ indices X (r i) ⊆ J := by
      intro hsub
      have h := hpair _ (hr i) (hp i) hsub (htwo i)
      have h' := hcheap i
      unfold epsilon at h'
      linarith
    have hs : indices X (r i) ∩ J ⊂ indices X (r i) :=
      ⟨inter_subset_left, fun hh ↦ hns (hh.trans inter_subset_right)⟩
    rw [markRow_card hv (hr i) (hp i)]
    have := card_lt_card hs
    have := card_pos.mpr (show (indices X (r i) ∩ J).Nonempty from ⟨_,hmem⟩)
    have := htwo i
    omega
  intro q hq hn
  rw [markRow_card hv hq hn, hcard q hq hn]
  by_cases hsub : indices X q ⊆ J
  · rw [inter_eq_left.mpr hsub]
    refine Or.inr ⟨rfl, ?_⟩
    rcases (indices X q).eq_empty_or_nonempty with he'|hne
    · simp [he']
    exact Or.inr (hexp _ hq hn hsub hne)
  have hs : indices X q ∩ J ⊂ indices X q :=
    ⟨inter_subset_left, fun hh ↦ hsub (hh.trans inter_subset_right)⟩
  exact Or.inl (by exact_mod_cast card_lt_card hs)

/-- The extracted batch excludes all odd heights on its support.
The constant is (2/5)/48. -/
theorem batch [Fintype τ] [Nonempty τ]
    (hcl : NoFourMarkClique) (hsw : ColoringSwitchMarks)
    (hv : UnitSpace V) (hc : Price V c) (ha : 0 ≤ a)
    (hb : ∀ q, Circuit V q → |a ⬝ᵥ q| ≤ 3)
    (h1 : ∀ q, Circuit V q → 0 ≤ q → a ⬝ᵥ q = 1 → 1 < c (realVec q))
    (r : τ → ι → ℤ) (hr : ∀ i, Circuit V (r i)) (hp : ∀ i, 0 ≤ r i)
    (h2 : ∀ i, a ⬝ᵥ r i = 2) (hcheap : ∀ i, c (realVec (r i)) ≤ epsilon) :
    ∃ B : Finset τ, 0 < B.card ∧
      Batching.batchSize (1 / 120) (Fintype.card τ) ≤ B.card ∧
      ∀ q, Circuit V q → 0 ≤ q → support (realVec q) ⊆ support (∑ i ∈ B, realVec (r i)) →
        a ⬝ᵥ q = 0 ∨ a ⬝ᵥ q = 2 := by
  obtain ⟨A,u,hA,hu,hsize,hsel,hq⟩ := select hcl hsw hv hc ha hb h1 r hr hp h2 hcheap
  let φ := a - (2 : ℤ) • u
  let ψ := (1 / 2 : ℝ) • pay u + (3 / (2 * eta)) • c
  have ef (q : ι → ℤ) :
      pay φ (realVec q) = (↑(a ⬝ᵥ q) : ℝ) - 2 * (↑(u ⬝ᵥ q) : ℝ) := by
    unfold φ
    rw [pay_cast, sub_dotProduct, smul_dotProduct, smul_eq_mul]
    push_cast
    rfl
  have ep (y) : ψ y = 1/2 * pay u y + 3/(2*eta) * c y := rfl
  have hψ : Price V ψ := by
    intro y hy hn
    rw [ep]
    exact add_nonneg (mul_nonneg (by norm_num) (pay_nn hu hn))
      (mul_nonneg (by unfold eta; positivity) (hc y hy hn))
  have hs : Price V (pay φ + ψ) := by
    apply price_of_circuits hv
    intro q hq' hn
    rw [LinearMap.add_apply, ef, ep, pay_cast]
    have hpos := hc _ hq'.elementary.mem (cast_nn hn)
    have h3 := (abs_le.mp (hb _ hq')).2
    have h0 : 0 ≤ a ⬝ᵥ q := dotProduct_nonneg_of_nonneg ha hn
    unfold eta
    rcases hq q hq' hn with lt|⟨he,hz|hexp⟩
    · have hle : (3 : ℝ) * ↑(u ⬝ᵥ q) ≤ 2 * ↑(a ⬝ᵥ q) := by
        exact_mod_cast (show 3 * (u ⬝ᵥ q) ≤ 2 * (a ⬝ᵥ q) by omega)
      linarith
    · rw [← he, hz]; push_cast; linarith
    · have hle : (↑(a ⬝ᵥ q) : ℝ) ≤ 3 := by exact_mod_cast h3
      unfold eta at hexp
      rw [he]; linarith
  have hzero (i) (hi : i ∈ A) : pay φ (realVec (r i)) = 0 := by
    rw [ef,h2,hsel i hi]; norm_num
  have hbudget (i) (hi : i ∈ A) : ψ (realVec (r i)) ≤ 3/5 := by
    rw [ep,pay_cast,hsel i hi]
    have h := hcheap i
    unfold epsilon at h
    unfold eta
    push_cast
    linarith
  obtain ⟨B,_,hcard,hvanish⟩ := prune hv hψ hs A r
    (fun i _ ↦ (hr i).elementary.mem) (fun i _ ↦ hp i) hzero hbudget
  refine ⟨B,?_,?_,?_⟩
  · have h0 : (0 : ℝ) < A.card := by exact_mod_cast card_pos.mpr hA
    exact_mod_cast (show (0 : ℝ) < B.card by linarith)
  · unfold Batching.batchSize
    linarith
  intro q hq' hn hsub
  have e := hvanish _ hq'.elementary.mem hsub
  rw [ef, sub_eq_zero] at e
  have e' : a ⬝ᵥ q = 2 * (u ⬝ᵥ q) := by exact_mod_cast e
  have h3 := (abs_le.mp (hb _ hq')).2
  have h0 : 0 ≤ a ⬝ᵥ q := dotProduct_nonneg_of_nonneg ha hn
  omega

end GroupOptimization.TrimodularIP.Negative
