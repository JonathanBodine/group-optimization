import TrimodularIP.Positive.Join

/-!
# Contradiction with the local finite obstruction
-/

noncomputable section

namespace GroupOptimization.TrimodularIP.Positive

open Circuits Matrix Sites Representatives Marked Negative Finset Function
open scoped Classical

variable {ι κ τ : Type} {n : ℕ} {D : Matrix ι (Fin n) ℤ} {F : Matrix κ (Fin n) ℝ}
  {γ : Fin n → ℤ} {v y z : Fin n → ℝ} {j : κ} {L : (Fin n → ℝ) →ₗ[ℝ] ℝ}

variable {S : Set ι} {J A : Finset ι}

variable [Fintype ι] [Fintype κ] {I : Finset ι} {q : Fin n → ℤ} {m : κ → ℤ}

variable {P : Set ι} {u : ι ⊕ κ → ℤ} {ℓ : ι → ℝ} {δ b : ℝ} {p k l : ι}

variable {U : Finset ι}

omit [Fintype ι] [Fintype κ] in
theorem Fiber.mid_height (h : Fiber D F P U (midpointAt p k l) y)
    (hp : p ∈ U) (hk : k ∈ U) (hl : l ∈ U) :
    sumAt D U y = 2 := by
  unfold sumAt
  rw [sum_congr rfl (fun i hi ↦ h.readings i hi)]
  change ∑ i ∈ U, (single p i + (1/2:ℝ) * single k i + (1/2:ℝ) * single l i) = 2
  rw [sum_add_distrib,sum_add_distrib,← mul_sum,← mul_sum]
  norm_num [single,hp,hk,hl]

omit [Fintype ι] [Fintype κ] in
theorem Fiber.no_joint {a c e : ι} (h : Fiber D F P U (midpointAt p k l) y)
    (hp : p ∈ U) (hk : k ∈ U) (hl : l ∈ U)
    (ha : a ≠ c) (hb : a ≠ e) (hc : c ≠ e)
    (he : ({p,k,l}:Finset ι) = {a,c,e}) : ¬Joint D F P U a c e := by
  intro hj
  have ht : sumAt D {p,k,l} y = sumAt D U y := by
    apply sum_subset
    · exact insert_subset hp (insert_subset hk (singleton_subset_iff.mpr hl))
    intro i hi hn
    simp only [mem_insert,mem_singleton,not_or] at hn
    rw [h.readings i hi]
    simp [midpointAt,single,hn.1,hn.2.1,hn.2.2]
  rw [he] at ht
  have hz : sumAt D {a,c,e} y =
      (realMat D *ᵥ y) a + ((realMat D *ᵥ y) c + (realMat D *ᵥ y) e) := by
    simp [sumAt,ha,hb,hc]
  linarith [h.mid_height hp hk hl,hj y h.onFace h.slab]

def FiniteAt (m : ℕ) : Prop :=
  ∀ {ι κ : Type} [Fintype ι] [Fintype κ] {n : ℕ} {D : Matrix ι (Fin n) ℤ}
    {F : Matrix κ (Fin n) ℝ} {γ : Fin n → ℤ} {j : κ} {P : Set ι} {I : Finset ι},
    Patch D F γ j P I → m < I.card →
      (∃ p ∈ I, ∃ k ∈ I, p ≠ k ∧ Link D F P I p k) ∨
      (∃ p ∈ I, ∃ k ∈ I, ∃ l ∈ I, p ≠ k ∧ p ≠ l ∧ k ≠ l ∧ Joint D F P I p k l)


theorem Context.conflict (h : Context D F γ j S I L ℓ δ)
    {m : ℕ} (hf : FiniteAt m) (hu : U ⊆ I) (hsize : m < U.card)
    (hb : 0 < b) (hc : (U.card:ℝ)^2 * b + (U.card:ℝ)^3 * b + U.card * δ < 1/12)
    (ho : Orient (PairPoint D F S I ℓ (b/4)) (TriplePoint D F S I ℓ b) U) :
    False := by
  obtain ⟨P₂,hw₂,hf₂,h₂⟩ := pair_supports (D := D) (F := F) (S := S) (I := I)
    h.loss.nonneg hb.le U
  obtain ⟨P₃,hw₃,hf₃,h₃⟩ := triple_supports (D := D) (F := F) (S := S) (I := I)
    h.loss.nonneg hb.le U
  obtain ⟨P,hp,_,_,hpatch⟩ := h.patch hu (hw₂.union hw₃)
    (by linarith [fee_union h.loss.nonneg P₂ P₃])
  have hp₂ : P₂ ⊆ P := Set.Subset.trans Set.subset_union_left hp
  have hp₃ : P₃ ⊆ P := Set.Subset.trans Set.subset_union_right hp
  rcases hf hpatch hsize with ⟨p,hp,k,hk,hne,hl⟩|⟨p,hp,k,hk,l,hl,h₁,h₂',h₃',hj⟩
  · rcases ho.1 p hp k hk hne with hpk|hkp
    · obtain ⟨x,hx,hx'⟩ := h₂ _ hp _ hk hpk
      exact (hx.down hu (hx'.mono hp₂)).no_link hp hk hne hl
    obtain ⟨x,hx,hx'⟩ := h₂ _ hk _ hp hkp
    apply (hx.down hu (hx'.mono hp₂)).no_link hk hp (Ne.symm hne)
    intro y hy hy'
    rw [add_comm]
    exact hl y hy hy'
  obtain ⟨a,ha,c,hc,e,he,_,_,_,ht,he'⟩ := ho.2 p hp k hk l hl h₁ h₂' h₃'
  obtain ⟨x,hx,hx'⟩ := h₃ _ ha _ hc _ he ht
  exact (hx.down hu (hx'.mono hp₃)).no_joint ha hc he h₁ h₂' h₃' he' hj

end GroupOptimization.TrimodularIP.Positive
