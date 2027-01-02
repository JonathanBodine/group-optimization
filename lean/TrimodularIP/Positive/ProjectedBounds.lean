import TrimodularIP.Positive.Correspondence

/-!
# Scalar consequences of minimal projected inequalities
-/

noncomputable section

namespace GroupOptimization.TrimodularIP.Positive

open Circuits Matrix Sites Representatives Marked Negative Finset Function
open scoped Classical

variable {ι κ τ : Type} {n : ℕ} {D : Matrix ι (Fin n) ℤ} {F : Matrix κ (Fin n) ℝ}
  {γ : Fin n → ℤ} {v y z : Fin n → ℝ} {j : κ} {L : (Fin n → ℝ) →ₗ[ℝ] ℝ}

variable {S : Set ι} {J A : Finset ι}

variable [Fintype ι] [Fintype κ] {I : Finset ι} {q : Fin n → ℤ} {m : κ → ℤ}

variable {s : ℕ} {P : Matrix (Fin n) (Fin s) ℤ} {u : Fin s → S}

variable {D' : Matrix ι (Fin s) ℤ} {F' : Matrix κ (Fin s) ℝ} {γ' : Fin s → ℤ}
  {p k l : ι} {U : Finset ι} {hc : Projection.LocalData D' F' γ' I}


theorem Corresponds.hit_le (c : Corresponds D F S I D' F') (h : Projection.Hit hc U)
    (ho : On D S y) (hy : InQ3 D F y) : 3 * sumAt D U y - sumAt D I y ≤ 1 := by
  obtain ⟨hs,q,hq,hb,he⟩ := h
  have hf := (Projection.projection hc _).mp (c.lift ho hy) q hq
  have hl : sumAt D U y - sumAt D I y / 3 ≤
      Projection.coeff hc q ⬝ᵥ (fun i : I ↦ (realMat D *ᵥ y) i.val) := by
    have he' : sumAt D U y = ∑ i ∈ I, if i ∈ U then (realMat D *ᵥ y) i else 0 := by
      rw [← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr hs];rfl
    rw [he',sumAt,sum_div,← sum_sub_distrib,
      Finset.sum_subtype I (p := fun i ↦ i ∈ I) (fun _ ↦ Iff.rfl)]
    apply sum_le_sum
    intro i _
    have hp := (hy.1 i.val).1
    dsimp only
    split
    · next hi => rw [he i hi]; linarith
    rcases Projection.hit_values hc hq hb i with e|e <;> rw [e] <;> linarith
  linarith

theorem Corresponds.cover_le (c : Corresponds D F S I D' F') (h : Projection.Covered hc U)
    (ho : On D S y) (hy : InQ3 D F y) : 2 * sumAt D U y - sumAt D I y ≤ 1 := by
  obtain ⟨hs,q,hq,hb,he⟩ := h
  have hf := (Projection.projection hc _).mp (c.lift ho hy) q hq
  have hl : 2 * sumAt D U y - sumAt D I y ≤
      Projection.coeff hc q ⬝ᵥ (fun i : I ↦ (realMat D *ᵥ y) i.val) := by
    have he' : sumAt D U y = ∑ i ∈ I, if i ∈ U then (realMat D *ᵥ y) i else 0 := by
      rw [← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr hs];rfl
    rw [he',sumAt,Finset.mul_sum,← sum_sub_distrib,
      Finset.sum_subtype I (p := fun i ↦ i ∈ I) (fun _ ↦ Iff.rfl)]
    apply sum_le_sum
    intro i _
    have hp := (hy.1 i.val).1
    dsimp only
    split
    · next hi => rw [he i hi]; linarith
    rcases Projection.cover_values hc hq hb i with e|e|e <;> rw [e] <;> linarith
  linarith

theorem Corresponds.link (c : Corresponds D F S I D' F') (h : Projection.Hit hc {p,k})
    (hne : p ≠ k) : Link D F S I p k := by
  intro x ho hx
  simpa [sumAt,hne] using c.hit_le h ho hx

theorem Corresponds.joint (c : Corresponds D F S I D' F') (h : Projection.Covered hc {p,k,l})
    (h₁ : p ≠ k) (h₂ : p ≠ l) (h₃ : k ≠ l) : Joint D F S I p k l := by
  intro x ho hx
  simpa [sumAt,h₁,h₂,h₃,add_assoc] using c.cover_le h ho hx

end GroupOptimization.TrimodularIP.Positive
