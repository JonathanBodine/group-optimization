import TrimodularIP.Caps.Labels

/-! # Averaging the triple estimates in Theorem 7.1 -/

set_option autoImplicit false
noncomputable section

namespace GroupOptimization.TrimodularIP.Caps

open Circuits Representatives Sites Sites.Projection Matrix Finset Function
open scoped Classical

variable {ι κ τ : Type} [Fintype ι] {n : ℕ} {D : Matrix ι (Fin n) ℤ}
  {F : Matrix κ (Fin n) ℝ} {γ : Fin n → ℤ} {I J S T : Finset ι}
  {u : τ → Fin n → ℝ} {x y z d : Fin n → ℝ}

open GroupOptimization.TrimodularIP.Positive

variable [Fintype κ] {h : LocalData D F γ I} {p i j k : ι} {q : Index ι κ → ℤ}
  {μ v : Fin n → ℝ}

variable {L : ι → Finset ι} {C : Finset ι}

omit [Fintype ι] in
theorem tripleCount {l : ι} (hi : i ∈ C) (hm : i ∈ L l) :
    (C.card-1).choose 2 ≤ ((C.powersetCard 3).filter fun T ↦ ∃ a ∈ T, a ∈ L l).card := by
  have aux : ((C.erase i).powersetCard 2).card = (C.card-1).choose 2 := by
    rw [card_powersetCard,card_erase_of_mem hi]
  rw [← aux]
  have hn {T : Finset ι} (ht : T ∈ (C.erase i).powersetCard 2) : i ∉ T :=
    fun hm ↦ notMem_erase _ _ ((mem_powersetCard.mp ht).1 hm)
  refine card_le_card_of_injOn (fun T ↦ insert i T) ?_ ?_
  · intro T hT
    obtain ⟨ht,hc⟩ := mem_powersetCard.mp hT
    exact mem_filter.mpr ⟨mem_powersetCard.mpr ⟨insert_subset hi (ht.trans (erase_subset _ _)),
      by rw [card_insert_of_notMem (hn hT),hc]⟩,i,mem_insert_self _ _,hm⟩
  intro T hT U hU h
  simpa [hn hT,hn hU] using congrArg (fun S : Finset ι ↦ S.erase i) h

theorem Labels.lower (A : Labels h C L) (G : Global h μ) :
    (((C.card-1).choose 2 : ℕ) : ℝ) * wt D I μ ≤
      ∑ T ∈ C.powersetCard 3, wt D (bucket I L T) μ := by
  simp only [wt_eval,bucket,sum_filter]
  rw [sum_comm,mul_sum]
  refine sum_le_sum fun l hl ↦ ?_
  obtain ⟨i,hi,hm⟩ := A.existsLabel _ hl
  have hp : 0 ≤ (realMat D *ᵥ μ) l := by
    have he := G.interior (.inl l,false)
    simp only [slack_atom,Bool.false_eq_true,ite_false,read_old] at he
    linarith
  rw [← sum_filter,sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast tripleCount hi hm) hp

theorem Labels.upper (A : Labels h C L) (G : Global h μ) :
    (∑ T ∈ C.powersetCard 3, wt D (bucket I L T) μ) ≤
      (C.card.choose 3 : ℝ) * ((wt D I μ + 1)/3) := by
  rw [← card_powersetCard,← nsmul_eq_mul,← sum_const]
  refine sum_le_sum fun T hT ↦ ?_
  obtain ⟨ht,hc⟩ := mem_powersetCard.mp hT
  obtain ⟨i,j,k,hij,hik,hjk,rfl⟩ := card_eq_three.mp hc
  exact A.weight G (ht (by simp)) (ht (by simp)) (ht (by simp)) hij hik hjk

theorem Labels.bound (A : Labels h C L) (G : Global h μ) : wt D I μ ≤ 7/2 := by
  have he := (A.lower G).trans (A.upper G)
  have hl := A.size
  have hu := capBound A.core
  interval_cases C.card <;> norm_num [Nat.choose] at he <;> linarith

end GroupOptimization.TrimodularIP.Caps
