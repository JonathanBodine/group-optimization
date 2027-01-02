import TrimodularIP.Caps.TripleVertex

/-! # Combining the three pair slacks in Theorem 7.1 -/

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

def bucket (I : Finset ι) (L : ι → Finset ι) (S : Finset ι) :=
  I.filter fun x ↦ ∃ a ∈ S, a ∈ L x

/-- The properties used in the final averaging argument. -/
structure Labels (h : LocalData D F γ I) (C : Finset ι) (L : ι → Finset ι) : Prop where
  core : Cap h C
  size : 5 ≤ C.card
  existsLabel : ∀ x ∈ I, ∃ i ∈ C, i ∈ L x
  self : ∀ i ∈ C, i ∈ L i
  hits : ∀ i ∈ C, ∀ j ∈ C, i ≠ j → Hit h (bucket I L {i,j})

theorem slackAdd (q t : Index ι κ → ℤ) (D : Matrix ι (Fin n) ℤ)
    (F : Matrix κ (Fin n) ℝ) (x : Fin n → ℝ) :
    slack D F (q+t) x = slack D F q x + slack D F t x := by
  rw [slack,slack,slack,beta_add,Sites.Projection.read_add]
  ring

/-- For multiplicities zero and three we add one lower slack, for
multiplicity two we add none. -/
theorem tripleSlack (a : Hit h (bucket I L {i,j})) (b : Hit h (bucket I L {i,k}))
    (c : Hit h (bucket I L {j,k})) :
    ∃ t : Index ι κ → ℤ, 0 ≤ t ∧ ∀ x,
      slack D F t x = 1 + 2 * wt D I x - 3 * wt D (bucket I L {i,j,k}) x := by
  obtain ⟨q,hq,eq⟩ := hitSlack a
  obtain ⟨r,hr,er⟩ := hitSlack b
  obtain ⟨s,hs,es⟩ := hitSlack c
  let z : ι → ℤ := fun l ↦ if l ∈ I ∧
    ((i ∉ L l ∧ j ∉ L l ∧ k ∉ L l) ∨
      ((i ∈ L l ∨ j ∈ L l) ∧ (i ∈ L l ∨ k ∈ L l) ∧ (j ∈ L l ∨ k ∈ L l))) then 1 else 0
  have hn : 0 ≤ z := fun l ↦ by change (0:ℤ) ≤ z l; unfold z; split <;> omega
  refine ⟨q+r+s+low κ z, add_nonneg (add_nonneg (add_nonneg hq hr) hs) (low_nn κ hn),fun x ↦ ?_⟩
  have he : slack D F (low κ z) x =
      wt D I x + wt D (bucket I L {i,j}) x + wt D (bucket I L {i,k}) x +
        wt D (bucket I L {j,k}) x - 3 * wt D (bucket I L {i,j,k}) x := by
    rw [slack,low_beta,low_read,zero_sub,neg_neg,dotProduct,
      ← sum_subset (subset_univ I) (fun l _ hl ↦ by simp [z,hl])]
    simp only [wt_eval,bucket,sum_filter,mul_sum,← sum_add_distrib,← sum_sub_distrib]
    refine sum_congr rfl (fun l hl ↦ ?_)
    by_cases hi : i ∈ L l <;> by_cases hj : j ∈ L l <;> by_cases hk : k ∈ L l <;>
      simp [z,hi,hj,hk,hl] <;> ring
  rw [slackAdd,slackAdd,slackAdd,eq,er,es,he]
  ring

theorem Labels.weight (A : Labels h C L) (G : Global h μ)
    (hi : i ∈ C) (hj : j ∈ C) (hk : k ∈ C) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    wt D (bucket I L {i,j,k}) μ ≤ (wt D I μ + 1)/3 := by
  have B := A.core
  obtain ⟨v,hv,ho,hw,hc⟩ := tripleVertex (B.inside hi) (B.inside hj) (B.inside hk)
    hij hik hjk (B.pair _ hi _ hj hij) (B.pair _ hi _ hk hik) (B.pair _ hj _ hk hjk)
    (B.triple _ hi _ hj _ hk hij hik hjk)
  obtain ⟨t,ht,he⟩ := tripleSlack (A.hits _ hi _ hj hij) (A.hits _ hi _ hk hik)
    (A.hits _ hj _ hk hjk)
  have mem (l) (hl : l ∈ C) (hm : l ∈ ({i,j,k} : Finset ι)) : l ∈ bucket I L {i,j,k} :=
    mem_filter.mpr ⟨B.inside hl,l,hm,A.self _ hl⟩
  have hx := wtOverTriple (mem _ hi (by simp)) (mem _ hj (by simp)) (mem _ hk (by simp))
    hij hik hjk (filter_subset _ _) ho
  have ht' : Candidate D F γ v t := by
    refine ⟨hv,hc,ht,by rw [he,hw,hx]; norm_num,fun r hr ↦ ?_⟩
    obtain ⟨l,hl⟩ := wt_target h hr
    refine ⟨1+2*l-∑ a ∈ bucket I L {i,j,k}, (D *ᵥ r) a,?_⟩
    rw [he,hl,wt_int]
    push_cast
    ring
  linarith [G.minimum v t ht',he μ]

end GroupOptimization.TrimodularIP.Caps
