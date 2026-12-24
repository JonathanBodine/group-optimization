import TrimodularIP.Sites.Partners

/-! # Comparing integral physical slack sums at a common point (§5) -/

set_option autoImplicit false
noncomputable section

namespace GroupOptimization.TrimodularIP.Sites

open Circuits Representatives Matrix Finset Function
open scoped Classical

variable {ι : Type} [Fintype ι] {V : Submodule ℝ (ι → ℝ)}

namespace Projection

variable {κ : Type} {n : ℕ} {D : Matrix ι (Fin n) ℤ}
  {F : Matrix κ (Fin n) ℝ} {γ f H Y : Fin n → ℤ} {I J : Finset ι}
  {M η : ℝ}

variable {S U : Finset ι} {i j : ι} {r : Fin n → ℤ} {x y : Fin n → ℝ}

variable [Fintype κ] {q t : Index ι κ → ℤ} {P : Form n}

open GroupOptimization.TrimodularIP.Positive

variable {v d : Fin n → ℝ} {p l : ι} {a : ι ⊕ κ} {z : ι ⊕ κ → ℤ}

variable {h : LocalData D F γ I} {u w : ι → ℝ}

def slack (D : Matrix ι (Fin n) ℤ) (F : Matrix κ (Fin n) ℝ)
    (q : Index ι κ → ℤ) (x : Fin n → ℝ) :=
  beta q - reading D F q x

/-- The physical lattice in the current coordinates is the target coset.
At a slab vertex the sum vanishes precisely when all terms used are tight. -/
structure Candidate (D : Matrix ι (Fin n) ℤ) (F : Matrix κ (Fin n) ℝ) (γ : Fin n → ℤ)
    (v : Fin n → ℝ) (q : Index ι κ → ℤ) : Prop where
  vertex : Vertex D F v
  chart : Chart D F γ v 3
  nonneg : 0 ≤ q
  tight : slack D F q v = 0
  target : ∀ r, TargetResidue γ r → ∃ k : ℤ, slack D F q (realVec r) = 2 + 3 * (k:ℝ)

/-- Hypothesis H3, including the grid and interior estimates inherited
from the initial common point. -/
structure Global (h : LocalData D F γ I) (μ : Fin n → ℝ) : Prop where
  excludes : Excludes D F γ
  interior : ∀ a, 1/78 ≤ slack D F (atom a) μ
  grid : ∀ a, ∃ k : ℤ, 234 * slack D F (atom a) μ = (k:ℝ)
  minimum : ∀ v t, Candidate D F γ v t → wt D I μ ≤ slack D F t μ

theorem cover_slacks (h : LocalData D F γ I) (hq : Cancellation D F I q)
    (hb : beta q = 1) :
    ∃ t : Index ι κ → ℤ, 0 ≤ t ∧ ∀ x,
      slack D F t x = 1 + 2 * wt D I x - 3 * wt D (positiveSet h q) x := by
  let b : ι → ℤ := fun i ↦ if i ∈ I then
    (if normal h q i = 1 then 0 else if normal h q i = 0 then 2 else 1) else 0
  have hn : 0 ≤ b := by
    intro i
    change (0:ℤ) ≤ b i
    simp only [b]
    split_ifs <;> decide
  refine ⟨q + low κ b,add_nonneg hq.2 (low_nn κ hn),fun x ↦ ?_⟩
  rw [slack,beta_add,low_beta,hb,add_zero,read_add,low_read,← normal_read h hq,
    ← sub_eq_add_neg,← sub_dotProduct,wt_eval,wt_eval,positiveSet,sum_filter]
  have ht : (normal h q - realVec b) ⬝ᵥ (realMat D *ᵥ x) =
      3 * (∑ i ∈ I, if normal h q i = 1 then (realMat D *ᵥ x) i else 0)
      - 2 * ∑ i ∈ I, (realMat D *ᵥ x) i := by
    unfold dotProduct
    rw [← sum_subset (subset_univ I) (fun i _ hi ↦ by
      simp [normal,b,hi]),mul_sum,mul_sum,← sum_sub_distrib]
    refine sum_congr rfl (fun i hi ↦ ?_)
    rcases normal_cover h hq hb hi with he|he|he <;> norm_num [b,hi,he]
    ring
  rw [ht]
  ring

theorem cover_weight {μ : Fin n → ℝ} (G : Global h μ) (hq : Cancellation D F I q)
    (hb : beta q = 1) (hp : p ∈ positiveSet h q) (hl : l ∈ positiveSet h q)
    (hn : ¬ Hit h {p,l}) :
    wt D (positiveSet h q) μ ≤ (wt D I μ + 1)/3 := by
  obtain ⟨t,ht,he⟩ := cover_slacks h hq hb
  obtain ⟨a,ha,A⟩ : ∃ a ∈ positiveSet h q, Anchors h p a := by
    rcases anchor_choice h (mem_filter.mp hp).1 (mem_filter.mp hl).1 hn with H|H
    · exact ⟨p,hp,H⟩
    exact ⟨l,hl,H⟩
  obtain ⟨v,hv,ho,hw,hc⟩ := A.vertex G.excludes
  have h1 : wt D (positiveSet h q) v = 1 := by
    rw [wt_eval,← weight_point hp ha]
    exact sum_congr rfl fun i hi ↦ ho _ (mem_filter.mp hi).1
  have ht' : Candidate D F γ v t := by
    refine ⟨hv,hc,ht,by rw [he,hw,h1]; norm_num,fun r hr ↦ ?_⟩
    obtain ⟨k,hk⟩ := wt_target h hr
    refine ⟨1+2*k-∑ i ∈ positiveSet h q, (D *ᵥ r) i,?_⟩
    rw [he,hk,wt_int]
    push_cast
    ring
  linarith [G.minimum v t ht',he μ]


end Projection
end GroupOptimization.TrimodularIP.Sites
