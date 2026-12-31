import GeneralDeltaChallenges.GridCode
import GeneralDeltaIP.GridTableDensity.Results

/-! # The row and column stars of a complete bipartite graph -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Grid.Code

open Binary Relations Mark Module Finset
open scoped Classical

variable {k : ℕ}

def sums (k : ℕ) : (Bits (Fin k) × Bits (Fin k)) →ₗ[ZMod 2] Bits (Board k) where
  toFun p z := p.1 z.1 + p.2 z.2
  map_add' _ _ := by ext; simp [add_add_add_comm]
  map_smul' _ _ := by ext; simp [mul_add]

def stars (k : ℕ) : Space (Board k) := LinearMap.range (sums k)

theorem eval (x y : Bits (Fin k)) (z : Board k) :
    sums k (x,y) z = x z.1 + y z.2 := rfl

theorem dot (x y : Bits (Fin k)) (u : Bits (Board k)) :
    sums k (x,y) ⬝ᵥ u = x ⬝ᵥ (fun i ↦ ∑ j, u (i,j)) + y ⬝ᵥ (fun j ↦ ∑ i, u (i,j)) := by
  unfold dotProduct
  rw [Fintype.sum_prod_type]
  simp only [eval,add_mul,sum_add_distrib,Finset.mul_sum]
  exact congrArg (_ + ·) (Finset.sum_comm)

theorem mem_dual_stars (u : Bits (Board k)) : u ∈ dual (stars k) ↔ Fits false u u := by
  rw [mem_dual]
  simp only [Fits,Mode,Bool.false_eq_true,↓reduceIte]
  constructor
  · intro orth
    constructor
    · intro i
      have h := orth _ (show sums k (Pi.single i 1,0) ∈ stars k from ⟨_,rfl⟩)
      simpa only [dot,single_dotProduct,one_mul,zero_dotProduct,add_zero] using h
    intro j
    have h := orth _ (show sums k (0,Pi.single j 1) ∈ stars k from ⟨_,rfl⟩)
    simpa only [dot,single_dotProduct,one_mul,zero_dotProduct,zero_add] using h
  rintro ⟨rows,cols⟩ _ ⟨⟨x,y⟩,rfl⟩
  rw [dot]
  simp [rows,cols,dotProduct]

theorem bound {n a : ℕ} (sparse : Sparse n a) (exc : OmitBoth n (stars k)) :
    k * k ≤ a * (2*k) := by
  have rank : rk (stars k) Set.univ ≤ 2*k := by
    rw [rank_univ,stars,two_mul]
    have h := LinearMap.finrank_range_le (sums k)
    rw [finrank_prod,finrank_pi,Fintype.card_fin] at h
    exact h
  have live (z : Board k) (_ : z ∈ Set.univ) : ∃ u ∈ stars k, u z ≠ 0 :=
    ⟨sums k (Pi.single z.1 1,0),⟨_,rfl⟩,by simp [eval]⟩
  have sep (z : Board k) (_ : z ∈ Set.univ) (w : Board k) (_ : w ∈ Set.univ)
      (same : ∀ u ∈ stars k, u z = u w) : z = w := by
    apply Prod.ext
    · by_contra ne
      have h := same (sums k (Pi.single w.1 1,0)) ⟨_,rfl⟩
      simp [eval,ne] at h
    by_contra ne
    have h := same (sums k (0,Pi.single w.2 1)) ⟨_,rfl⟩
    simp [eval,ne] at h
  have h := labelDensity n a sparse _ _ exc live sep
  rw [Set.ncard_univ,Nat.card_prod,Nat.card_fin] at h
  exact h.trans (Nat.mul_le_mul_left _ rank)

end GroupOptimization.GeneralDeltaIP.Grid.Code
