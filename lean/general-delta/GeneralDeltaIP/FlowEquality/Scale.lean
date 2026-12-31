import GeneralDeltaIP.FlowEquality.Partial
import GeneralDeltaIP.FlowEquality.Low

/-! # The normalization is fixed by every edge derivative -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Flow.Equality

open Matrix Finset Module GainGraphs
open scoped Classical

variable {K U : Type} [Field K] [Fintype U]

theorem rank_wedge (x y : U → K) : (wedge x y).rank ≤ 2 := by
  have le : space (wedge x y) ≤ plane K x y := by
    rintro _ ⟨u,rfl⟩
    exact wedge_in x y u
  exact (Submodule.finrank_mono le).trans (dim_plane x y)

private theorem fixed [Algebra ℂ K] (A B : Matrix U U K) (s : K)
    (d : Derivation ℂ K K) (n : ℕ) (low : (s • A - B).rank ≤ n)
    (a : (A.map d).rank ≤ 2) (b : (B.map d).rank ≤ 2)
    (big : 2*n + 4 < A.rank) : d s = 0 := by
  by_contra ne
  have eq : d s • A = (s • A - B).map d - (s • A.map d - B.map d) := by
    rw [derive_sub,derive_scale]
    abel
  have bound := derive_rank d (s • A - B)
  have r := rank_diff ((s • A - B).map d) (s • A.map d - B.map d)
  rw [← eq] at r
  have q := (rank_diff (s • A.map d) (B.map d)).trans
    (Nat.add_le_add ((rank_scale _ _).trans a) b)
  have u := rank_scale (d s • A) (d s)⁻¹
  rw [inv_smul_smul₀ ne] at u
  omega

theorem scaleFixed : ScaleFixed := by
  intro V I G _ _ _ w n f γ τ j s δ basis _ low big e
  have lim (i : AddChar G ℂ) :
      ((principal (response f γ τ i) false).map (δ e)).rank ≤ 2 := by
    let H := hole τ ∘ Prod.mk false
    apply (rank_submatrix_le ((inv f (twist γ i)).map (δ e)) H H).trans
    rw [partial_inv basis _ _ (baseline γ i)]
    exact (rank_scale _ _).trans (rank_wedge _ _)
  refine fixed _ _ s (δ e) n ?_ (lim 1) (lim j) big
  have eq : s • principal (response f γ τ 1) false - principal (response f γ τ j) false =
      principal (defect f γ τ j s) false := by
    ext
    simp [principal,defect,residual_apply,scale]
  rw [eq]
  exact (rank_submatrix_le _ _ _).trans low

end GroupOptimization.GeneralDeltaIP.Flow.Equality
