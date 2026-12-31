import GeneralDeltaIP.FlowEquality.Wedge
import GeneralDeltaIP.FlowEquality.Restricted
import GroupOptimization.EP.CharacterCut

/-! # Derivatives and low-rank matrices -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Flow.Equality

open Matrix Finset Module GainGraphs
open scoped Classical
open private matrix_deriv_mul rank_factor from GroupOptimization.EP.CharacterCut

variable {I U J K : Type} [Field K] [Algebra ℂ K]
  [Fintype U] [Fintype I] [Fintype J] (d : Derivation ℂ K K)

omit [Fintype U] [Fintype J] in
theorem derive_mul (A : Matrix U I K) (B : Matrix I J K) :
    (A * B).map d = A.map d * B + A * B.map d :=
  matrix_deriv_mul _ _ _

omit [Fintype U] in
theorem derive_vec (A : Matrix U I K) (x : I → K) :
    d ∘ (A *ᵥ x) = A.map d *ᵥ x + A *ᵥ (d ∘ x) := by
  ext i
  simp [mulVec,dotProduct,map_sum,Derivation.leibniz,Finset.sum_add_distrib,
    smul_eq_mul,mul_comm,add_comm]

theorem derive_inv [DecidableEq U] (A : Matrix U U K) (unit : IsUnit A.det) :
    A⁻¹.map d = -(A⁻¹ * A.map d * A⁻¹) := by
  have hder := derive_mul d A A⁻¹
  have hone : (1 : Matrix U U K).map d = 0 := by
    ext i j
    by_cases eq : i = j <;> simp [eq]
  rw [A.mul_nonsing_inv unit,hone] at hder
  have hneg := eq_neg_of_add_eq_zero_right hder.symm
  have hm := congrArg (fun M ↦ A⁻¹ * M) hneg
  simpa [← Matrix.mul_assoc,A.nonsing_inv_mul unit] using hm

theorem derive_rank (A : Matrix U I K) : (A.map d).rank ≤ 2*A.rank := by
  obtain ⟨P,Q,eq⟩ := rank_factor A
  conv_lhs => rw [eq,derive_mul]
  rw [two_mul]
  refine (rank_add _ _).trans (Nat.add_le_add ?_ ?_)
  · exact (rank_mul_le_right _ _).trans ((rank_le_card_height Q).trans_eq (Fintype.card_fin _))
  exact (rank_mul_le_left _ _).trans ((rank_le_card_width P).trans_eq (Fintype.card_fin _))

theorem derive_project (Z : Matrix U U K) (sk : Zᵀ = -Z)
    (u : U → K) (h : Kills (space Z) u) : Z.map d *ᵥ u ∈ space Z := by
  have van : Zᵀ *ᵥ u = 0 := funext fun i ↦ h _ (col_mem Z i)
  rw [sk,neg_mulVec,neg_eq_zero] at van
  have rel := derive_vec d Z u
  rw [van,show d ∘ (0 : U → K) = 0 from funext fun _ ↦ map_zero d] at rel
  exact ⟨-(d ∘ u),by rw [mulVecLin_apply,mulVec_neg]; exact
    (eq_neg_of_add_eq_zero_left rel.symm).symm⟩

omit [Fintype U] [Fintype I] in
theorem derive_scale (A : Matrix U I K) (s : K) :
    (s • A).map d = d s • A + s • A.map d := by
  ext
  simp [Derivation.leibniz,add_comm,mul_comm]

omit [Fintype U] [Fintype I] in
theorem derive_sub (A B : Matrix U I K) :
    (A-B).map d = A.map d - B.map d := by ext; simp

end GroupOptimization.GeneralDeltaIP.Flow.Equality
