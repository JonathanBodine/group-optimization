import GeneralDeltaChallenges.AstraWalksTheta
import GeneralDeltaIP.AstraWalks.Variation

/-! # Both orders of an independent object determine a unique matrix -/

noncomputable section
namespace GroupOptimization.GeneralDeltaIP.AstraWalks.Ports
open GeneralDeltaIP.Flow Signs DirectedPaths Finset Relation
open scoped Classical

variable {V I P : Type} {f : I → Dart V} {p : P → State V}
  {x y z : Node I P} {s : State V} {a b : Place V I P}
  {L : List (Node I P)} {W : List (Place V I P)} {i j : P}

open Equality Wick Pairings Matrix
variable {G : Type} [AddCommGroup G] {γ : Node I P → G} {χ : AddChar G ℂ}
open Trails
variable {side : P → Bool} {O R : Finset (I ⊕ P)} {ω : ℂ} {X : Finset V}
  {q c b₀ : ℕ} {K : Type} [Field K]
open Module
variable {J U : Type} {g : P → ℂ} {ψ : AddChar G ℂ}
  {M N : Matrix P (State J) K} {Y : Matrix P P K} {θ : Two K} {u : State J}
  {a b a' b' : State J → K}

theorem pair_value (M : Matrix P (State J) K) (u : State J) (θ : Two K) (j : Fin 2) :
    (pairCols M u * θ).col j = θ 0 j • M.col u + θ 1 j • M.col (mate u) := by
  ext i
  simp [pairCols,Matrix.mul_apply,Fin.sum_univ_two,mul_comm]

variable [Fintype P]

theorem matrix_rep (h : basisChange M N Y u θ) :
    ∃ C : Matrix P (Fin 2) K, pairCols N u = pairCols M u * θ + Y * C := by
  obtain ⟨⟨v,a⟩,⟨w,b⟩⟩ := h
  let C := Matrix.of fun i ↦ ![v i,w i]
  refine ⟨C,?_⟩
  have t (j) : (pairCols N u).col j = (pairCols M u * θ).col j + Y *ᵥ C.col j := by
    rw [pair_value]
    fin_cases j
    · exact (sub_eq_iff_eq_add.mp a.symm).trans (add_comm _ _)
    exact (sub_eq_iff_eq_add.mp b.symm).trans (add_comm _ _)
  exact Matrix.ext fun i j ↦ congrFun (t j) i

omit [Fintype P] in
theorem wedge_rev (x y : P → K) : wedge y x = -wedge x y := by rw [wedge,wedge,neg_sub]

variable [Fintype I]

theorem skew_disc (f : I → Dart V) (p : P → State V) (γ : Node I P → G)
    (ψ : AddChar G ℂ) (g : P → ℂ) :
    (discrepancy f p γ ψ g)ᵀ = -discrepancy f p γ ψ g := by
  have e : transfer f p = rowsAt 1 leaf (T f p γ 1)⁻¹ := by
    ext
    simp [neutral f p γ,rowsAt,rescale]
  rw [discrepancy,e]
  exact skew_response _ _ _ _
    (skew_inverse _ (generic_skew _ _) (unit_T _ _ _ _))
    (skew_inverse _ (generic_skew _ _) (unit_T _ _ _ _))

theorem paired_wedge (f : I → Dart V) (p : P → State V) (γ : Node I P → G)
    (ψ : AddChar G ℂ) (g : P → ℂ) (u : Node I P) :
    let M := transfer f p
    let N := paint f p γ ψ g
    modulo (discrepancy f p γ ψ g) (wedge (M.col u) (M.col (mate u)))
      (wedge (N.col u) (N.col (mate u))) := by
  intro M N
  rcases u with ⟨v,d⟩
  have h := link_motion f p γ ψ g (.inr v)
  simp only [leftEnd,rightEnd,twist,charge,AddChar.map_zero_eq_one,map_one,one_smul] at h
  cases d
  · change modulo _ (wedge (M.col (v,false)) (M.col (v,true)))
      (wedge (N.col (v,false)) (N.col (v,true)))
    rw [wedge_rev (M.col (v,true)),wedge_rev (N.col (v,true))]
    intro x y a b
    rw [← neg_sub',neg_mulVec,dotProduct_neg,h x y a b,neg_zero]
  exact h

theorem theta_ex {u : Node I P} (h : objFree (transfer f p) (discrepancy f p γ ψ g) u) :
    ∃ θ : Two (FieldOf f p), basisChange (transfer f p) (paint f p γ ψ g)
      (discrepancy f p γ ψ g) u θ ∧ θ.det = 1 ∧
      (∀ θ', basisChange (transfer f p) (paint f p γ ψ g) (discrepancy f p γ ψ g) u θ' → θ' = θ) ∧
      ∃ C : Matrix P (Fin 2) (FieldOf f p), pairCols (paint f p γ ψ g) u =
        pairCols (transfer f p) u * θ + discrepancy f p γ ψ g * C := by
  obtain ⟨θ,t,m,k⟩ := (wedges _ (skew_disc f p γ ψ g)).2.2.2.1 _ _ _ _ (paired_wedge f p γ ψ g u) h
  exact ⟨θ,t,m,k,matrix_rep (M := transfer f p) (N := paint f p γ ψ g) (u := u) t⟩

end GroupOptimization.GeneralDeltaIP.AstraWalks.Ports