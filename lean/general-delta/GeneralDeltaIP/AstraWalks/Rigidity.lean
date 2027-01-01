import GeneralDeltaIP.AstraWalks.SideRank
import GeneralDeltaIP.AstraWalks.Marked
import GeneralDeltaIP.AstraWalks.TrimVars
import GeneralDeltaIP.FlowEquality.Scale

/-! # Rigidity of normalization over a rational-function field -/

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
open Module LinearMap
variable [Fintype P] {Y : ∀ b, Submodule K (Vector K side b)}
  {A B : Matrix P P K}
open Rational GainGraphs
open private fixed from GeneralDeltaIP.FlowEquality.Scale

variable [Fintype I]

theorem blockDeriv (f : I → Dart V) (p : P → State V) (γ : Node I P → G)
    (side : P → Bool) (χ : AddChar G ℂ) (d : Diff (Link f p) ℂ) (hd : Partial d)
    (e : Link f p) : ((blockAt (responseAt f p γ χ) side false false).map (d e)).rank ≤ 2 := by
  let t := fun i : Side side false ↦ (leaf i.val : Node I P)
  let M := T f p γ χ
  have u : IsUnit M.det := unit_generic (dirs f p) (twist (toll f p γ) χ)
    (by simp [twist,charge])
  have sk : Mᵀ = -M := generic_skew _ _
  apply (rank_submatrix_le (M⁻¹.map (d e)) t t).trans
  rw [derive_inv _ _ u]
  have eq : M.map (d e) = alt (leftEnd (dirs f p) e) (rightEnd (dirs f p) e)
      (fieldConst _ _ (twist (toll f p γ) χ e)) :=
    partial_generic (variation hd) _ _ e
  rw [eq,wrap_alt _ (skew_inverse M sk u)]
  exact (rank_scale _ _).trans (rank_wedge _ _)

theorem rigid (ψ : AddChar G ℂ) (s : FieldOf f p)
    (low : (s • blockAt (responseAt f p γ 1) side false false -
      blockAt (responseAt f p γ ψ) side false false).rank ≤ 2*c)
    (high : 10*c+10 < (blockAt (responseAt f p γ 1) side false false).rank) :
    ∃ t : ℂ, algebraMap ℂ (FieldOf f p) t = s := by
  obtain ⟨d,h⟩ := exists_partial (Link f p) ℂ
  apply base h
  intro e
  exact fixed _ _ s (d e) (2*c) low
    (blockDeriv f p γ side 1 _ h e) (blockDeriv f p γ side ψ _ h e) (by omega)

end GroupOptimization.GeneralDeltaIP.AstraWalks.Ports