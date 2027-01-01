import GeneralDeltaChallenges.AstraWalksTheta
import GeneralDeltaIP.AstraWalks.Motion

/-! # Differentiating both columns of an object matrix -/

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

variable [Fintype P] {L : Type} [Field L]

theorem grow_basis (φ : K →+* L) (h : basisChange M N Y u θ) :
    basisChange (M.map φ) (N.map φ) (Y.map φ) u (θ.map φ) := by
  have map (v : State J) (a b : K)
      (r : N.col v - (a • M.col u + b • M.col (mate u)) ∈ space Y) :
      (N.map φ).col v - (φ a • (M.map φ).col u + φ b • (M.map φ).col (mate u)) ∈
        space (Y.map φ) := by
    convert (grow_space φ Y).map _ r using 1
    ext; simp
  exact ⟨map _ _ _ h.1,map _ _ _ h.2⟩

variable [Algebra ℂ K] {d : Derivation ℂ K K}
  {F : Submodule K (P → K)} {x₀ y₀ z₀ w₀ : P → K}

theorem moving (d : Derivation ℂ K K)
    (my : space (Y.map d) ≤ F)
    (mp : ∀ i, (M.map d).col i ∈ F) (mq : ∀ i, (N.map d).col i ∈ F)
    {v : State J} {s t : K}
    (rep : N.col v - (s • M.col u + t • M.col (mate u)) ∈ space Y) :
    d s • M.col u + d t • M.col (mate u) ∈ space Y ⊔ F := by
  obtain ⟨c,e⟩ := rep
  have h : d ∘ (Y *ᵥ c) = d ∘ (N.col v - (s • M.col u + t • M.col (mate u))) :=
    congrArg (d ∘ ·) e
  rw [derive_vec] at h
  have q : d s • M.col u + d t • M.col (mate u) =
      -(Y *ᵥ (d ∘ c)) + ((N.map d).col v -
        (s • (M.map d).col u + t • (M.map d).col (mate u)) - Y.map d *ᵥ c) := by
    ext i
    have k := congrFun h i
    simp only [Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,Function.comp_apply,
      Matrix.col_apply,Matrix.map_apply,map_sub,map_add,Derivation.leibniz,Pi.neg_apply] at k ⊢
    linear_combination k
  rw [q]
  exact Submodule.add_mem_sup ((space Y).neg_mem (show _ ∈ space Y from ⟨_,rfl⟩))
    (F.sub_mem (F.sub_mem (mq _) (F.add_mem (F.smul_mem _ (mp _)) (F.smul_mem _ (mp _))))
      (my ⟨_,rfl⟩))

theorem change_in (h : basisChange M N Y u θ) (d : Derivation ℂ K K)
    (my : space (Y.map d) ≤ F)
    (mp : ∀ i, (M.map d).col i ∈ F) (mq : ∀ i, (N.map d).col i ∈ F) (j : Fin 2) :
    d (θ 0 j) • M.col u + d (θ 1 j) • M.col (mate u) ∈ space Y ⊔ F := by
  fin_cases j
  · exact moving d my mp mq h.1
  exact moving d my mp mq h.2

theorem change_zero (h : basisChange M N Y u θ) (d : Derivation ℂ K K)
    (my : space (Y.map d) ≤ F)
    (mp : ∀ i, (M.map d).col i ∈ F) (mq : ∀ i, (N.map d).col i ∈ F)
    (ind : Independent (space Y ⊔ F) (M.col u) (M.col (mate u))) :
    θ.map d = 0 := by
  ext i j
  obtain ⟨l,r⟩ := ind _ _ (change_in h d my mp mq j)
  fin_cases i
  · exact l
  exact r

end GroupOptimization.GeneralDeltaIP.AstraWalks.Ports