import GeneralDeltaIP.AstraWalks.RowLoss
/-! # A change of coordinates at a pair of surviving columns -/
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
open Rational
variable {δ : Diff (Link f p) ℂ} {v : V} {e : Transition f p}
  {t : Two (FieldOf f p)} {o : Node I P}

variable [Fintype P] [Algebra ℂ K] {F : Submodule K (P → K)}

theorem movingAt (d : Derivation ℂ K K)
    (my : space (Y.map d) ≤ F)
    {v : State J} {s t : K}
    (mx : (M.map d).col u ∈ F) (mz : (M.map d).col (mate u) ∈ F)
    (n : (N.map d).col v ∈ F)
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
    (F.sub_mem (F.sub_mem n (F.add_mem (F.smul_mem _ mx) (F.smul_mem _ mz)))
      (my ⟨_,rfl⟩))

theorem lost_change (h : basisChange M N Y u θ) (d : Derivation ℂ K K)
    (my : space (Y.map d) ≤ F)
    (mx : (M.map d).col u ∈ F) (mz : (M.map d).col (mate u) ∈ F)
    (nx : (N.map d).col u ∈ F) (ny : (N.map d).col (mate u) ∈ F)
    (ind : Independent (space Y ⊔ F) (M.col u) (M.col (mate u))) :
    θ.map d = 0 := by
  obtain ⟨l,r⟩ := ind _ _ (movingAt d my mx mz nx h.1)
  obtain ⟨p,q⟩ := ind _ _ (movingAt d my mx mz ny h.2)
  ext i j
  fin_cases i <;> fin_cases j
  · exact l
  · exact p
  · exact r
  exact q

end GroupOptimization.GeneralDeltaIP.AstraWalks.Ports
