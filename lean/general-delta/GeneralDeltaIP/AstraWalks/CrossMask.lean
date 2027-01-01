import GeneralDeltaIP.AstraWalks.ScaleTests
import GeneralDeltaIP.AstraWalks.Stabilize

/-! # The cross-block difference survives further specialization -/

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

def mask (side : P → Bool) (A B : Matrix P P K) : Matrix P P K :=
  Matrix.of fun i j ↦ if side i = side j then 0 else A i j - B i j

theorem mask_small (size : large side c Y) (h : invisible A B Y) :
    (mask side A B).rank ≤ 4*c := by
  apply wholeRank size
  intro x y a b
  have eq : blockAt (mask side A B) side x.1 y.1 =
      if x.1 = y.1 then 0 else blockAt A side x.1 y.1 - blockAt B side x.1 y.1 := by
    ext i j
    by_cases e : x.1 = y.1 <;> simp [e,blockAt,mask,i.property,j.property]
  rw [test_block,eq]
  split
  · simp
  rename_i ne
  have t := cross_test h x y a b ne
  rw [test_block,test_block] at t
  rw [sub_mulVec,dotProduct_sub,t,sub_self]

variable [Fintype I] {ψ : AddChar G ℂ}

theorem smallBlocks {Y : ∀ b, Submodule (FieldOf f p) (Vector (FieldOf f p) side b)}
    (size : large side c Y) (h : Fail f p γ side ψ Y)
    (absent : ∀ χ : AddChar G ℂ, ∀ i j, side i = side j → padded f p γ χ O i j = 0) :
    (delta f p γ side ψ 1 O).rank ≤ 4*c := by
  apply le_trans _ (mask_small size
    (show invisible (responseAt f p γ 1) (responseAt f p γ ψ) Y from h))
  apply rankSpecial (M := affected f p O)
  intro i j
  have eq (d) : ratio 1 d = 1 := by simp [ratio]
  simp only [delta,normalized,mask,of_apply,eq,map_one,one_mul,mul_one]
  split
  · rename_i a
    rw [absent _ _ _ a,absent _ _ _ a,sub_zero]
    exact ⟨0,rfl,map_zero _⟩
  exact (of_eval (replacement f p γ 1 O (leaf i) (leaf j))).sub
    (of_eval (replacement f p γ ψ O (leaf i) (leaf j)))

end GroupOptimization.GeneralDeltaIP.AstraWalks.Ports