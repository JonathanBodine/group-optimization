import GeneralDeltaIP.AstraWalks.Tensor
import GeneralDeltaIP.AstraWalks.FilteredPairs
import GeneralDeltaIP.AstraWalks.Marked
import GeneralDeltaIP.AstraWalks.Theta

/-! # Simultaneous rank-two derivatives of both skew matrices -/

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

def twisted (γ : Node I P → G) (ψ : AddChar G ℂ) (a : NodeWeights f p) (x : Node I P) :=
  a x * algebraMap ℂ (FieldOf f p) (ψ (γ x))

variable [Fintype I] [Fintype P]

theorem pulse_T (hd : Partial δ) (γ : Node I P → G) (ψ : AddChar G ℂ)
    (v : V) (a b : NodeWeights f p) :
    (T f p γ ψ).map (pulse δ v a b) =
      wedge (beam f p v true (twisted γ ψ a)) (beam f p v false (twisted γ ψ b)) := by
  rw [← tensor_formula]
  ext x y
  rw [Matrix.map_apply,pulse_apply,Matrix.sum_apply]
  refine sum_congr rfl fun e _ ↦ ?_
  have h : δ (.inl e) (T f p γ ψ x y) =
      alt e.val.1 e.val.2
        (algebraMap ℂ (FieldOf f p) (ψ (γ e.val.1 + γ e.val.2))) x y := by
    have m := partial_generic (variation hd) (dirs f p) (twist (toll f p γ) ψ) (.inl e)
    simp only [leftEnd,rightEnd,dirs,mate_twice] at m
    exact congrArg (fun N ↦ N x y) m
  rw [h,AddChar.map_add_eq_mul,map_mul]
  simp only [alt,of_apply,twisted]
  split_ifs <;> ring

theorem pulse_motion (hd : Partial δ) (γ : Node I P → G) (ψ : AddChar G ℂ)
    (g : P → ℂ) (v : V) (a b : NodeWeights f p) :
    let M := transfer f p
    let N := paint f p γ ψ g
    Motion (pulse δ v a b) M N (discrepancy f p γ ψ g)
      (M *ᵥ beam f p v true a) (M *ᵥ beam f p v false b)
      (N *ᵥ beam f p v true (twisted γ ψ a)) (N *ᵥ beam f p v false (twisted γ ψ b)) := by
  have one (a : NodeWeights f p) : twisted γ 1 a = a := by ext; simp [twisted]
  have k := pulse_T hd γ 1 v a b
  rw [one,one] at k
  exact local_motion γ ψ g _ _ _ _ _ k (pulse_T hd γ ψ v a b)

end GroupOptimization.GeneralDeltaIP.AstraWalks.Ports