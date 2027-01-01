import GeneralDeltaIP.AstraWalks.Specialize
import GeneralDeltaIP.FlowEquality.Loss

/-! # Setting incident transition variables to zero -/

noncomputable section
namespace GroupOptimization.GeneralDeltaIP.AstraWalks.Ports
open GeneralDeltaIP.Flow Signs DirectedPaths Finset Relation
open scoped Classical

variable {V I P : Type} {f : I → Dart V} {p : P → State V}
  {x y z : Node I P} {s : State V} {a b : Place V I P}
  {L : List (Node I P)} {W : List (Place V I P)} {i j : P}

open Equality Wick Pairings Matrix
variable {G : Type} [AddCommGroup G] {γ : Node I P → G} {χ : AddChar G ℂ}
open Rational
variable {O : Finset (I ⊕ P)}

variable [Fintype I] [Fintype P]

def cutT (f : I → Dart V) (p : P → State V) (γ : Node I P → G) (χ : AddChar G ℂ)
    (O : Finset (I ⊕ P)) :=
  generic (dirs f p) (trim (dirs f p) O (twist (toll f p γ) χ))

theorem unit_generic {U E : Type} [Fintype U] [Fintype E] [DecidableEq U]
    (d : E → Dart U) (c : E ⊕ U → ℂ) (one : ∀ v, c (.inr v) = 1) :
    IsUnit (generic d c).det := by
  convert generic_unit d c one using 2

theorem unit_cut (f : I → Dart V) (p : P → State V) (γ : Node I P → G)
    (χ : AddChar G ℂ) (O : Finset (I ⊕ P)) : IsUnit (cutT f p γ χ O).det :=
  unit_generic (dirs f p) (trim (dirs f p) O (twist (toll f p γ) χ))
    (fun _ ↦ by simp [trim,twist,charge])

set_option maxHeartbeats 500000 in
theorem trimT (f : I → Dart V) (p : P → State V) (γ : Node I P → G)
    (χ : AddChar G ℂ) (O : Finset (I ⊕ P)) :
    (Equality.poly (dirs f p) (twist (toll f p γ) χ)).map (zeta ℂ (affected f p O)) = cutT f p γ χ O := by
  rw [Equality.poly,adjacency_map,cutT,generic_eq]
  congr 1
  funext e
  rw [map_mul,eval_X,eval_C,map_mul]
  cases e with
  | inl e =>
    have h : Sum.inl e ∈ affected f p O ↔ e.val.1.1 ∈ O ∨ e.val.2.1 ∈ O := by
      constructor
      · rintro ⟨j,k,n⟩
        obtain rfl := Sum.inl.inj k
        exact n
      exact fun n ↦ ⟨e,rfl,n⟩
    simp only [h,trim,dirs,mate]
    by_cases m : e.val.1.1 ∈ O ∨ e.val.2.1 ∈ O <;> simp [m]
  | inr => simp [affected,trim]

theorem replacement (f : I → Dart V) (p : P → State V) (γ : Node I P → G)
    (χ : AddChar G ℂ) (O : Finset (I ⊕ P)) (x y) :
    evaluates (affected f p O) ((T f p γ χ)⁻¹ x y) ((cutT f p γ χ O)⁻¹ x y) := by
  rw [← trimT]
  exact eval_inv _ (unit_generic (dirs f p) (twist (toll f p γ) χ)
    (fun _ ↦ by simp [twist,charge])) (by rw [trimT]; exact unit_cut ..) x y
end GroupOptimization.GeneralDeltaIP.AstraWalks.Ports
