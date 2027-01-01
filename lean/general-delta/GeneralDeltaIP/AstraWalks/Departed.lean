import GeneralDeltaIP.AstraWalks.TrimVars
import GeneralDeltaIP.FlowEquality.Partial

/-! # Deleted object nodes are isolated baseline blocks -/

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

open private unchanged from GeneralDeltaIP.FlowEquality.Loss

private theorem isolated {U E : Type} [Fintype U] [Fintype E] (d : E → Dart U)
    (c : E ⊕ U → ℂ) (base : ∀ v, c (.inr v) = 1) (O : Finset U)
    (x y : State U) (m : x.1 ∈ O) (n : y ≠ mate x) :
    (generic d (trim d O c))⁻¹ x y = 0 := by
  by_contra t
  have z := trim_reach (f := d) (X := O) c base
    (arrived (mem_singleton_self (mate x))) (y := y) (x := x) t
  suffices ∀ v, Arrives d {mate x} O v → v = mate x from n (this y z)
  intro v h
  induction h with
  | start a _ => exact mem_singleton.mp a
  | step _ e _ ih =>
    exact ((mem_sdiff.mp e.1).2 (by rw [ih]; exact m)).elim

variable [Fintype I] [Fintype P]

theorem deleted_zero (f : I → Dart V) (p : P → State V) (γ : Node I P → G)
    (χ : AddChar G ℂ) (O : Finset (I ⊕ P)) (x y : Node I P) (m : x.1 ∈ O)
    (n : y ≠ mate x) :
    (cutT f p γ χ O)⁻¹ x y = 0 ∧ (cutT f p γ χ O)⁻¹ y x = 0 := by
  let d := dirs f p
  let c := twist (V := I ⊕ P) (toll f p γ) χ
  have z : (cutT f p γ χ O)⁻¹ x y = 0 := by
    unfold cutT
    convert isolated d c (fun _ ↦ by simp [c,twist,charge]) O x y m n using 5
  have sk := skew_inverse (cutT f p γ χ O) (generic_skew d (trim d O c))
    (unit_cut f p γ χ O)
  have e : (cutT f p γ χ O)⁻¹ y x = -(cutT f p γ χ O)⁻¹ x y :=
    congrArg (fun N ↦ N x y) sk
  exact ⟨z,by rw [e,z,neg_zero]⟩

theorem on_remain (f : I → Dart V) (p : P → State V) (γ : Node I P → G)
    (χ : AddChar G ℂ) (O : Finset (I ⊕ P)) (x y : Remain O) :
    deleted f p γ χ O x y = cutT f p γ χ O x.val y.val :=
  unchanged (dirs f p) O (twist (toll f p γ) χ) x.val y.val x.property y.property

end GroupOptimization.GeneralDeltaIP.AstraWalks.Ports
