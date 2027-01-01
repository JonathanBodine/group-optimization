import GeneralDeltaIP.AstraWalks.Rigidity
import GeneralDeltaIP.AstraWalks.ScaleTests
import GeneralDeltaIP.AstraWalks.Nested
import Mathlib.Analysis.Complex.Polynomial.Basic

/-! # The bounded-rank difference when both diagonal blocks are large -/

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

variable [Fintype I] {ψ : AddChar G ℂ}

theorem largeBlocks {Y : ∀ b, Submodule (FieldOf f p) (Vector (FieldOf f p) side b)}
    (size : large side c Y) (h : Fail f p γ side ψ Y)
    (high : ∀ d, 10*c+10 < (blockAt (responseAt f p γ 1) side d d).rank) :
    ∃ ω : ℂ, ω ≠ 0 ∧ (delta f p γ side ψ ω ∅).rank ≤ 4*c := by
  obtain ⟨s,nz,m⟩ := proportional size
    (show invisible (responseAt f p γ 1) (responseAt f p γ ψ) Y from h) high
  obtain ⟨t,u⟩ := rigid ψ s (proportional_small size nz m) (high false)
  obtain ⟨w,e⟩ := IsAlgClosed.exists_pow_nat_eq t (by decide : 0 < 2)
  let a := algebraMap ℂ (FieldOf f p)
  have ew : a w ^ 2 = s := by rw [← map_pow,e]; exact u
  have n : a w ≠ 0 := fun t ↦ nz (by rw [← ew,t]; simp)
  refine ⟨w,fun q ↦ n (by rw [q,map_zero]),?_⟩
  rw [delta,padded_empty,padded_empty]
  have r : (fun d ↦ a (ratio w d)) = fun d ↦ if d then a w else (a w)⁻¹ := by
    funext d
    cases d <;> simp [ratio]
  rw [show algebraMap ℂ (FieldOf f p) = a from rfl,r]
  exact proportional_total size n ew m

end GroupOptimization.GeneralDeltaIP.AstraWalks.Ports