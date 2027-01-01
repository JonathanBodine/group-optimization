import GeneralDeltaIP.AstraWalks.Force

/-! # Pfaffian complementary minors, uniformly in the twist -/

noncomputable section
namespace GroupOptimization.GeneralDeltaIP.AstraWalks.Ports
open GeneralDeltaIP.Flow Signs DirectedPaths Finset Relation
open scoped Classical

variable {V I P : Type} {f : I → Dart V} {p : P → State V}
  {x y z : Node I P} {s : State V} {a b : Place V I P}
  {L : List (Node I P)} {W : List (Place V I P)} {i j : P}

open Equality Wick Pairings Matrix
variable {G : Type} [AddCommGroup G] {γ : Node I P → G} {χ : AddChar G ℂ}

theorem leaf_inj : Function.Injective (leaf (I := I) (P := P)) := by
  intro i j h
  exact Sum.inr.inj (congrArg Prod.fst h)

theorem complementary : Complementary := by
  intro V I P G _ _ _ f p γ L M R l n even r
  have eq (x) : x ∈ R ↔ ¬ ∃ i ∈ M, leaf i = x := by
    rw [← List.mem_toFinset,r.2]
    simp
  have perm := interleave leaf_inj n l.1 l.2 r.1 eq
  obtain ⟨s,u,h⟩ := reorder (K := FieldOf f p) perm []
  refine ⟨s,u,?_⟩
  intro χ
  let A := T f p γ χ
  let D : P → Node I P → FieldOf f p := fun i ↦ Pi.single (leaf i) 1
  have sk : Aᵀ = -A := generic_skew (dirs f p) (twist (toll f p γ) χ)
  have sb : Skew (border A D) := by
    intro x y
    cases x <;> cases y <;> simp [border]
    exact skew_T f p γ χ _ _
  have e := h _ sb
  rw [List.nil_append,List.nil_append,borderSchur A D L sk (unit_T f p γ χ) l.2 M] at e
  have b := forced A leaf_inj n (R := R) (fun i m v ↦ (eq _).mp v ⟨i,m,rfl⟩)
  rw [even.neg_one_pow,one_mul] at b
  rw [show pf (border A D) (pins leaf M ++ R.map Sum.inr) = _ from b] at e
  have z : (fun i j ↦ D i ⬝ᵥ A⁻¹ *ᵥ D j) = (fun i j ↦ responseAt f p γ χ i j) := by
    funext i j
    simp [D,A,responseAt]
  rw [z,mul_comm] at e
  exact e

end GroupOptimization.GeneralDeltaIP.AstraWalks.Ports
