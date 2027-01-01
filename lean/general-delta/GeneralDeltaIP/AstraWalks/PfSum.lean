import GeneralDeltaIP.AstraWalks.Expansion
import GeneralDeltaIP.AstraWalks.Reorder
import GeneralDeltaIP.FlowEquality.Compare

/-! # The weight of a matching is its monomial times its character value -/

noncomputable section
namespace GroupOptimization.GeneralDeltaIP.AstraWalks.Ports
open GeneralDeltaIP.Flow Signs DirectedPaths Finset Relation
open scoped Classical

variable {V I P : Type} {f : I → Dart V} {p : P → State V}
  {x y z : Node I P} {s : State V} {a b : Place V I P}
  {L : List (Node I P)} {W : List (Place V I P)} {i j : P}

open Equality Wick Pairings Matrix
variable {G : Type} [AddCommGroup G] {γ : Node I P → G} {χ : AddChar G ℂ}
variable {e : Transition f p} {S : Finset (Link f p)} {F : Finset P}
  {A : Finset (I ⊕ P)} {u : I ⊕ P}

abbrev first (f : I → Dart V) (p : P → State V) := leftEnd (dirs f p)
abbrev second (f : I → Dart V) (p : P → State V) := rightEnd (dirs f p)

theorem different (a : Link f p) : first f p a ≠ second f p a := by
  cases a with
  | inl e =>
    intro h
    have w := congrArg Prod.fst h
    exact e.property.1 w
  | inr => simp [first,second,leftEnd,rightEnd]

def weight (f : I → Dart V) (p : P → State V) (γ : Node I P → G) (χ : AddChar G ℂ)
    (e : Link f p) : FieldOf f p :=
  variableAt e * char _ _ χ (charge (toll f p γ) e)

theorem weights (S : Finset (Link f p)) :
    (∏ e ∈ S, weight f p γ χ e) =
    char _ _ χ (∑ e ∈ S, charge (toll f p γ) e) * mono f p S := by
  induction S using Finset.induction_on with
  | empty => simp [mono]
  | @insert e S n ih =>
    unfold mono at *
    rw [prod_insert n,sum_insert n,prod_insert n,ih,char_add]
    unfold weight
    ring

variable [Fintype I] [Fintype P]

theorem as_matrix :
    T f p γ χ = matrix (first f p) (second f p) (weight f p γ χ) := by
  rw [T,generic_eq]
  simp only [adjacency,matrix,weight,variableAt,char,twist,map_mul]

theorem pfSum : PfSum := by
  intro V I P G _ _ _ f p γ
  refine ⟨?_,fun L h χ ↦ ⟨full_pf f p γ χ h,unit_T f p γ χ⟩⟩
  intro F L a
  obtain ⟨σ,h,g⟩ := expansion (K := FieldOf f p) (first f p) (second f p) different L a.1
  have d : @List.toFinset (Node I P) (fun x y ↦ Classical.propDecidable (x = y)) L =
      univ \ F.image leaf := by convert a.2 using 2
  rw [d] at h g
  refine ⟨σ,h,?_⟩
  intro χ
  specialize g (weight f p γ χ)
  dsimp only at g
  rw [as_matrix,g]
  exact sum_congr rfl fun S _ ↦ by rw [weights,mul_assoc]

end GroupOptimization.GeneralDeltaIP.AstraWalks.Ports
