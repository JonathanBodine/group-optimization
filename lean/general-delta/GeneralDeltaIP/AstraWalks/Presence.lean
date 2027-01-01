import GeneralDeltaIP.AstraWalks.Alternation
import GeneralDeltaChallenges.AstraWalksSpecial
import GeneralDeltaIP.FlowEquality.Arrives

/-! # Nonzero inverse entries lie on directed walks -/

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

open private no_entry from GeneralDeltaIP.FlowEquality.Arrives

variable [Fintype I] [Fintype P]

private theorem link_step (a : Link f p) :
    ReflTransGen (steps f p).Adj (first f p a) (mate (second f p a)) ∧
      ReflTransGen (steps f p).Adj (second f p a) (mate (first f p a)) := by
  cases a with
  | inr v =>
    simp only [first,second,leftEnd,rightEnd,mate,Bool.not_true,Bool.not_false]
    exact ⟨.refl,.refl⟩
  | inl e =>
    simp only [first,second,leftEnd,rightEnd,dirs,mate_twice]
    exact ⟨.single (chosen_step (S := univ) ⟨e,mem_univ _,.inl ⟨rfl,mate_twice _⟩⟩),
      .single (chosen_step (S := univ) ⟨e,mem_univ _,.inr ⟨rfl,mate_twice _⟩⟩)⟩

theorem support_T (a : T f p γ χ x y ≠ 0) :
    ReflTransGen (steps f p).Adj x (mate y) := by
  rw [T,generic_eq,adjacency,Matrix.sum_apply] at a
  obtain ⟨e,_,n⟩ := exists_ne_zero_of_sum_ne_zero a
  by_cases h : leftEnd (dirs f p) e = x ∧ rightEnd (dirs f p) e = y
  · obtain ⟨rfl,rfl⟩ := h
    exact (link_step e).1
  by_cases k : leftEnd (dirs f p) e = y ∧ rightEnd (dirs f p) e = x
  · obtain ⟨rfl,rfl⟩ := k
    exact (link_step e).2
  simp [alt,h,k] at n

theorem blocked {U K : Type} [Fintype U] [DecidableEq U] [Field K]
    {u v : State U} (A : Matrix (State U) (State U) K) (unit : IsUnit A.det)
    (R : State U → Prop) (closed : ∀ x y, A x y ≠ 0 → R x → R (mate y))
    (h : R (mate u)) (out : ¬R v) : A⁻¹ u v = 0 := by
  convert no_entry A (by convert unit using 2) R closed h out using 5

theorem support_inv (a : (T f p γ χ)⁻¹ x y ≠ 0) :
    ReflTransGen (steps f p).Adj (mate x) y := by
  by_contra n
  exact a (blocked (u := x) (v := y) (T f p γ χ) (unit_T _ _ _ _)
    (ReflTransGen (steps f p).Adj (mate x)) (fun _ _ h t ↦ t.trans (support_T h)) .refl n)

end GroupOptimization.GeneralDeltaIP.AstraWalks.Ports
