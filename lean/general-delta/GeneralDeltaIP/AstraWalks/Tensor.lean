import GeneralDeltaIP.AstraWalks.AvoidZeros

/-! # A rank-one table of transition derivatives at a vertex -/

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

abbrev NodeWeights (f : I → Dart V) (p : P → State V) :=
  Node I P → FieldOf f p

variable [Fintype I] [Fintype P]

def pulse (δ : Diff (Link f p) ℂ) (v : V) (a b : NodeWeights f p) :=
  ∑ e : Transition f p, if atSite e v then
    (a e.val.1 * b e.val.2) • δ (.inl e) else 0

theorem pulse_apply (δ : Diff (Link f p) ℂ) (v : V) (a b : NodeWeights f p) (z : FieldOf f p) :
    pulse δ v a b z =
      ∑ e : Transition f p, if atSite e v then
        (a e.val.1 * b e.val.2) * δ (.inl e) z else 0 := by
  simp [pulse,← sum_filter]

theorem pulse_form (δ : Diff (Link f p) ℂ) (v : V) (z : FieldOf f p) :
    bilinearAt (fun a b ↦ pulse δ v a b z) := by
  constructor
  · intro y x w t
    simp only [pulse_apply,Finset.mul_sum,← sum_add_distrib,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    refine sum_congr rfl fun e _ ↦ ?_
    split <;> ring
  intro x y w t
  simp only [pulse_apply,Finset.mul_sum,← sum_add_distrib,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  refine sum_congr rfl fun e _ ↦ ?_
  split <;> ring

theorem pulse_single (δ : Diff (Link f p) ℂ) (h : atSite e v) (z : FieldOf f p) :
    pulse δ v (Pi.single e.val.1 1) (Pi.single e.val.2 1) z = δ (.inl e) z := by
  rw [pulse_apply,sum_eq_single e]
  · simp [h]
  · intro j _ n
    by_cases a : j.val.1 = e.val.1
    · have b : j.val.2 ≠ e.val.2 := fun b ↦ n (Subtype.ext (Prod.ext a b))
      simp [Pi.single_apply,b]
    simp [Pi.single_apply,a]
  simp

theorem lamp {δ : Diff (Link f p) ℂ} [Fintype V] (h : v ∈ vertexSet δ t) :
    ∃ i j, ∃ a b : NodeWeights f p, pulse δ v a b (t i j) ≠ 0 := by
  obtain ⟨e,m,l⟩ := (mem_filter.mp h).2
  by_contra! z
  apply l
  ext i j
  exact (pulse_single δ m _).symm.trans (z i j _ _)

end GroupOptimization.GeneralDeltaIP.AstraWalks.Ports