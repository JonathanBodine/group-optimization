import GeneralDeltaIP.AstraWalks.Objects
import GeneralDeltaChallenges.AstraWalksActive

/-! # Factoring an outer product by the two signs -/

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

def beam (f : I → Dart V) (p : P → State V)
    (v : V) (d : Bool) (a : Node I P → K) (x : Node I P) :=
  if spot f p x = some (v,d) then a x else 0

variable [Fintype I] [Fintype P]

theorem pulse_entry (v : V) (a b : Node I P → K) (x y : Node I P) :
    (∑ e : Transition f p, if e.val.1 = x ∧ e.val.2 = y then
      (if atSite e v then a e.val.1 * b e.val.2 else 0) else 0) =
      beam f p v true a x * beam f p v false b y := by
  by_cases m : spot f p x = some (v,true) ∧ spot f p y = some (v,false)
  · let e : Transition f p := ⟨(x,y),spot_unique m.1 m.2 rfl (by simp),v,m⟩
    rw [sum_eq_single e]
    · simp only [e,atSite,m,beam,ite_true,and_self]
    · intro j _ n
      have q : ¬ (j.val.1 = x ∧ j.val.2 = y) := fun h ↦ n (Subtype.ext (Prod.ext h.1 h.2))
      simp [q]
    simp
  have z : beam f p v true a x * beam f p v false b y = 0 := by
    unfold beam
    split_ifs <;> first | tauto | simp
  rw [z]
  refine sum_eq_zero fun j _ ↦ ?_
  split
  · rename_i h
    obtain ⟨rfl,rfl⟩ := h
    exact ite_eq_right (show ¬atSite j v from m)
  rfl

theorem tensor_formula (v : V) (a b : Node I P → K) :
    (∑ e : Transition f p, alt e.val.1 e.val.2
      (if atSite e v then a e.val.1 * b e.val.2 else 0)) =
    wedge (beam f p v true a) (beam f p v false b) := by
  ext x y
  simp only [Matrix.sum_apply,alt,of_apply,sum_sub_distrib,wedge,
    Matrix.sub_apply,vecMulVec_apply]
  rw [mul_comm (beam f p v false b x),← pulse_entry,← pulse_entry]
  congr 1 <;> refine sum_congr rfl fun e _ ↦ ?_ <;> split_ifs <;> rfl

end GroupOptimization.GeneralDeltaIP.AstraWalks.Ports