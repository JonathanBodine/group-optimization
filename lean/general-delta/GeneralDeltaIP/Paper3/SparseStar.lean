import GeneralDeltaIP.Paper3.SparseContract

/-!
# Grounded stars of linear readings over a field
-/

noncomputable section

set_option autoImplicit false

namespace GroupOptimization.GeneralDeltaIP.Paper.S3

namespace Sparse

open Binary Function Matrix Replication
open Module (finrank)
open scoped Classical

variable {K E V I J W M F R : Type} [Field K] {m n p q k c r t s L h : ℕ}
variable {U X : Code K E} {Y : Code K I} {Z : Code K J} {C : Finset K}

open Finset
variable {a b z : E → V} {A : I → V → K} {q' : V → W} {T X' Y' : Set V}

variable [Fintype V] [Fintype J]

def grouped (A : I → Word K V) (t : V → Option J) (i : I) (j : J) :=
  ∑ v, if t v = some j then A i v else 0


def prices (p : Word K (Option J)) : Word K J := fun j ↦ p (some j) - p none


/-- Grounding the potential does not change any even row. -/
theorem row (even : Even A) (t : V → Option J) (p : Word K (Option J)) (i : I) :
    A i ⬝ᵥ (p ∘ t) = grouped A t i ⬝ᵥ prices p := by
  symm
  rw [dotProduct]
  simp only [grouped,sum_mul]
  rw [sum_comm]
  have eq (v : V) : (∑ j, (if t v = some j then A i v else 0) * prices p j) =
      A i v * (p (t v) - p none) := by
    cases h : t v with
    | none => simp
    | some j => simp [prices,ite_mul]
  simp_rw [eq,mul_sub]
  rw [sum_sub_distrib,← sum_mul,even i,zero_mul,sub_zero]
  rfl


theorem starMinor (even : Even A) {t : V → Option J} (star : Switch.Star a z t) :
    sMinor (system a z A) (frame (grouped A t)) := by
  let l : J → Option J := fun _ ↦ none
  have model : Switch.Model a z l some t := by
    refine ⟨star.1,star.2.1,⟨fun _ ↦ nofun,?_⟩,?_⟩
    · rintro i j (⟨_,h⟩|⟨h,_⟩)
      · exact Option.some.inj h
      cases h
    intro j
    obtain ⟨e,h⟩ := star.2.2 j
    exact ⟨e,h.symm⟩
  have eq : system l some (collect A t) = frame (grouped A t) := by
    ext x
    constructor
    · rintro ⟨p,rfl⟩
      refine ⟨prices p,?_⟩
      funext y
      rcases y with j|i
      · rfl
      exact (row even t p i).symm.trans (congrFun ((collectRows A t).1 p).symm i)
    rintro ⟨y,rfl⟩
    let p : Option J → K := fun j ↦ j.elim 0 y
    have same : prices p = y := funext fun j ↦ sub_zero _
    refine ⟨p,?_⟩
    funext k
    rcases k with j|i
    · exact congrFun same j
    exact (congrFun ((collectRows A t).1 p) i).trans
      ((row even t p i).trans (by rw [same]; rfl))
  rw [← eq]
  exact contract A a z l some t model

end Sparse

end GroupOptimization.GeneralDeltaIP.Paper.S3
