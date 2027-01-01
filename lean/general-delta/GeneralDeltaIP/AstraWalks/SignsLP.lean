import GeneralDeltaChallenges.AstraWalksBalance
import GeneralDeltaIP.NumberLP.Results

/-! # An LP with one signed potential per root -/

noncomputable section
namespace GroupOptimization.GeneralDeltaIP.AstraWalks.Trails
open GeneralDeltaIP.Flow Finset
open scoped Classical

variable {V I U E : Type} {f : I → Dart V} {g : E → Dart U} {a b q : ℕ}

namespace Balance

open Matrix

abbrev Row (I V : Type) := I ⊕ V ⊕ (V × I) ⊕ (V × I)
abbrev Col (I V : Type) := I ⊕ (V × V)

def unit {A : Type} (i j : A) : ℤ := if i = j then 1 else 0

def slope (f : I → Dart V) (v : V) (e : I) (j : Col I V) :=
  sgn (f e).tail.2 * unit (.inr (v,(f e).tail.1)) j -
  sgn (f e).head.2 * unit (.inr (v,(f e).head.1)) j

def entries (f : I → Dart V) : Row I V → Col I V → ℤ
  | .inl e, j => -unit (.inl e) j
  | .inr (.inl v), j => -unit (.inr (v,v)) j
  | .inr (.inr (.inl (v,e))), j => slope f v e j - 2*unit (.inl e) j
  | .inr (.inr (.inr (v,e))), j => -slope f v e j - 2*unit (.inl e) j

def model (f : I → Dart V) : FiniteLP.Problem (Row I V) (Col I V) where
  A := Matrix.of (entries f)
  b := fun i ↦ match i with | .inr (.inl _) => -1 | _ => 0
  c := fun j ↦ match j with | .inl _ => -1 | _ => 0

theorem small (f : I → Dart V) : (model f).Small 3 := by
  intro i j
  have bound {A : Type} (x y : A) : unit x y = 0 ∨ unit x y = 1 := by unfold unit; split <;> simp
  have s (x : Bool) : sgn x = 1 ∨ sgn x = -1 := by cases x <;> simp [sgn]
  have sl (v : V) (e : I) : -2 ≤ slope f v e j ∧ slope f v e j ≤ 2 := by
    unfold slope
    have a := bound (.inr (v,(f e).tail.1)) j
    have b := bound (.inr (v,(f e).head.1)) j
    rcases s (f e).tail.2 with h|h <;> rcases s (f e).head.2 with k|k <;> rw [h,k] <;> omega
  change (entries f i j).natAbs.size ≤ 3
  apply Nat.size_le.mpr
  rcases i with e|v|⟨v,e⟩|⟨v,e⟩
  · have := bound (.inl e) j; rw [entries]; omega
  · have := bound (.inr (v,v)) j; rw [entries]; omega
  · have := bound (.inl e) j; have := sl v e; rw [entries]; omega
  have := bound (.inl e) j; have := sl v e; rw [entries]; omega

def atEnd (x : V → ℤ) (u : State V) := sgn u.2 * x u.1

structure Price (f : I → Dart V) where
  p : ℤ
  cost : I → ℤ
  height : V → V → ℤ
  pos : 0 < p
  nn : ∀ e, 0 ≤ cost e
  root : ∀ v, 4*p ≤ height v v
  bound : ∀ v e, |atEnd (height v) (f e).tail - atEnd (height v) (f e).head| ≤ cost e

variable [Fintype I] [Fintype V]

def dist (f : I → Dart V) (x : Col I V → ℤ) (v : V) (e : I) :=
  atEnd (fun w ↦ x (.inr (v,w))) (f e).tail - atEnd (fun w ↦ x (.inr (v,w))) (f e).head

theorem eval (f : I → Dart V) (x : Col I V → ℤ) (i : Row I V) :
    ((model f).A *ᵥ x) i = match i with
      | .inl e => -x (.inl e)
      | .inr (.inl v) => -x (.inr (v,v))
      | .inr (.inr (.inl (v,e))) => dist f x v e - 2*x (.inl e)
      | .inr (.inr (.inr (v,e))) => -dist f x v e - 2*x (.inl e) := by
  rcases i with e|v|⟨v,e⟩|⟨v,e⟩ <;>
    simp [model,entries,mulVec,dotProduct,unit,slope,dist,atEnd,sub_mul,
      sum_sub_distrib]

theorem primal_iff (f : I → Dart V) (x : Col I V → ℤ) (p : ℤ) :
    (model f).A *ᵥ x ≤ p • (model f).b ↔
    (∀ e, 0 ≤ x (.inl e)) ∧ (∀ v, p ≤ x (.inr (v,v))) ∧
    ∀ v e, |dist f x v e| ≤ 2*x (.inl e) := by
  have view (i : Row I V) := eval f x i
  constructor
  · intro h
    refine ⟨fun e ↦ ?_,fun v ↦ ?_,fun v e ↦ ?_⟩
    · have a := h (.inl e)
      rw [view] at a
      simpa [model] using a
    · have a := h (.inr (.inl v))
      rw [view] at a
      simpa [model] using a
    have a := h (.inr (.inr (.inl (v,e))))
    have b := h (.inr (.inr (.inr (v,e))))
    rw [view] at a b
    simp [model] at a b
    rw [abs_le]; omega
  rintro ⟨a,b,c⟩ i
  rw [view]
  rcases i with e|v|⟨v,e⟩|⟨v,e⟩
  · simpa [model] using a e
  · simpa [model] using b v
  · have := abs_le.mp (c v e); simp [model]; omega
  have := abs_le.mp (c v e); simp [model]; omega

end Balance
end GroupOptimization.GeneralDeltaIP.AstraWalks.Trails
