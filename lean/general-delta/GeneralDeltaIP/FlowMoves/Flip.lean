import GeneralDeltaChallenges.FlowMoves
import GeneralDeltaIP.FlowCone.Linear

/-! # Residual darts for binary circulations -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Flow.Cone.Moves

open Finset Matrix
open scoped Classical

variable {n m : ℕ} (f : Fin m → Dart (Fin n)) (c x z : Fin m → ℤ)

def reverse {V : Type} (e : Dart V) : Dart V := ⟨e.head,e.tail,e.diff.symm⟩

def orient (i : Fin m) := if x i = 0 then f i else reverse (f i)

def price (i : Fin m) := if x i = 0 then c i else -c i

def toggle (i : Fin m) := if x i = 0 then z i else 1 - z i

def good := bits x ∧ flux f x = 0

theorem change (i : Fin m) (v : Fin n) :
    Values (orient f x) i v = if x i = 0 then Values f i v else -Values f i v := by
  by_cases h : x i = 0 <;> simp [Values,orient,reverse,Dart.val,h]

theorem toggle_twice : toggle x (toggle x z) = z := by
  ext i
  by_cases h : x i = 0 <;> simp [toggle,h]

theorem toggle_bits (hz : bits z) : bits (toggle x z) := by
  intro i
  rcases hz i with h | h <;> by_cases hx : x i = 0 <;> simp [toggle,hx,h]

theorem cost_add (hx : bits x) : c ⬝ᵥ toggle x z = c ⬝ᵥ x + price c x ⬝ᵥ z := by
  unfold dotProduct
  rw [← sum_add_distrib]
  refine sum_congr rfl fun i _ ↦ ?_
  rcases hx i with h | h <;> simp [price,toggle,h]
  ring

theorem flux_add (hx : bits x) : flux f (toggle x z) = flux f x + flux (orient f x) z := by
  ext v
  simp only [Pi.add_apply,flux_apply,← sum_add_distrib]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [change]
  rcases hx i with h | h <;> simp [toggle,h]
  ring

structure Progress (y : Fin m → ℤ) : Prop where
  feasible : good f y
  decrease : c ⬝ᵥ y ≤ c ⬝ᵥ x
  gap : ∀ w, good f w → c ⬝ᵥ x - c ⬝ᵥ w ≤ m * (c ⬝ᵥ x - c ⬝ᵥ y)

theorem progress (hx : good f x) (hz : Improves (orient f x) (price c x) z) :
    Progress f c x (toggle x z) := by
  obtain ⟨bx,hx⟩ := hx
  obtain ⟨bz,hz,hc,dec⟩ := hz
  refine ⟨⟨toggle_bits x z bz, by rw [flux_add _ _ _ bx,hx,hz,add_zero]⟩,?_,?_⟩
  · rw [cost_add _ _ _ bx]
    omega
  intro y hy
  have hf := flux_add f x (toggle x y) bx
  rw [toggle_twice,hx,hy.2,zero_add] at hf
  have hm := dec _ (toggle_bits x y hy.1) hf.symm
  have he := cost_add c x (toggle x y) bx
  rw [toggle_twice] at he
  rw [cost_add _ _ _ bx,he]
  linarith

end GroupOptimization.GeneralDeltaIP.Flow.Cone.Moves
