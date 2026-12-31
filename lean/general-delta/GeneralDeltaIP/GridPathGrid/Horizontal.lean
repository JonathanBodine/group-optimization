import GeneralDeltaIP.GridPathGrid.Potential
import GeneralDeltaIP.GridResponse.Results

/-! # Horizontal grid readings from two adjacent prefixes -/

namespace GroupOptimization.GeneralDeltaIP.Grid.PathGrid

open Function Binary Relations Mark Finset
open scoped Classical

variable {n : ℕ} {E : Type} [Fintype E] {V : Space E} {g : Vertex n → E}
    {w : E → Bits E}

theorem pair_sum (y : Bits (Vertex n)) (i : Fin n) (j : Fin (n+1)) :
    (∑ a : Vertex n, y a * (if a.2 ≤ j ∧ (a.1 = i.castSucc ∨ a.1 = i.succ) then 1 else 0)) =
      potential y (i.castSucc,j) + potential y (i.succ,j) := by
  rw [Fintype.sum_prod_type]
  have ne : i.castSucc ≠ i.succ := (show i.castSucc < i.succ from Nat.lt_succ_self _).ne
  have inner (a : Fin (n+1)) :
      (∑ b : Fin (n+1), y (a,b) * (if b ≤ j ∧ (a = i.castSucc ∨ a = i.succ) then 1 else 0)) =
      (if a = i.castSucc then potential y (a,j) else 0) +
      (if a = i.succ then potential y (a,j) else 0) := by
    by_cases first : a = i.castSucc
    · simp [potential,first,ne,mul_ite]
    by_cases last : a = i.succ
    · simp [potential,last,ne.symm,mul_ite]
    simp [first,last]
  simp only [inner,sum_add_distrib,sum_ite_eq',mem_univ,ite_true]

theorem horizontal (inj : Injective g) (basis : IsBasis V (Set.range g))
    (axes : Axes V (Set.range g) w) (i : Fin n) (j : Fin (n+1)) (e : E)
    (reading : ∀ a : Vertex n, w (g a) e =
      if a.2 ≤ j ∧ (a.1 = i.castSucc ∨ a.1 = i.succ) then 1 else 0)
    (x : Bits E) (hx : x ∈ V) :
    x e = potential (x ∘ g) (i.castSucc,j) + potential (x ∘ g) (i.succ,j) := by
  have all (B : Set E) (eq : B = Set.range g) : B.toFinset = univ.image g := by
    ext a
    simp [eq]
  have val := congrFun (basis.expand axes hx) e
  rw [all _ rfl,sum_image inj.injOn,Finset.sum_apply] at val
  simp only [Pi.smul_apply,smul_eq_mul,reading] at val
  exact val.trans (pair_sum (x ∘ g) i j)

end GroupOptimization.GeneralDeltaIP.Grid.PathGrid
