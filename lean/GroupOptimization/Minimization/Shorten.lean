module

public import GroupOptimization.Minimization.Insertion

/-!
# Labels and feasibility of anchored potentials

Moving the full layer label to the anchor gives the signed step of a layer.
-/

@[expose] public section

namespace GroupOptimization.GroupSFM.Height

open Finset

variable {V G : Type*} [DecidableEq V] [Fintype V] [AddCommGroup G]
variable {A : List (V × V)} {o : V} {f : Finset V → ℚ} {z : V → ℤ}
variable {g : V → G} {r : G}

/-- The signed label of the potential. -/
def total (g : V → G) : (V → ℤ) →+ G where
  toFun z := ∑ v, z v • g v
  map_zero' := by simp
  map_add' x y := by simp [add_zsmul, sum_add_distrib]

/-- Subtract the label of the whole set at the anchor. -/
def adjusted (o : V) (g : V → G) (v : V) := g v - if v = o then ∑ u, g u else 0

theorem total_indicator (g : V → G) (X : Finset V) :
    total g (ind X) = ∑ v ∈ X, g v := by
  simp [total, ind, ite_smul]

theorem total_layer (o : V) (g : V → G) (X : Finset V) :
    total g (layer o X) = ∑ v ∈ X, adjusted o g v := by
  have he : layer o X = ind X - (fun _ ↦ ind X o) := rfl
  rw [he, map_sub, total_indicator]
  by_cases h : o ∈ X <;> simp [total, adjusted, ind, h, sum_sub_distrib]

structure Feasible (A : List (V × V)) (o : V) (g : V → G) (r : G) (z : V → ℤ) : Prop where
  respects : Respects A z
  anchor : z o = 0
  label : total g z = r

def Nonnegative (A : List (V × V)) (o : V) (f : Finset V → ℚ) : Prop :=
  ∀ X ∈ (domain A).family, 0 ≤ charge o f X

end GroupOptimization.GroupSFM.Height
