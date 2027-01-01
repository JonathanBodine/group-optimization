import GeneralDeltaChallenges.GridReduction

/-! # Theorem 7.12. The grid minor theorem over finite fields

A representation is the row space of a matrix whose coordinates are
the elements. A minor consists of deletions and contractions, followed
by a relabeling. We exhibit the full oriented incidence row space of
the grid, up to multiplying each surviving column by a nonzero scalar.
The side length is measured in unit squares as in Grid.Edge.
-/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Astra.Regular.FiniteGrid

open Binary
open Grid (Edge Vertex)

variable (K : Type) [Field K] {E F : Type}

def difference (n : ℕ) : (Vertex n → K) →ₗ[K] (Edge n → K) where
  toFun x := Sum.elim
    (fun e ↦ x (e.1.castSucc,e.2) - x (e.1.succ,e.2))
    (fun e ↦ x (e.1,e.2.castSucc) - x (e.1,e.2.succ))
  map_add' _ _ := by funext e; cases e <;> simp <;> abel
  map_smul' _ _ := by funext e; cases e <;> simp [mul_sub]

def gradient (n : ℕ) := LinearMap.range (difference K n)


variable {K}

def diagonal (a : E → Kˣ) : (E → K) →ₗ[K] (E → K) where
  toFun x i := a i * x i
  map_add' x y := by ext i; simp [mul_add]
  map_smul' c x := by ext i; simp [mul_left_comm]

def scale (a : E → Kˣ) (U : Submodule K (E → K)) := U.map (diagonal a)

def ScaledMinor (U : Submodule K (E → K)) (V : Submodule K (F → K)) :=
  ∃ a, HasMinor U (scale a V)

def GridMinor : Prop :=
  ∀ (K : Type) [Field K] [Finite K] (m : ℕ), 1 ≤ m → ∃ w : ℕ,
    ∀ {E : Type} [Fintype E] (U : Submodule K (E → K)),
      w ≤ branchWidth U → ScaledMinor U (gradient K m)

end GroupOptimization.GeneralDeltaIP.Astra.Regular.FiniteGrid
