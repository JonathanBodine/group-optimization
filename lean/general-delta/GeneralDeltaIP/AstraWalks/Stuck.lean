import GeneralDeltaIP.AstraWalks.Theta
import GeneralDeltaIP.AstraWalks.AvoidZeros

/-! # An independent varying direction forces a fixed object matrix -/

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

variable [Fintype P] {W : Submodule K (P → K)} {x₀ y₀ z₀ w₀ : P → K}

theorem Motion.stuck [Algebra ℂ K] {d : Derivation ℂ K K}
    (m : Motion d M N Y x₀ y₀ z₀ w₀) (h : basisChange M N Y u θ)
    (l : objFree M Y u) (ind : Independent (localSpace M Y u) x₀ y₀) :
    θ.map d = 0 := by
  have planeEq := wedgePlane _ _ _ _ _ _ one_ne_zero (wedge_rule m.skew m.eq)
    (ind.mono (show space Y ≤ localSpace M Y u from le_sup_left))
  exact change_zero h d m.small
    (fun i ↦ Submodule.mem_sup_left (m.first i))
    (fun i ↦ Submodule.mem_sup_right (m.second i))
    ((Independent.extend l ind).mono (sup_le le_sup_left
      (sup_le le_sup_right (by rw [planeEq]; exact le_sup_right))))

def measure (x y u v : P → K) := (x ⬝ᵥ u) * (y ⬝ᵥ v) - (y ⬝ᵥ u) * (x ⬝ᵥ v)

theorem measure_independent (a : Kills W z₀) (b : Kills W w₀)
    (nz : measure x₀ y₀ z₀ w₀ ≠ 0) :
    Independent W x₀ y₀ := by
  intro r s m
  have p := a _ m
  have q := b _ m
  simp only [add_dotProduct,smul_dotProduct,smul_eq_mul] at p q
  unfold measure at nz
  constructor
  · apply mul_right_cancel₀ nz
    linear_combination (y₀ ⬝ᵥ w₀) * p - (y₀ ⬝ᵥ z₀) * q
  apply mul_right_cancel₀ nz
  linear_combination (x₀ ⬝ᵥ z₀)*q - (x₀ ⬝ᵥ w₀)*p

theorem measure_bilinear {E : Type} [AddCommGroup E] [Module K E] (X Y : E → (P → K))
    (a : ∀ i j (t : K), X (i+t • j) = X i + t • X j)
    (b : ∀ i j (t : K), Y (i+t • j) = Y i + t • Y j)
    (u v : P → K) : bilinearAt (fun i j ↦ measure (X i) (Y j) u v) := by
  constructor
  · intro j i k t
    simp only [measure,a,add_dotProduct,smul_dotProduct,smul_eq_mul]
    ring
  intro i j k t
  simp only [measure,b,add_dotProduct,smul_dotProduct,smul_eq_mul]
  ring

end GroupOptimization.GeneralDeltaIP.AstraWalks.Ports