import GroupOptimization.LP.Vertex
import GroupOptimization.LP.Charge

/-!
# Certificates for maximizing over a rational polyhedron

A sparse Farkas certificate is useful but not required by the manuscript.
The certificate relations here use exact rational inequalities. We derive
their meaning for the real polyhedron in every dimension.
-/

namespace GroupOptimization.LP

open Matrix Circuits Polyhedra

variable {m n : ℕ}

/-- The first coordinate is a status tag. On tag 0 the multiplier is
a Farkas certificate. On tag 1 the primal point, multiplier and common
value give optimality. On tag 2 the point and direction give a ray. -/
structure Answer (m n : ℕ) where
  tag : ℕ
  y : Vec ℚ m
  x : Vec ℚ n
  value : ℚ
  ray : Vec ℚ n

/-- The actual register data, with an unambiguous output layout. -/
def Answer.encode (r : Answer m n) : GroupSFM.Machine.Value :=
  .pair (.idx r.tag) (.pair (.rats r.y) (.pair (.rats r.x)
    (.pair (.rat r.value) (.rats r.ray))))

def Valid (M : Mat ℚ m n) (b : Vec ℚ m) (c : Vec ℚ n) (r : Answer m n) : Prop :=
  (r.tag = 0 ∧ 0 ≤ r.y ∧ Mᵀ *ᵥ r.y = 0 ∧ b ⬝ᵥ r.y < 0) ∨
  (r.tag = 1 ∧ M *ᵥ r.x ≤ b ∧ 0 ≤ r.y ∧ Mᵀ *ᵥ r.y = c ∧
    c ⬝ᵥ r.x = r.value ∧ b ⬝ᵥ r.y = r.value) ∨
  (r.tag = 2 ∧ M *ᵥ r.x ≤ b ∧ M *ᵥ r.ray ≤ 0 ∧ 0 < c ⬝ᵥ r.ray)

noncomputable abbrev toReal {n : ℕ} := @ratVec n ℝ _ _

variable {A : Mat ℤ m n} {b : Vec ℚ m} {c : Vec ℚ n} {x : Vec ℚ n} {y : Vec ℚ m}

theorem cast_dot (u v : Vec ℚ n) : toReal u ⬝ᵥ toReal v = ((u ⬝ᵥ v : ℚ) : ℝ) := by
  simp [dotProduct, toReal, ratVec]

theorem cast_int (v : Vec ℤ n) : toReal (intVec ℚ v) = realVec v := by
  ext; simp [toReal, ratVec, intVec]

theorem cast_mul (A : Mat ℤ m n) (v : Vec ℚ n) :
    realMat A *ᵥ toReal v = toReal (rational A *ᵥ v) := by
  ext; simp [realMat, rational, mulVec, dotProduct, toReal, ratVec]

@[simp] theorem real_zero : toReal (0 : Vec ℚ n) = 0 := by ext; simp [toReal, ratVec]

theorem cast_le {v w : Vec ℚ n} : toReal v ≤ toReal w ↔ v ≤ w :=
  forall_congr' fun _ ↦ Rat.cast_le

theorem real_feasible (h : rational A *ᵥ x ≤ b) : toReal x ∈ poly A (toReal b) := by
  change realMat A *ᵥ toReal x ≤ _
  rwa [cast_mul, cast_le]

theorem real_direction (h : rational A *ᵥ x ≤ 0) : realMat A *ᵥ toReal x ≤ 0 := by
  rw [cast_mul, ← real_zero, cast_le]
  exact h

/-- An arbitrary real feasible point is bounded by every rational dual
feasible price. -/
theorem dual_bound (hy : 0 ≤ y) (he : (rational A)ᵀ *ᵥ y = c)
    {z : Vec ℝ n} (hz : z ∈ poly A (toReal b)) : toReal c ⬝ᵥ z ≤ ((b ⬝ᵥ y : ℚ) : ℝ) := by
  have hd : 0 ≤ toReal y := by rw [← real_zero, cast_le]; exact hy
  have h : (realMat A)ᵀ *ᵥ toReal y = toReal c :=
    (cast_mul Aᵀ y).trans (congrArg toReal he)
  rw [← h, mulVec_transpose, ← dotProduct_mulVec, ← cast_dot, dotProduct_comm (toReal b)]
  exact dotProduct_le_dotProduct_of_nonneg_left hz hd

theorem farkas (hy : 0 ≤ y) (he : (rational A)ᵀ *ᵥ y = 0)
    (h : b ⬝ᵥ y < 0) {z : Vec ℝ n} (hz : z ∈ poly A (toReal b)) : False := by
  have hh := dual_bound hy he hz
  rw [real_zero, zero_dotProduct, Rat.cast_nonneg] at hh
  exact h.not_ge hh

theorem optimal {v : ℚ}
    (hy : 0 ≤ y) (he : (rational A)ᵀ *ᵥ y = c) (hc : c ⬝ᵥ x = v) (hb : b ⬝ᵥ y = v)
    {z : Vec ℝ n} (hz : z ∈ poly A (toReal b)) : toReal c ⬝ᵥ z ≤ toReal c ⬝ᵥ toReal x := by
  rw [cast_dot, hc, ← hb]
  exact dual_bound hy he hz

end GroupOptimization.LP
