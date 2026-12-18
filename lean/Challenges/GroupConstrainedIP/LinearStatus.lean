module

public import Mathlib
public import Challenges.Model
public import Challenges.GroupConstrainedIP.Relaxation

/-!
# The three LP replies and their rational certificates
-/

@[expose] public section

noncomputable section

namespace GroupOptimization

namespace IP

open Polyhedra GroupSFM.Machine Matrix

variable {n : ℕ}

/-- In Corollary E.4, preprocessing returns an LP status. In the unbounded case it
records both the rational ray and its integral, zero-label counterpart. -/
inductive LinearReply (n : ℕ)
  | infeasible
  | optimal (x : Fractions n)
  | unbounded (x ray : Fractions n) (d : Vec ℤ n)

namespace LinearReply

/-- Appendix E.3 and Lemma 11.2. Read the first index before inspecting the payload.
Status 0 means infeasible (unused payload), 1 gives a rational minimizer and 2 gives
a feasible point with both improving directions. -/
def encode : LinearReply n → Value
  | .infeasible => .pair (.idx 0) (.bit false)
  | .optimal x => .pair (.idx 1) (.fractions x)
  | .unbounded x r d =>
    .pair (.idx 2) (.pair (.fractions x) (.pair (.fractions r) (.integerVector d)))

/-- The working cost of Corollaries 2.4 and E.4 is zero for an unbounded relaxation.
In the infeasible case it is immaterial. -/
def workingCost (c : Vec ℚ n) : LinearReply n → Vec ℚ n
  | .optimal _ => c
  | _ => 0

/-- An improving direction for the original unlabelled relaxation in Appendix E.3. -/
def Improving (F : Vec ℝ n → Prop) (c d : Vec ℝ n) : Prop :=
  c ⬝ᵥ d < 0 ∧ ∀ x, F x → ∀ t : ℝ, 0 ≤ t → F (x + t • d)

/-- LP status in Corollary E.4. The relaxation is real and all returned fractions
are displayed in the original coordinates. Appendix E.3 multiplies the ray by the
product of those displayed denominators and by the group order, giving label zero. -/
def Correct {G : Type} [AddCommGroup G] [Fintype G] (F : Vec ℝ n → Prop) (c : Vec ℚ n)
    (γ : Vec G n) : LinearReply n → Prop
  | .infeasible => ∀ x, ¬ F x
  | .optimal x =>
    F (ratVec ℝ x.val) ∧ ∀ y, F y → ratVec ℝ c ⬝ᵥ ratVec ℝ x.val ≤ ratVec ℝ c ⬝ᵥ y
  | .unbounded x r d =>
    F (ratVec ℝ x.val) ∧ Improving F (ratVec ℝ c) (ratVec ℝ r.val) ∧
      (∀ j, (d j : ℚ) = Fintype.card G * (∏ i, (r.den i : ℚ)) * r.val j) ∧
      Improving F (ratVec ℝ c) (intVec ℝ d) ∧ evaluate γ d = 0

end LinearReply

end IP

end GroupOptimization
