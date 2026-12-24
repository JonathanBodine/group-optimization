import TrimodularIP.Reduction.Proximity
import GroupOptimization.GroupConstrainedIP.Lemmas.StrictModularityAndProximity

/-!
# The one-element group specialization of Paper II, Lemma 11.2
-/

noncomputable section

namespace GroupOptimization.TrimodularIP.Short

open Matrix Circuits Finset Polyhedra IP GroupConstrainedIP GroupSFM
open scoped Classical

variable {m n : ℕ}

/-- The same one-element labelling as in the rank reduction. -/
abbrev trivialLabels (n : ℕ) : Labelling.{0} n :=
  ⟨1,Unit,inferInstance,
    ⟨fun _ ↦ (),fun _ ↦ 0,fun _ ↦ Subsingleton.elim _ _,fun _ ↦ Subsingleton.elim _ _⟩,
    0,()⟩

def integers (w : Vec ℤ n) : Fractions n := ⟨w,fun _ ↦ 1,fun _ ↦ by decide⟩

theorem neg_val (w : Vec ℤ n) : (integers (-w)).val = -intVec ℚ w := by
  ext j
  simp [integers,Fractions.val,intVec]

abbrev request (M : Mat ℤ m n) (b : Vec ℤ m) (w : Vec ℤ n) : StrictIP.Data :=
  ⟨m,n,trivialLabels n,M,b,integers (-w)⟩

variable {M : Mat ℤ m n} {b : Vec ℤ m} {w w₀ : Vec ℤ n} {v : Fractions n}

theorem request_feasible {x : Vec ℤ n} :
    (request M b w).problem.Feasible x ↔ M *ᵥ x ≤ b := by
  refine ⟨fun h ↦ h.1,fun h ↦ ⟨h,?_,?_,?_⟩⟩
  · simp [request,StrictIP.Data.problem,Inequalities.plain]
  · simp [request,StrictIP.Data.problem,Inequalities.plain,Within]
  · exact Subsingleton.elim _ _

theorem eval_neg (w x : Vec ℤ n) :
    evaluate (-intVec ℚ w) x = - ((w ⬝ᵥ x : ℤ):ℚ) := by
  rw [evaluate_eq_dot,neg_dotProduct]
  simp [intVec,dotProduct]

theorem from_working
    (hv : WorkingVertex (request M b w) 3 (-intVec ℚ w₀) v) :
    Proximity M b w₀ v.val := by
  refine ⟨hv.1.1,?_⟩
  rintro ⟨x,hx⟩
  obtain ⟨z,hz,ho,hd⟩ := hv.2.2 ⟨x,request_feasible.mpr hx⟩
  refine ⟨z,⟨request_feasible.mp hz,fun y hy ↦ ?_⟩,fun i ↦ ?_⟩
  · have he := ho y (request_feasible.mpr hy)
    change evaluate (-intVec ℚ w₀) z ≤ evaluate (-intVec ℚ w₀) y at he
    rw [eval_neg,eval_neg,neg_le_neg_iff] at he
    exact_mod_cast he
  · have he := hd i
    change |(overQ M *ᵥ (intVec ℚ z - v.val)) i| ≤ (((n + 1 - 1)*3:ℕ):ℚ) at he
    simpa [mul_comm] using he

/-- LP certificate for reporting infeasibility before constructing the box. -/
theorem no_integer (h : ∀ y, ¬ realMat M *ᵥ y ≤ intVec ℝ b) :
    ∀ x, ¬ M *ᵥ x ≤ b := by
  intro x hx
  apply h (realVec x)
  rw [← realVec_mulVec]
  intro i
  change ((M *ᵥ x) i:ℝ) ≤ (b i:ℝ)
  exact_mod_cast hx i

/-- The integral direction applies to the original right-hand side.
Adapted from Paper II, GroupConstrainedIP/Dilation.lean lines 528–554. -/
theorem integral_improvement {A : Mat ℤ m n} {c : Vec ℚ n} {x : Vec ℝ n} {d : Vec ℤ n}
    (hx : Certificates.region A b x)
    (h : LinearReply.Improving (Certificates.region A b) (LP.toReal c) (intVec ℝ d)) :
    A *ᵥ d ≤ 0 ∧ evaluate c d < 0 := by
  constructor
  · intro i
    let m := (intVec ℝ b) i - (Circuits.realMat A *ᵥ x) i
    have hm : 0 ≤ m := sub_nonneg.mpr (hx i)
    have hi := h.2 x hx (m+1) (by linarith)
    unfold Certificates.region at hi
    have he : Circuits.realMat A *ᵥ intVec ℝ d = intVec ℝ (A *ᵥ d) :=
      funext fun j ↦ ((Int.castRingHom ℝ).map_mulVec A d j).symm
    rw [mulVec_add,mulVec_smul,he] at hi
    specialize hi i
    change (Circuits.realMat A *ᵥ x) i + (m+1) * ((A *ᵥ d) i : ℝ) ≤ (intVec ℝ b) i at hi
    change (A *ᵥ d) i ≤ 0
    by_contra! hn
    have hd : (1 : ℝ) ≤ (A *ᵥ d) i := by exact_mod_cast (show 1 ≤ (A *ᵥ d) i by omega)
    have hh := mul_le_mul_of_nonneg_left hd (show 0 ≤ m+1 by linarith)
    unfold m at *
    linarith
  · have hi : LP.toReal c ⬝ᵥ LP.toReal (intVec ℚ d) < 0 := by
      rw [LP.cast_int]
      exact h.1
    rw [LP.cast_dot,← Rat.cast_zero,Rat.cast_lt] at hi
    rw [evaluate_eq_dot]
    exact hi

end GroupOptimization.TrimodularIP.Short
