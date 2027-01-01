import GeneralDeltaChallenges.Paper1
import GeneralDeltaIP.Pivot.Program
import GeneralDeltaIP.Cap.Duality
import GroupOptimization.GroupConstrainedIP.Lemmas.Certificates.Call

/-! # Problem 1.4 in equation form

Use the integer pivot construction without any absolute minor promise. Its
entry bounds are unnecessary here. A common denominator scales both the
equations and their right side, preserving the normalized minor cap.
-/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Paper.S1

open Polyhedra IP Matrix GroupSFM GroupSFM.Machine GroupConstrainedIP Certificates

open Binary

structure Ready (D g : ℕ) (J : Center.Data) : Prop where
  full : LinearIndependent ℚ (overQ J.sys.T).row
  cap : Cap.AtMost (Cap.rowSpace J.sys.T) D
  small : J.L.m ≤ g

namespace Box

variable {D g : ℕ} (I : Box)

/-- The raw bound is a proof parameter. No loop in the conversion uses it. -/
def bound := Finset.univ.sup fun f : Fin I.r → Fin I.N ↦ (I.A.submatrix f id).det.natAbs

def dummy : GeneralDeltaIP.Instance := ⟨I.N, I.r, I.A, 0, 0⟩

variable {I}

theorem promise (h : I.Promised D g) : I.dummy.Promised I.bound := by
  refine ⟨?_, fun f ↦ Finset.le_sup (f := fun f : Fin I.r → Fin I.N ↦
    (I.A.submatrix f id).det.natAbs) (Finset.mem_univ f)⟩
  change (overQ I.A).rank = I.r
  rw [rank_eq_finrank_span_cols, finrank_span_eq_card h.1, Fintype.card_fin]

variable (h : I.Promised D g)

def H : Mat ℤ (I.N - I.r) I.N := Pivot.equations (promise h)

theorem present : Cap.Presents (H h) (dual I.space) := by
  rw [space, Cap.dual_rowSpace]
  exact Pivot.presentation (promise h)

def T : Mat ℤ (I.N - I.r) I.N := (factor I.a : ℤ) • H h

theorem overT : overQ (T h) = (factor I.a : ℚ) • overQ (H h) := by
  ext i j
  simp [T, overQ]

theorem scaled : Cap.Presents (T h) (dual I.space) := by
  let s := (factor I.a : ℚ)
  have ne : s ≠ 0 := (posQ I.a).ne'
  have hi : LinearIndependent ℚ (overQ (T h)).row := by
    rw [overT]
    exact (present h).1.units_smul (fun _ ↦ Units.mk0 s ne)
  refine ⟨hi, Submodule.eq_of_le_of_finrank_le ?_ ?_⟩
  · rw [← (present h).2]
    change Submodule.span ℚ (Set.range (overQ (T h)).row) ≤ _
    rw [overT, Submodule.span_le, Set.range_subset_iff]
    intro i
    exact Submodule.smul_mem _ s (Submodule.subset_span (show (overQ (H h)).row i ∈ Set.range (overQ (H h)).row from ⟨i,rfl⟩))
  rw [(present h).dim, (show Cap.Presents (T h) (Cap.rowSpace (T h)) from ⟨hi,rfl⟩).dim]

def data : Center.Data :=
  ⟨I.N - I.r, I.N, I.L, ⟨T h, H h *ᵥ clearVec I.a, I.lower, I.upper⟩, whole (-I.c)⟩

theorem ready : Ready D g (data h) := by
  refine ⟨(scaled h).1, ?_, h.2.2⟩
  change Cap.AtMost (Cap.rowSpace (T h)) D
  rw [(scaled h).2, Cap.atMost_dual_iff]
  exact h.2.1

theorem member (x : Vec ℚ I.N) : x ∈ I.space ↔ overQ (T h) *ᵥ x = 0 := by
  have e := congrArg Binary.dual (scaled h).2
  rw [dual_dual, Cap.dual_rowSpace] at e
  rw [← e]
  exact Iff.rfl

theorem cast_mul {p n : ℕ} (A : Mat ℤ p n) (x : Vec ℤ n) :
    overQ A *ᵥ intVec ℚ x = intVec ℚ (A *ᵥ x) :=
  funext fun i ↦ ((Int.castRingHom ℚ).map_mulVec A x i).symm

theorem shifted (x : Vec ℤ I.N) : intVec ℚ x - I.a.val ∈ I.space ↔
    T h *ᵥ x = H h *ᵥ clearVec I.a := by
  rw [member h, mulVec_sub, sub_eq_zero, cast_mul, overT, smul_mulVec,
    ← mulVec_smul, ← cleared, cast_mul]
  simp [funext_iff, intVec]

theorem feasible (x : Vec ℤ I.N) : (data h).problem.Feasible x ↔ I.Feasible x := by
  rw [Feasible, shifted h, ← and_assoc]
  exact Iff.rfl

theorem direction (d : Vec ℤ I.N) :
    ((data h).sys.Recession d ∧ evaluate I.L.γ d = 0) ↔ I.Direction d := by
  rw [Direction, member h, cast_mul, ← and_assoc]
  have e : intVec ℚ (T h *ᵥ d) = 0 ↔ T h *ᵥ d = 0 := by simp [intVec, funext_iff]
  rw [e]
  exact Iff.rfl

theorem cost (x : Vec ℤ I.N) :
    evaluate (data h).c.val x = -((I.c ⬝ᵥ x : ℤ) : ℚ) := by
  simp [data, evaluate, whole_val, intVec, dotProduct, mul_comm, Finset.sum_neg_distrib]
  rfl

theorem correct (z : Answer I.N) (hz : (data h).problem.Correct z) : I.Correct z := by
  cases z with
  | infeasible => exact fun y hy ↦ hz _ ((feasible h y).mpr hy)
  | optimal x =>
    refine ⟨(feasible h x).mp hz.1, fun y hy ↦ ?_⟩
    have e : evaluate (data h).c.val x ≤ evaluate (data h).c.val y :=
      hz.2 y ((feasible h y).mpr hy)
    simpa only [cost, neg_le_neg_iff, Int.cast_le] using e
  | unbounded x d =>
    have e : evaluate (data h).c.val d < 0 := hz.2.2
    rw [cost, neg_lt_zero, Int.cast_pos] at e
    exact ⟨(feasible h x).mp hz.1, (direction h d).mp hz.2.1,
      fun he ↦ by rw [he, dotProduct_zero] at e; exact lt_irrefl _ e, e⟩

end Box

end GroupOptimization.GeneralDeltaIP.Paper.S1
