import TrimodularIP.Timing.BlockCode

/-!
Selection and inversion of the block in Step 1 of Proposition 2.3.
The greedy row argument follows Paper II's RankOrderMinorsRestriction.
-/

noncomputable section

namespace GroupOptimization.TrimodularIP.Short.Basis

open Matrix Finset Polyhedra IP GroupConstrainedIP GroupSFM GroupSFM.Machine PrimeBasis
open scoped Classical

variable {Ω : Type*} {E : Env Ω} {n : Ω → ℕ} {p : Ω → ℤ}
    {B R : ∀ u, Mat ℤ (n u) (n u)}

/-- Compute the integer matrix by an exact rational product. The identity in
`basisChange_Q` proves integrality of each returned entry. -/
theorem changeCode (hs : ∀ u, E.oracle u = silent)
    (ha : SP E (fun u ↦ .mat (overQ (B u)))) (hn : ∀ u, (B u).det ≠ 0)
    (hm : ∀ u, |(B u).det| ≤ 3) :
    ISP E (fun u ↦ .mat (overQ (basisChange (B u) (hm u) (hn u)))) := by
  have hb (u) : (overQ (B u)).det ≠ 0 := by
    rw [← Lattice.Inverse.detCast]
    exact Int.cast_ne_zero.mpr (hn u)
  refine (targetCode hs ha hn hm).share hs fun D l ht ↦ ?_
  have hi := (ha.invertQ hb).pull l
  have hc : SP D (fun u ↦ .mat ((overQ (B u))⁻¹ * overQ (target (B u) (hm u) (hn u)))) :=
    hi.len.vec fun _ f hj ↦ (hi.len.pull f).vector fun _ g hk ↦
      (((hi.pull f).line hj).pull g).dot ((ht.pull (g.trans f)).matrixColumn hk)
  exact (hc.congr fun _ ↦ congrArg Value.mat (basisChange_Q _ _).symm).integer (l.silent hs)

section
variable {m n : ℕ} {A : Mat ℤ m n}

/-- The row order computed by the verified greedy basis subroutine from Paper II. -/
def block (A : Mat ℤ m n) (hr : (overQ A).rank = n) :=
  A.submatrix (Greedy.order (overQ A) ∅ hr) id

theorem block_det (hr : (overQ A).rank = n) : (block A hr).det ≠ 0 := by
  rw [← Int.cast_ne_zero (α := ℚ),Lattice.Inverse.detCast,← isUnit_iff_ne_zero,
    ← Matrix.isUnit_iff_isUnit_det,← Matrix.linearIndependent_row_iff_isUnit]
  exact (Greedy.order_spec _ _ hr).2

theorem block_bound (hr : (overQ A).rank = n) (h : RankMinors A 3) :
    |(block A hr).det| ≤ 3 :=
  minors_of_rank h hr _

def transformation (A : Mat ℤ m n) (hr : (overQ A).rank = n) (h : RankMinors A 3) :=
  basisChange (block A hr) (block_bound hr h) (block_det hr)

end

theorem transformationCode {m : Ω → ℕ} {A : ∀ u, Mat ℤ (m u) (n u)}
    (hs : ∀ u, E.oracle u = silent)
    (ha : SP E (fun u ↦ .integerMatrix (A u)))
    (hr : ∀ u, (overQ (A u)).rank = n u) (h : ∀ u, RankMinors (A u) 3) :
    ISP E (fun u ↦ .integerMatrix (transformation (A u) (hr u) (h u))) := by
  have hA : SP E (fun u ↦ .mat (overQ (A u))) := ha
  have hf := hA.greedyOrder hA.len.empty hr
  exact changeCode (B := fun u ↦ block (A u) (hr u)) hs (hA.pickRows hf)
    (fun u ↦ block_det (hr u)) (fun u ↦ block_bound (hr u) (h u))

end GroupOptimization.TrimodularIP.Short.Basis
