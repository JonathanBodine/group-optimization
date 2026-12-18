import GroupOptimization.RAM.Interpolate
import GroupOptimization.RAM.Eliminate
import GroupOptimization.LP.Product

/-!
# Strongly polynomial signed determinants

The Lagrange factors use a guarded exact division by a difference
of distinct shifts. No invertibility or rank promise is needed.
-/

namespace GroupOptimization.GroupSFM.Machine.Run

open Elimination

variable {Ω : Type*} {E : Env Ω} {n : Ω → ℕ}
  {A : ∀ u, Matrix (Fin (n u)) (Fin (n u)) ℚ}
  {k l : ∀ u, Fin (n u + 1)}

theorem sampleMass (hA : SP E (fun u ↦ .mat (A u))) :
    SP E (fun u ↦ .rat (mass (A u))) := by
  refine hA.len.sumQ fun D s hj ↦ (hA.len.pull s).sumQ fun F t hi ↦ ?_
  exact (((hA.pull (t.trans s)).line hi).entry (hj.pull t)).absQ

theorem sampleValue (hm : SP E (fun u ↦ .rat (mass (A u))))
    (hk : SP E (fun u ↦ .idx (k u).val)) :
    SP E (fun u ↦ .rat (sample (A u) (k u))) :=
  (hm.addQ (oneQ E)).addQ hk.castQ

theorem sampleMatrix (hA : SP E (fun u ↦ .mat (A u)))
    (ht : SP E (fun u ↦ .rat (sample (A u) (k u)))) :
    SP E (fun u ↦ .mat (shift (A u) (k u))) := by
  refine hA.len.vec fun D s hi ↦ (hA.len.pull s).vector fun F t hj ↦ ?_
  have hz := ((hi.pull t).eqFin hj).iteQ (ht.pull (t.trans s)) (zeroQ F)
  exact (hz.addQ ((((hA.pull s).line hi).pull t).entry hj)).congr fun _ ↦ by
    simp [shift, Matrix.scalar_apply, Matrix.diagonal_apply]

theorem sampleRatio (hm : SP E (fun u ↦ .rat (mass (A u))))
    (hk : SP E (fun u ↦ .idx (k u).val)) (hl : SP E (fun u ↦ .idx (l u).val)) :
    SP E (fun u ↦ .rat (ratio (A u) (k u) (l u))) := by
  refine (hk.eqFin hl).branchOn ?_ ?_
  · intro D _
    exact (oneQ D).congr fun i ↦ by simp [ratio, i.2]
  · intro D s
    have hx := (hm.sampleValue hk).pull s
    have hy := (hm.sampleValue hl).pull s
    have hd := ((zeroQ D).subQ hy).divQ (hx.subQ hy) fun i ↦
      sub_ne_zero.mpr ((sample_injective _).ne i.2)
    exact hd.congr fun i ↦ by simp [ratio, i.2]

/-- Signed determinant for any rational square matrix, including size zero. -/
theorem determinant (hA : SP E (fun u ↦ .mat (A u))) :
    SP E (fun u ↦ .rat (A u).det) := by
  refine hA.sampleMass.share fun D s hm _ ↦ ?_
  suffices h : SP D (fun u ↦ .rat (∑ k, (shift (A u) k).det * ∏ l, ratio (A u) k l)) from
    h.congr fun u ↦ by rw [det_interpolate (A u)]
  have hn := (hA.len.pull s).add (one D)
  refine hn.sumQ fun F t hk ↦ ?_
  have ht := (hm.pull t).sampleValue hk
  have hs := ((hA.pull (t.trans s)).sampleMatrix ht).eliminate fun _ ↦ shift_regular _ _
  refine hs.fst.mulQ ((hn.pull t).prodQ fun J r hl ↦ ?_)
  exact (hm.pull (r.trans t)).sampleRatio (hk.pull r) hl

end GroupOptimization.GroupSFM.Machine.Run
