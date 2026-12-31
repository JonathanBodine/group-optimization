import GeneralDeltaIP.OrientedDirection.Results

/-! # An observed switch determines the starting value -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Oriented

open Finset Function Filter
open scoped Classical

open Relations Border Timed Sample Roles GroupOptimization.GeneralDeltaIP.Alignment
open GroupOptimization.GeneralDeltaIP.Cross

variable {I J K X Y R C S T V W : Type} {a b k m n r s t h d l : ℕ}

theorem braced : Braced := by
  intro X h k A P obs i c b d br
  have start : ∀ᶠ x in A.G.one, early (A.world x) d (track (A.world x) (i.idx x))
      (c.idx x) = seen P i c b := by
    apply (marginal A.G b).2.mpr
    filter_upwards [matchTracks i b, br,watch obs b i c false] with z hs cross rd
    rw [← hs.1, ← hs.2.1]
    exact ((cutLaw _ _ _ _ _).1.mpr (cross false).1).symm.trans rd.1
  refine ⟨?_,start⟩
  obtain ⟨z,hs,cross,r,e⟩ := ((matchTracks i b).and
    (br.and ((watch obs b i c false).and ((marginal A.G b).1.mp start)))).exists
  have late := (cutLaw (A.world z.1) d (i.idx z.2) (c.idx z.1) false).2.mpr
    (by rw [← hs.2.1]; exact (cross false).2)
  have rv : val (A.world z.2) (i.idx z.2) false (c.idx z.1) = seen P i c (!b) := r.2
  rw [← hs.1] at rv
  rw [rv,← hs.2.1,e] at late
  cases b
  · exact Ne.symm late
  exact late

end GroupOptimization.GeneralDeltaIP.Oriented
