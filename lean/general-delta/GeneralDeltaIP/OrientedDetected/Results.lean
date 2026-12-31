import GeneralDeltaChallenges.OrientedRun
import GeneralDeltaIP.OrientedView.Results
import GeneralDeltaIP.OrientedCoordinates.Results

/-! # Different readings force an oriented cut between the samples -/

namespace GroupOptimization.GeneralDeltaIP.Oriented

open Filter Sample Roles
open GroupOptimization.GeneralDeltaIP.Cross

private theorem adjacentPairs {X : Type} (G : Series X) (b : Bool)
    {p r t : X × X → Prop} (h : ∀ᶠ z in view G b, p z)
    (step : ∀ x y z, p (x,y) → p (x,z) → p (y,z) → r (x,y) ∧ t (y,z)) :
    ∀ᶠ z in view G b, r z ∧ t z := by
  apply Eventually.and
  · by_contra bad
    obtain ⟨f,hf⟩ := realize G b (h.and (Ultrafilter.eventually_not.mpr bad)) 3
    have xy := hf 0 1 (by decide)
    exact xy.2 (step _ _ _ xy.1 (hf 0 2 (by decide)).1 (hf 1 2 (by decide)).1).1
  · by_contra bad
    obtain ⟨f,hf⟩ := realize G b (h.and (Ultrafilter.eventually_not.mpr bad)) 3
    have yz := hf 1 2 (by decide)
    exact yz.2 (step _ _ _ (hf 0 1 (by decide)).1 (hf 0 2 (by decide)).1 yz.1).2

private theorem straddle {h k : ℕ} (F : Frame h k) (d a : Bool) (i j c : ℤ)
    (same : track F i = track F j) (lt : left F d i j) (ne : val F i a c ≠ val F j a c) :
    pos F d i a < cut F d (track F i) c ∧ cut F d (track F i) c < pos F d j a := by
  have hi := cutLaw F d i c a
  have hj := cutLaw F d j c a
  rw [← same] at hj
  by_cases e : val F i a c = early F d (track F i) c
  · exact ⟨hi.1.mp e, hj.2.mp (fun h ↦ ne (e.trans h.symm))⟩
  have e' := hj.2.mpr (lt_trans (hi.2.mp e) (lt a a))
  have uniq : ∀ x y z : ZMod 2, x ≠ z → y ≠ z → x = y := by decide
  exact (ne (uniq _ _ _ e e')).elim

theorem detectedOf (mt : MatchTracks) : Detected := by
  intro X h k A P obs i c b d prog hit
  have diff : seen P i c b ≠ seen P i c (!b) := by
    cases b
    · exact hit
    · exact Ne.symm hit
  unfold brace
  apply eventually_all.mpr
  intro a
  apply adjacentPairs A.G b ((mt i b).and (prog.and (watch obs b i c a)))
  intro x y z xy xz yz
  have wxy : A.world x = A.world y := xy.1.1
  have wxz : A.world x = A.world z := xz.1.1
  have tr : track (A.world x) (i.idx x) = track (A.world x) (i.idx y) := xy.1.2.1
  have read : val (A.world x) (i.idx x) a (c.idx y) ≠
      val (A.world x) (i.idx z) a (c.idx y) := by
    have later : val (A.world z) (i.idx z) a (c.idx y) = seen P i c (!b) := yz.2.2.2
    rw [← wxz] at later
    exact fun eq ↦ diff (xy.2.2.1.symm.trans (eq.trans later))
  obtain ⟨before,after⟩ := straddle _ d _ _ _ _ xz.1.2.1 xz.2.1 read
  refine ⟨before, ?_⟩
  rw [tr, wxy] at after
  exact after

end GroupOptimization.GeneralDeltaIP.Oriented
