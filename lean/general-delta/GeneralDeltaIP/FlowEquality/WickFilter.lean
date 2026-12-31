import GeneralDeltaChallenges.FlowEqualityPairing
import GeneralDeltaIP.FlowEquality.WickBasic

/-! # Extracting a pairing from a nonzero character sum -/

namespace GroupOptimization.GeneralDeltaIP.Flow.Wick

open Finset

variable {K V J : Type} [Field K] [Fintype J]

private theorem pick (w : J → K) (f : J → V → K) (F : J → List V → K) (L : List V)
    (nz : ∑ j, w j * contract (f j) (F j) L ≠ 0) :
    ∃ U y M, L = U ++ y :: M ∧ ∑ j, w j * (f j y * F j (U ++ M)) ≠ 0 := by
  induction L generalizing F with
  | nil => simp [contract] at nz
  | cons y L ih =>
    simp only [contract,mul_sub,sum_sub_distrib] at nz
    by_cases selected : ∑ j, w j * (f j y * F j L) ≠ 0
    · exact ⟨[],y,L,rfl,selected⟩
    obtain ⟨U,z,M,rfl,hit⟩ := ih (fun j T ↦ F j (y :: T)) (by
      intro bad
      exact nz (by rw [bad,sub_zero]; exact not_ne_iff.mp selected))
    exact ⟨y :: U,z,M,rfl,hit⟩

theorem filtered {G : Type} [AddCommGroup G] {χ : J → G → K}
    {B : J → V → V → K} {r : V → V → G → Prop} (data : Evaluation χ B r)
    (L : List V) (w : J → K)
    (nz : ∑ j, w j * pf (B j) L ≠ 0) :
    ∃ g, Paired r L g ∧ ∑ j, w j * χ j g ≠ 0 := by
  induction L using (measure List.length).wf.induction generalizing w with
  | h L ih =>
    cases L with
    | nil =>
      simp only [pf_nil,mul_one] at nz
      exact ⟨0,Paired.nil,by simpa only [data.one,mul_one]⟩
    | cons x L =>
      simp only [pf_cons] at nz
      obtain ⟨U,y,M,rfl,hit⟩ := pick w (fun j ↦ B j x)
        (fun j ↦ pf (B j)) L nz
      have test : ∑ j, (w j * pf (B j) (U ++ M)) * B j x y ≠ 0 := by
        simpa only [mul_assoc,mul_comm,mul_left_comm] using hit
      obtain ⟨g,edge,entry⟩ := data.entry x y _ test
      have next : ∑ j, (w j * χ j g) * pf (B j) (U ++ M) ≠ 0 := by
        simpa only [mul_assoc,mul_comm,mul_left_comm] using entry
      have smaller : (measure List.length).rel (U ++ M) (x :: (U ++ y :: M)) := by
        change (U ++ M).length < (x :: (U ++ y :: M)).length
        simp
      obtain ⟨z,hz,nonzero⟩ := ih _ smaller _ next
      refine ⟨_,Paired.pair edge hz,?_⟩
      simpa only [data.mul,mul_assoc] using nonzero

theorem filterGain : FilterGain := by
  intro K V J G _ _ _ χ B r data zero L a missing
  by_contra bad
  obtain ⟨g,pair,nz⟩ := filtered data L (fun j ↦ χ j (-a)) bad
  simp_rw [← data.mul] at nz
  exact nz (zero _ (fun eq ↦ missing ((neg_add_eq_zero.mp eq).symm ▸ pair)))

end GroupOptimization.GeneralDeltaIP.Flow.Wick
