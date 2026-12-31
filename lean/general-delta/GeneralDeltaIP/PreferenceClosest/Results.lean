import GeneralDeltaChallenges.PreferenceLeast
import GeneralDeltaIP.PreferenceRecognize.Results
import GeneralDeltaIP.PreferenceLift.Results

/-! # The least finite candidate selects a consecutive line -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Preference

open Finset Function Filter
open scoped Classical

open Relations Border Timed Sample Roles Oriented GroupOptimization.GeneralDeltaIP.Alignment
open GroupOptimization.GeneralDeltaIP.Cross

variable {I J K X Y R C S T V W : Type} {a b k m n r s t h d l : ℕ}

theorem closestOf (first : FirstChoice) (cmp : Preference.Compare) : Closest := by
  intro X h k A P obs loc i j b d pass
  have ok := first obs loc i j b d pass
  let f (x : X) := choice (A.world x) d (i.idx x) (j.idx x)
  obtain ⟨u,ef⟩ := lift i j b d pass f (ok.mono fun _ h ↦ h.1)
  have full : ∀ᶠ x in A.G.one, least (A.world x) d (i.idx x) (j.idx x) (u.idx x) := by
    rw [ef]
    exact ok
  have eu : eligible i j u d := full.mono fun _ h ↦ h.1
  have test := recognize obs loc i j b d pass
  obtain ⟨al,lt,whereU⟩ := (test u).mp eu
  refine ⟨u,⟨al,lt,?_⟩,Eventually.of_forall fun x ↦ congrFun ef.symm x⟩
  intro v av iv vu
  have vj : toward P b v j := by
    rcases whereU with eq|uj
    · exact ((sideOrder obs b).2.2.2 v u v j (equivalences.2.1.refl _)
        (equivalences.2.2.1 _ _ eq)).mp vu
    exact (sideOrder obs b).2.2.1 _ _ _ vu uj
  have ev : eligible i j v d := (test v).mpr ⟨av,iv,Or.inr vj⟩
  obtain ⟨x,small,cand,compare⟩ := (full.and (ev.and (cmp obs i v u b d pass.1 av al))).exists
  exact small.2 _ cand (compare.mpr vu)

end GroupOptimization.GeneralDeltaIP.Preference
