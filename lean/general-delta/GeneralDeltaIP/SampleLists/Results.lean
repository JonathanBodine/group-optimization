import GeneralDeltaChallenges.SampleLists
import GeneralDeltaIP.SampleProject.Results

/-! # Finite lists preserving prescribed observations -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Sample

open Finset Function Filter
open scoped Classical

open Relations

variable {I J K X Y : Type} {a b k m n r s t h d l : ℕ}

theorem both : Both := by
  intro X G p h
  exact ((project G p).1.mp h).and ((project G p).2.mp h)

theorem lists : Lists := by
  intro X G p q single pair t
  obtain ⟨f,good⟩ := G.spread ((both G single).and pair) (t+1)
  exact ⟨fun i ↦ f i.castSucc,fun i ↦ (good _ _ i.castSucc_lt_last).1.1,
    fun _ _ h ↦ (good _ _ (Fin.castSucc_lt_castSucc_iff.mpr h)).2⟩

end GroupOptimization.GeneralDeltaIP.Sample
