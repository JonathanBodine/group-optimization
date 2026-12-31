import GeneralDeltaChallenges.CrossObservations
import GeneralDeltaIP.SampleProject.Results

/-! # Extracting a pattern from the two sampling filters -/

namespace GroupOptimization.GeneralDeltaIP.Cross

open Timed Sample Filter

theorem extract : Extract := by
  intro X V W R C S T _ _ G D p q good same off
  choose out ho using fun i ↦ stable G.one (fun x ↦ (D x).out (p i x))
  choose feed hf using fun j ↦ stable G.one (fun x ↦ (D x).feed (q j x))
  choose base hb using fun i j ↦ stable G.one (fun x ↦ (D x).base (p i x) (q j x))
  choose jump hj using fun i j ↦ stable G.one (fun x ↦ (D x).jump (p i x) (q j x))
  choose upper hu using fun i j ↦ stable G.pair (fun z ↦ (D z.1).base (p i z.1) (q j z.2))
  choose lower hl using fun i j ↦ stable G.pair (fun z ↦ (D z.2).base (p i z.2) (q j z.1))
  refine ⟨⟨⟨base,jump,out,feed⟩,upper,lower⟩,good,same,ho,hf,?_,?_,?_⟩
  · intro i j b
    filter_upwards [hb i j,hj i j] with x h k
    simp only [reading,h,k]
  · intro i j b
    filter_upwards [hu i j,off i j] with z h k
    simp [reading,h,k.1]
  intro i j b
  filter_upwards [hl i j,off i j] with z h k
  simp [reading,h,k.2]

end GroupOptimization.GeneralDeltaIP.Cross
