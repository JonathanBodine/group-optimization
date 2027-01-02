import GroupOptimization.DeltaModularIP.Shared.Packet.Select
import GroupOptimization.DeltaModularIP.Shared.TrackNet.Cohort

/-! # Combining the uniform estimates independently of the packing argument -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.TrackNet

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Border Track Packet Jump

variable {I J K L R C S T E F P Q V W : Type} {A : Chart R C S T}
    {a b k m n r s t h d l : ℕ}

theorem limitedPlans :
    ∀ h d t : ℕ, ∃ (s : ℕ) (f : ℕ → ℕ), ∀ {R C S T : Type}
      [Fintype R] [Fintype C] [Fintype S] [Fintype T] (A : Chart R C S T),
      Fintype.card S ≤ h → Fintype.card T ≤ h → valid A → ¬contains A d t →
      ∃ (K : Type) (_ : Fintype K) (n : ℕ) (L : Plan A K n), Fintype.card K ≤ s ∧ limited L f := by
  intro h d t
  obtain ⟨s,plans⟩ := stages h d
  choose f bound using boundedFamily h d t
  refine ⟨s,f,?_⟩
  intro R C S T _ _ _ _ A hs ht good omitPath
  obtain ⟨K,inst,n,L,small,tightL,_,rest⟩ := plans hs ht A good
  refine ⟨K,inst,n,L,small,?_⟩
  intro m k p x simpleP fam inj
  exact bound m L p x true good hs ht tightL simpleP fam inj rest omitPath

theorem fromPacking :
    Packing → Extraction := by
  intro packed h d t _
  obtain ⟨s,f,plans⟩ := limitedPlans h d t
  obtain ⟨b,cap⟩ := packed f s
  refine ⟨2 * (s * 8^(s*(2*b+1))),?_⟩
  intro R C S T _ _ _ _ A hs ht good large
  by_contra non
  obtain ⟨K,inst,n,L,size,lim⟩ := plans A hs ht good non
  obtain ⟨g,arrange⟩ := networkLayout L (cap L size lim)
  exact large.not_ge ((layoutWidth L g arrange).trans (Nat.mul_le_mul_left _
    (Nat.mul_le_mul size (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _ size)))))

end GroupOptimization.DeltaModularIP.Shared.TrackNet

end
