import GeneralDeltaIP.AnchorsPanel.Results
import GeneralDeltaIP.AnchorsSparse.Results
import GeneralDeltaIP.AnchorsBasis.Results
import GeneralDeltaIP.AnchorsChecks.Results

/-! # A bounded set of exceptional endpoints suffices -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Anchors

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Border Timed Signal

variable {I J K L R C S T E F V W X Y : Type}
    {a b k m n r s t h d l : ℕ}

theorem selectTests : Select := selectOf sparse

private theorem panelFromColors [Fintype S] [Fintype T] [Fintype C] (P : Road n S T)
    (r : Fin (n+1) → Label n) (H : Bits (Fin (n+1)) ≃ₗ[ZMod 2] Bits (Fin (n+1)))
    (c : Fin (n+1) → C) (u : Bits T → Bits C)
    (read : ∀ x z i, ends P x z (r i) = H x i + u z (c i)) :
    ∃ D : Panel n, D.pins.ncard ≤ tally S C ∧ solves P D := by
  obtain ⟨p,D,small,dist,good⟩ := selectTests H c P.out
  refine ⟨testPanel r c p D,(panelSize r c p D).trans (Nat.add_le_add_right small _),?_,?_⟩
  · intro z
    obtain ⟨x,eq,pins,out⟩ := respond H c p P.out D good (u z)
    refine ⟨x,(panelEquations _ _ _ _ _ _ _).mpr ⟨pins,u z,?_⟩,out⟩
    exact (funext (read x z)).trans eq
  intro x checks
  obtain ⟨pins,v,eq⟩ := (panelEquations _ _ _ _ _ _ _).mp checks
  apply determine H c p P.out D dist good _ pins
  refine ⟨v,Eq.trans ?_ eq⟩
  have zero := (endRules P).1 0 0 0 0
  rw [zero_add,zero_add,CharTwo.add_self_eq_zero] at zero
  funext i
  have h := read 0 0 i
  rw [zero,map_zero,Pi.zero_apply,Pi.zero_apply,zero_add] at h
  simp only [Function.comp_apply,read x 0 i,← h,add_zero]

theorem endTests : EndTests := by
  intro n S T _ _ P
  obtain ⟨r,H,read⟩ := basis P
  exact panelFromColors P r H (color P ∘ r) (fun z w ↦ w z) read

end GroupOptimization.GeneralDeltaIP.Anchors
