import GeneralDeltaChallenges.CliquePoles
import GeneralDeltaIP.CliqueFolded.Results
import GeneralDeltaIP.CliqueUnpin.Results
import GeneralDeltaIP.CliqueTerminalRepair.Results
import GeneralDeltaIP.CliquePaste.Results

/-! # Combining the clique reductions at the original repair budget -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Clique

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Block Signed

private theorem hub_count {M : Type} [Fintype M] {Y : Set M} {z : ℕ}
    (k : ℕ) (small : Y.ncard ≤ z) : Fintype.card (Hub Y k) ≤ 2^z * 2^k := by
  rw [← Nat.card_eq_fintype_card,Hub,Nat.card_prod,Relations.Bits,Nat.card_fun,Nat.card_fun,
    Nat.card_coe_set_eq,Nat.card_eq_fintype_card (α := ZMod 2),ZMod.card,Nat.card_fin]
  exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) small)

theorem recover_of_poles (physical : PhysicalPoles) (seam : MakeSeam)
    (rank : PoleRank) (parents : ParentRanks) (paste : PastingIndependent)
    (place : Arrange) : Recover := by
  intro D b hd repair
  let k := b+1
  obtain ⟨z,foldingAt⟩ := folding D k hd (Nat.le_add_left _ _)
  let d := 2^z * 2^k
  let m := b+5
  have many : 5 ≤ m := Nat.le_add_left _ _
  obtain ⟨s₀,layout⟩ := place d m many
  let s := s₀ + limit b + Routing.markerBound d + 6
  obtain ⟨N,foldAt⟩ := foldingAt (limit b) s (by unfold s; omega)
  refine ⟨N,?_⟩
  intro E _ U n q P large cap spec disp
  obtain ⟨M,im,X,t,f,g,R,Y,ι,p,r,L,small,model⟩ := foldAt U q P large cap spec disp
  obtain ⟨D',I,S,F,j₀,r₀,L₀,few,lay⟩ := layout X t f g R Y L (hub_count k small)
    (by unfold s; omega) model.visible model.full
  obtain ⟨P',H,q',pot,keep⟩ :=
    physical X t f g R Y D' I S F j₀ r₀ L₀ model.visible lay many U model.duality
  have dim := rank X t f g R Y D' I S F j₀ r₀ L₀ model.visible lay H keep
  obtain ⟨H',sub,cost,_,rep,keyed⟩ :=
    terminalRepair D b repair _ H q' (pinCap U D P' cap) pot
      (le_trans (show b+4 ≤ m by unfold m; omega) dim)
  obtain ⟨a,c,join⟩ := seam X t f g R Y D' I S F j₀ r₀ L₀ model.visible lay
    (by omega) U H model.duality keep
  let J := t ⁻¹' I
  obtain ⟨W,h,le,dist,eq,map⟩ :=
    pasteRepair U J (center X J) a c H H' rep join sub keyed cost
  refine ⟨Option E,Poles S F m ⊕ M,inferInstance,inferInstance,combined t I,
    center (insideWords H') Jᶜ ⊔ center X J,W,h,le,dist,eq,?_,
    paste X (insideWords H') t I model.visible.pieces.1,map,?_⟩
  · simp only [Poles,Fintype.card_sum,Fintype.card_fin]
    omega
  exact parents U X t f g R Y P q ι p r L D' I S F j₀ r₀ L₀ model lay few
    (by unfold s; omega)

end GroupOptimization.GeneralDeltaIP.Clique
