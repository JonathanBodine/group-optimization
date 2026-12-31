import GeneralDeltaIP.RepairErrors.Results
import GeneralDeltaIP.RepairRows.Results
import GeneralDeltaIP.RepairParity.Results
import GeneralDeltaIP.RepairPhysical.Results
import GeneralDeltaIP.RepairIdentify.Results

/-! # Extracting disjoint blocks from a large clean section -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.PairRepair

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Block

variable {I J E M : Type} {U V W L Q : Space I} {A B C D F G K O P S T : Set I}
    {x y z : Bits I} {m n r s t : ℕ}

theorem commonPrediction : CommonPrediction := commonPrediction_of_two twoPredictions

theorem markCopies : MarkCopies := by
  intro I _ U O D f n b idn sub lim large pos many
  obtain ⟨R,A,B,twin,S,ss,big,y,_,small,same,zero⟩ :=
    commonPrediction f D (O \ D) n b (boundMarkTwin U O D f n idn sub lim) many
  have sd := ss.trans Set.sdiff_subset
  have two := pos.trans_lt big
  obtain ⟨p,hp,one⟩ := common_hit idn large sd same two small zero
  obtain ⟨g,inj,err⟩ := error_distinct idn large sd same two small
  exact ⟨S,p,g,copies_of_errors idn sd sub (Set.union_subset twin.left twin.right) hp one
    same inj err,big⟩

theorem boundPhysTwin : BoundPhysTwin := boundPhysTwin_of_rows rowsSection

theorem rowsApart : RowsApart := rowsApart_of_sections rowsSection

theorem identifyBlocks : IdentifyBlocks := identifyBlocks_of_rows rowsSection parityRead

theorem Limit.section (h : Limit U O n) (sec : Section U V) : Limit V O n := by
  rintro L ⟨A,rfl⟩
  exact h _ (section_cut sec A)

theorem findBlocks : FindBlocks := by
  intro I _ U V O n lim sec large high
  have sep : sees V O := by
    intro x hx hz
    by_contra nz
    have h := large _ hx nz
    have empty : support x ∩ O = ∅ := Set.eq_empty_of_forall_notMem
      (fun i hi ↦ hi.1 (hz i hi.2))
    simp [size,empty] at h
  obtain ⟨D,sub,ch,card⟩ := chartOn V O sep
  choose! f mem unit using (onUnits V D).mp ch.2
  have idn : IdentityRows V D f := ⟨ch,fun i hi ↦ ⟨mem i hi,unit i hi⟩⟩
  let b := 2*(n+1) + 2^(n+1)*blockNeed n
  rw [← card] at high
  have pos : 1 ≤ b := by unfold b; omega
  obtain ⟨S,p,g,double,big⟩ :=
    markCopies V O D f n b idn sub (lim.section sec) large pos high
  obtain ⟨T,ts,many,phys⟩ :=
    physicalClass O S f n (blockNeed n) (boundPhysTwin _ _ _ _ _ _ _ _ idn
      (lim.section sec) double) big
  have three : 3 ≤ T.ncard := by unfold blockNeed at many; omega
  obtain ⟨P,blocks⟩ := identifyBlocks U V O D S T f p g sec idn double ts three phys large
  refine ⟨T,inferInstance,P,blocks,?_⟩
  rw [← Nat.card_eq_fintype_card,Nat.card_coe_set_eq]
  exact many.le

end GroupOptimization.GeneralDeltaIP.PairRepair
