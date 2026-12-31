import GeneralDeltaIP.PanelSites.Sites

/-! # Compilation of a potential pricing instance into local binary sites -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Terrain.Sorted

open Matrix Gain Terminals PortMap GroupSFM GroupSFM.Machine
open TrimodularIP.Margin GroupConstrainedIP Certificates

theorem prepareSites : PrepareSites := by
  intro Ω src y q J I c input data full supplied
  unfold Shore.supplied at supplied
  choose S p D e f t F A valid using supplied
  have arg := bitData_iff.mp input
  have seed : Binary src (fun _ ↦ Seed.seed true) := arg.fst
  have datum : BitData src (fun i ↦ Shore.data (S i) (D i) (F i) (A i)) := by
    apply bitData_iff.mpr
    refine (bitData_iff.mp data).congr fun i ↦ ?_
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,enc⟩ := valid i
    exact enc
  have ready (i) : OrientedPanel (F i) (A i) := by
    obtain ⟨_,good,_,hm,sim,g,_,allowed,st,_⟩ := valid i
    exact ⟨⟨S i,p i,D i,e i,good,hm,allowed⟩,sim,g,st⟩
  obtain ⟨R,chart,inv⟩ := panelChartBits (bitData_iff.mpr seed) datum ready
  let B i := panelChart (F i) (A i) (R i)
  have space (i) : Cap.rowSpace (J i).T = Cap.rowSpace (B i).proj := by
    obtain ⟨_,_,_,_,_,_,_,_,_,eq,_⟩ := valid i
    unfold B
    rw [(inv i).space,← eq,Binary.dual_dual]
  have chartIn := bitData_iff.mp chart
  obtain ⟨z,codeZ,offset⟩ := Reading.offsetCode (J := J) (B := B) (I := I) (c := c)
    full space arg chartIn
  let b i := (B i).proj *ᵥ z i
  have codeB : Binary src (fun i ↦ .integerVector (b i)) :=
    Binary.map seed (chartIn.pair codeZ) fun _ h ↦ SiteProof.projected (B := B) (z := z) h.fst h.snd
  have legal (i j) : Legal (rows (A i) j) := by
    obtain ⟨part,good,he,hm,sim,_,_,allowed,_⟩ := valid i
    exact ((layoutOf (S i) (D i) (e i) (F i) (A i) part good he hm sim allowed).2.2.1 j).1
  have allData := bitData_iff.mp datum
  have size : Binary src (fun i ↦ .idx (J i).n) :=
    Binary.map seed allData fun _ h ↦ h.fst.len
  have AC : Binary src (fun i ↦ .integerMatrix (A i)ᵀ) := allData.snd.snd.snd.fst
  obtain ⟨P,paths,placed⟩ := SiteProof.pathsBits seed size AC legal
  let U i := panelFarm (S i) (D i) (P i) (b i) (I i) (c i)
  let π i := Shore.label (S i)
  have keys : Binary src (fun i ↦ (U i).indices (π i)) :=
    Binary.map seed allData fun _ h ↦ SiteProof.idxCode (S := S) h.fst
  have lab : Binary src (fun i ↦ (J i).L.input) := arg.snd.snd.snd.fst
  refine ⟨t,U,π,bitData_iff.mpr ?_,bitData_iff.mpr keys,bitData_iff.mpr ?_,?_⟩
  · refine Binary.map seed (allData.pair (paths.pair (codeB.pair arg.snd.snd.snd.snd))) fun _ h ↦ ?_
    exact SiteProof.farmCode (S := S) (D := D) (W := P) (z := b) (I := I) (c := c)
      h.fst.fst h.fst.snd.fst h.fst.snd.snd.snd.fst.len h.snd.fst h.snd.snd.fst
      h.snd.snd.snd.fst h.snd.snd.snd.snd
  · exact Binary.map seed (keys.pair lab) fun _ h ↦
      Farm.labelsCode (U := U) (π := π) (L := fun i ↦ (J i).L) h.fst h.snd
  intro i
  obtain ⟨part,good,he,hm,_,_,pack,_⟩ := valid i
  exact SiteProof.assigned (J := J i) part good he hm pack (placed i) (inv i) (space i)
    (z i) (offset i) (I i) (c i)

end GroupOptimization.GeneralDeltaIP.Terrain.Sorted
