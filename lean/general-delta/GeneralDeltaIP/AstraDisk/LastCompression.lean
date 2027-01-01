import GeneralDeltaChallenges.AstraDiskDeep
import GeneralDeltaIP.AstraDisk.FirstCompression

/-! # One unedited round of compression and both output widths -/

set_option autoImplicit false
noncomputable section
namespace GroupOptimization.GeneralDeltaIP.Astra.Disk

open Binary Relations Paper.S3
open scoped Classical

namespace Extraction

lemma Last.lower {E : Type} [Fintype E] {U : Space E} {disk : Bool} {m n : ℕ}
    (h : Last U disk n) (le : m ≤ n) : Last U disk m := by
  obtain ⟨I,C,i,c,W,t,S,r,comp,wide,large,conf,inside,out⟩ := h
  exact ⟨I,C,i,c,W,t,S,r,comp,fun j ↦ le.trans_lt (wide j),
    (Nat.succ_le_succ le).trans large,conf,le.trans_lt inside,le.trans_lt out⟩

lemma last (m : ℕ) : ∃ r, ∀ h, r ≤ h →
    ∀ {E : Type} [Fintype E] (U : Space E), Rural U h → ∃ disk, Last U disk m := by
  obtain ⟨n,get⟩ := WallRim.second (m+1) (6 + 3*m)
  refine ⟨max 4 n,?_⟩
  intro h size E _ U data
  obtain ⟨I,i,W,S,comp,inS,out,disk,t,big,conf⟩ :=
    get U (data.displayed ((le_max_left ..).trans size) ((le_max_right ..).trans size))
  have bound := inS.trans_le (branchWidth_project_le W S)
  obtain ⟨I',C,_,c,a,u,R,s,g,hs⟩ := comp
  have raw : CompressionOn a U W := ⟨I',inferInstance,u,R,s,g,hs⟩
  refine ⟨disk,I,C,i,c,W,a,S,t,raw,?_,big,conf,by omega,by omega⟩
  intro j
  have := WallWidth.deviceWidth raw j
  omega

end Extraction

theorem deepOrApex : DeepOrApex := by
  intro E _ U h data grow
  have many (m N : ℕ) : ∃ i ≥ N, ∃ disk, Extraction.Last (U i) disk m := by
    obtain ⟨r,run⟩ := Extraction.last m
    obtain ⟨i,hi⟩ := grow r
    let j := max N i
    exact ⟨j,le_max_left _ _,run _ (hi j (le_max_right _ _)) _ (data j)⟩
  obtain ⟨disk,same⟩ := WallReduction.constantChoice (fun d i m ↦ Extraction.Last (U i) d m)
    (fun _ _ _ _ le h ↦ h.lower le) many
  choose pick bound good using same
  let s : ℕ → ℕ := Nat.rec (pick 0 0) (fun m i ↦ pick (m+1) (i+1))
  refine ⟨s,disk,strictMono_nat_of_lt_succ (fun i ↦ bound (i+1) (s i+1)),?_⟩
  rintro (_|m)
  · exact good 0 0
  exact good (m+1) (s m+1)

end GroupOptimization.GeneralDeltaIP.Astra.Disk
