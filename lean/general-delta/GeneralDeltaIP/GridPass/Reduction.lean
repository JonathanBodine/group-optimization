import GeneralDeltaIP.GridPass.Basic
import GeneralDeltaIP.GridBegin.Results
import GeneralDeltaIP.GridReserved.Results

/-! # From contraction and the circuit obstruction to bounded terminal sets -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Grid

open Finset Matrix Module Binary Function Relations Mark Block
open scoped Classical

theorem circuitReduction_of_pass (pass : PassReduction) : CircuitReduction := by
  intro whole obstruction n g hn mono _
  obtain ⟨first,second⟩ := pass whole
  obtain ⟨m,h,hm,hh,forbid⟩ := obstruction n hn
  obtain ⟨a,l,large,many,back⟩ := second n (2*h) m hn (by omega)
  obtain ⟨t,r,need,hr,forward⟩ := first n a l hn (by omega)
  obtain ⟨k,w,hk,hw,start⟩ := beginSelection g t r mono (by omega) (by omega)
  obtain ⟨b,force⟩ := forceBundle n k w hn hk hw
  refine ⟨b,?_⟩
  intro E _ U T exc control linked
  rw [Nat.card_coe_set_eq]
  by_contra! big
  obtain ⟨V,choice,P,size,bundle,long⟩ := force U T exc linked big.le
  have omits : OmitBoth n V ∧ Minimum.Controlled V g := by
    rcases choice with rfl|rfl
    · exact ⟨exc,control⟩
    · exact ⟨exc.dual,fun X ↦ by rw [cutOrder_dual]; exact control X⟩
  obtain ⟨Q,sub,A,count,card,common⟩ := start V P omits.2 bundle size long
  obtain ⟨R,_,F,_,B,_,sz,base,dir,links⟩ :=
    forward V A Q omits.1 card (bundle.subset sub) count.ge common
  have ok := (paddedExclusion n V R omits.1).1
  obtain ⟨G,_,C,_,length,term,direct,all⟩ :=
    back (center V R) B F ok base dir sz.ge links
  exact forbid _ G ok direct length (pairSelection _ C G h direct all term.ge)

end GroupOptimization.GeneralDeltaIP.Grid
