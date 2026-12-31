import GeneralDeltaIP.ContactReduction.Bound
import GeneralDeltaIP.TransferCenter.Results

/-! # Rerouting in the absence of a robust sheet fence -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Flow

open Finset Matrix Module Cap
open scoped Classical

open DirectedPaths LinkageWall FenceClosure

variable {I V : Type} {f : I → Dart V} {D G H : Digraph (State V)}
  {x y : State V} {S : Finset (State V)} {R : Finset V} {u : State V → ℤ}
  {n r m b c z K : ℕ} {P : Linkage D m} {Q : Linkage D r}

open Tracks

theorem contactReduction : ContactReduction := by
  intro z K hz
  refine ⟨fun n ↦ allowance K (2*n), ?_⟩
  intro V I inst f R b c sparse D region disp r Q mirror anc S n sheet req
  obtain ⟨T,sub,lo,hi,u,choose⟩ :=
    timeChoice f D Q.arcGraph disp mirror (underlying Q) S n sheet req
  obtain ⟨P,start,finish,timed,min⟩ :=
    choose (selectQuiet Q u).arcGraph (pick_arcs Q _)
  let e := Fin.castLEEmb lo
  have limit := (count_heavy sparse hz region anc timed min).trans (allowance_mono K hi)
  obtain ⟨hs,ht⟩ := pick_ends P e
  exact ⟨pick P e, hs.trans (start.subset.trans sub),
    ht.trans (finish.subset.trans (image_mono _ sub)),
    (card_le_card (pick_heavy P Q (2*z) e)).trans limit⟩

theorem sheetReduction : SheetReduction := by
  intro s hs
  obtain ⟨z,K,hz,hK,make⟩ := fenceContacts s hs
  refine ⟨z,K,hz,hK,?_⟩
  intro V I inst f R b c missing D sub sheet m r P Q pos anc min contacts
  obtain ⟨F,e,d,top,bot⟩ := make P Q pos min contacts
  exact missing ⟨D,sub,sheet,F,transferCenter sub F.cols Q anc e d top bot⟩

theorem lightReduction : LightReduction := by
  intro s hs
  obtain ⟨z,K,hz,_,sheet⟩ := sheetReduction s hs
  obtain ⟨B,light⟩ := contactReduction z K hz
  exact ⟨2*z,B,by omega,fun f R b c bad ↦ light f R b c (sheet f R b c bad)⟩

end GroupOptimization.GeneralDeltaIP.Flow
