import GroupOptimization.DeltaModularIP.Shared.PortMap.PortStack
import GroupOptimization.DeltaModularIP.Shared.Shore.Related
import GroupOptimization.DeltaModularIP.Shared.DisplayTree.DisplayUnit

/-! # Passing both rational spaces and the triangular extension to a component -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Shore

open Finset Matrix Module Function
open Binary PortMinor Saturation PortMap Replication DisplayTree
open PortChart (Bin)
open scoped Classical

open private dual_copies from GroupOptimization.DeltaModularIP.Shared.DisplayTree.DisplayOrder
open private numbering split from GroupOptimization.DeltaModularIP.Shared.Shore.Related

private theorem linkedCopies {m n : ℕ} {U : Rational n} (h : PortSign.linked (dual U))
    (e : Fin m ≃ Fin n) : PortSign.linked (dual (copies U e)) := by
  rw [dual_copies]
  intro X cut
  have closed : stays (dual U) (e.symm ⁻¹' X) := by
    intro z hz
    obtain ⟨w,hw,eq⟩ := mem_copies.mp (cut _ ⟨z,hz,rfl⟩)
    have same : (e.symm ⁻¹' X).indicator z = w := by
      funext i
      simpa [Set.indicator] using (congrFun eq (e.symm i)).symm
    rwa [same]
  rcases h _ closed with empty | full
  · left
    exact Set.eq_empty_of_forall_notMem fun i hi ↦ by
      have mem : e i ∈ e.symm ⁻¹' X := by simpa using hi
      simp [empty] at mem
  right
  exact Set.eq_univ_of_forall fun i ↦ by
    have mem : e i ∈ e.symm ⁻¹' X := full.symm ▸ Set.mem_univ _
    simpa using mem

private theorem descent {m n : ℕ} (U : Rational n) (cap : Cap.rho U = 1)
    (A : Finset (Fin n)) (e : Fin m ≃ Fin A.card) :
    let d := A.orderEmbOfFin rfl ∘ e
    Cap.rho (copies U d) = 1 ∧ modTwo (copies U d) = copies (modTwo U) d := by
  dsimp only
  rw [← copies_comp,← copies_comp,← segment_project,← segment_project,
    rho_copies e.surjective,modTwo_copies e.surjective]
  refine ⟨le_antisymm ((segmentCap U A false).trans cap.le) (Cap.rho_pos _),?_⟩
  unfold DisplayTree.segment DisplayTree.slice
  simp only [Bool.false_eq_true,↓reduceIte]
  rw [modTwo_copies (A.orderIsoOfFin rfl).surjective,
    ← project_modTwo_of_atMost_one (Cap.rho_le_iff.mp cap.le) (↑A)]

theorem subblock :
    ∀ {n : ℕ} (L : Rational n) (X : Finset (Fin n)) (A : Finset (Fin X.card)),
      let Y := A.image (X.orderEmbOfFin rfl)
      block (segment L X true) (segment L X false) →
      subpiece (segment L X true) A →
        PortChart.ready (segment L Y true) (segment L Y false) ∧
        ∃ d : Fin Y.card → Fin X.card, X.orderEmbOfFin rfl ∘ d = Y.orderEmbOfFin rfl ∧
          modTwo (segment L Y true) = copies (modTwo (segment L X true)) d := by
  intro n L X A Y good piece
  obtain ⟨e,he⟩ := numbering X A (Y := Y) rfl
  let d := A.orderEmbOfFin rfl ∘ e
  have eq := split L X A (Y := Y) rfl d he piece.1
  rw [eq true,eq false]
  obtain ⟨q,qeq⟩ := descent _ good.2.1 A e
  obtain ⟨p,peq⟩ := descent _ good.2.2.1 A e
  refine ⟨⟨⟨Submodule.map_mono good.1,q,p,?_⟩,?_⟩,d,he,qeq⟩
  · rw [show copies (segment L X true) d =
        copies (segment (segment L X true) A false) e by rw [segment_project,copies_comp]]
    exact linkedCopies piece.2 e
  rw [qeq,peq]
  exact PortChart.taggedCopies _ _ d good.2.2.2

end GroupOptimization.DeltaModularIP.Shared.Shore

end

/-! # The computed refinement admits private blocks and preserves every graphic view -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Shore

open Finset Matrix Module Function
open Binary PortMinor Saturation PortMap Replication DisplayTree
open PortChart (Bin)
open scoped Classical

theorem refineCode :
    open GroupSFM GroupSFM.Machine GroupConstrainedIP in
    ∀ {Ω : Type} {E : Env Ω} {n r : Ω → ℕ} {S : ∀ i, Family (n i)}
      {H : ∀ i, Matrix (Fin (r i)) (Fin (n i)) ℤ},
      SP E (fun i ↦ OddPivot.input (H i)) → SP E (fun i ↦ masks (S i)) →
      (∀ i, Partition (S i) ∧ Promising (Cap.rowSpace (H i)) (S i)) →
      ∃ T : ∀ i, Family (n i), SP E (fun i ↦ masks (T i)) ∧
        ∀ i, Refinement (Cap.rowSpace (H i)) (S i) (T i) := refineCodeOf related

theorem refines :
    open GroupSFM GroupSFM.Machine GroupConstrainedIP in
    ∀ {n : ℕ} {S T : Family n} (L : Rational n), Partition S → Promising L S →
      Refinement L S T → Partition T ∧ Fitted L T ∧ ∀ W, graphic L W S → graphic L W T := by
  intro n S T L part good fine
  obtain ⟨t,desc⟩ := partitionRefined part fine
  have facts (k) : PortChart.ready (segment L (T k) true) (segment L (T k) false) ∧
      ∃ (i : Fin n) (d : Domain T k → Domain S i), label S i ∘ d = label T k ∧
        modTwo (segment L (T k) true) = copies (modTwo (segment L (S i) true)) d := by
    obtain ⟨i,A,eq,piece⟩ := desc k
    suffices h : ∀ (Y : Finset (Fin n)), Y = A.image (label S i) →
        PortChart.ready (segment L Y true) (segment L Y false) ∧
        ∃ (a : Fin n) (d : Fin Y.card → Domain S a), label S a ∘ d = Y.orderEmbOfFin rfl ∧
          modTwo (segment L Y true) = copies (modTwo (segment L (S a) true)) d from h _ eq
    rintro Y rfl
    obtain ⟨ready,d,h,eq⟩ := subblock L (S i) A (good i) piece
    exact ⟨ready,i,d,h,eq⟩
  refine ⟨t,fun i ↦ (facts i).1,?_⟩
  rintro W ⟨V,fin,R,view⟩
  refine ⟨V,fin,R,view.covers,view.extendsTo,?_⟩
  intro k f zero
  obtain ⟨i,d,h,eq⟩ := (facts k).2
  obtain ⟨a,z,read⟩ := view.read i (f.comp (Replication.read Bin d))
    (fun u hu ↦ zero _ (by rw [eq]; exact ⟨u,hu,rfl⟩))
  exact ⟨a,z,fun w x hx ↦ by rw [← h]; exact read w x hx⟩

end GroupOptimization.DeltaModularIP.Shared.Shore

end

/-! # Correctness of every successful attempt and the rejection certificate -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Shore

open Finset Matrix Module Function
open Binary PortMinor Saturation PortMap Replication DisplayTree
open PortChart (Bin)
open scoped Classical

open GroupSFM GroupSFM.Machine GroupConstrainedIP
open private allowed_of_respects from GroupOptimization.DeltaModularIP.Shared.PortMap.PortPanelCode

set_option maxHeartbeats 800000 in
theorem sound :
    ∀ {n f r h k : ℕ} (S : Family n) {p : Fin n → ℕ} (D : Boards (Domain S) p)
      (e : Fin n ≃ Cells S) (F : PortMap.Panel n (n*3) f) (H : Matrix (Fin r) (Fin n) ℤ),
      Partition S → Correct (Cap.rowSpace H) S D → ⇑e.symm = physical S →
      panelMatches D (ports n) e F → Cap.rho (Cap.rowSpace H) ≤ h →
      Cap.rho (Cap.rowSpace (H * F.X)) ≤ h ∧
        ∀ y, F.answer h (2*k) H y → answer h k (Cap.rowSpace H) S (wrap S D F y) := by
  intro n f r h k S p D e F H part good eq panel cap
  let L := Cap.rowSpace H
  have val (i) := (good i).1
  have fit := fittedSpace _ _ _ good e eq
  have rep := forward _ _ _ panel H
  have bound : Cap.rho (copies L e.symm) ≤ h := by
    rw [rho_copies e.symm.surjective]
    exact cap
  constructor
  · rw [rep,PortMap.code,rho_copies (ports n).surjective,(compress val _ fit).2]
    exact bound
  intro y ok
  rcases conclude val _ _ _ H panel fit y ok with fail|⟨t,A,exactY,ans,stack,dyad,wing⟩
  · subst y
    refine .inl ⟨?_,rfl⟩
    intro cov
    obtain ⟨W,dist,view⟩ := cov
    have compat := compatibleSpace _ _ _ _ good view
    rw [← eq] at compat
    have diff : distance (modTwo (copies L e.symm)) (copies W e.symm) ≤ k := by
      rw [modTwo_copies e.symm.surjective]
      exact (distance_map_le (modTwo L) W (Replication.read (ZMod 2) e.symm)).trans dist
    have hit := (start (h := h) (k := k) val (ports n) _ (copies W e.symm) fit bound diff compat).2.2
    rw [← rep] at hit
    rcases ok with no|⟨_,_,_,bad⟩
    · exact no.1 hit
    simp [noResult,withResult] at bad
  subst y
  have base : allowed ℚ D (copies (Cap.rowSpace (H * F.X)) (ports n).symm) := by
    rw [rep,show copies (PortMap.code ℚ D (ports n) (copies L e.symm)) (ports n).symm =
        coefficients ℚ D (copies L e.symm) from copies_leftInverse _ (ports n).apply_symm_apply]
    exact (roundTrip val _ fit).1
  have okA := allowed_of_respects (ports n) base ans.exactAdd
  refine .inr ⟨_,data S D F A,wing.2.2,?_,rfl⟩
  exact ⟨S,p,D,e,f,t,F,A,part,val,eq,panel,ans.simple,ans.root,ans.packing,okA,stack,
    rfl,wing.1,wing.2.1,dyad,rfl⟩

end GroupOptimization.DeltaModularIP.Shared.Shore

end

/-! # The signed approximation program for a specified partition -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Shore

open Finset Matrix Module Function
open Binary PortMinor Saturation PortMap Replication DisplayTree
open PortChart (Bin)
open scoped Classical

open GroupSFM GroupSFM.Machine GroupConstrainedIP
open TrimodularIP.Margin TrimodularIP.Program Certificates

theorem attempt :
    ∀ h k {Ω : Type} {src : Ω → Value} {n r : Ω → ℕ} {S : ∀ i, Family (n i)}
      {H : ∀ i, Matrix (Fin (r i)) (Fin (n i)) ℤ},
      BitData src (fun i ↦ RecoverRegular.capSource (H i)) → BitData src (fun i ↦ masks (S i)) →
      (∀ i, Partition (S i) ∧ Fitted (Cap.rowSpace (H i)) (S i) ∧ Cap.rho (Cap.rowSpace (H i)) ≤ h) →
      BitRun src (fun i ↦ answer h k (Cap.rowSpace (H i)) (S i)) := attemptOf assemblePanel sound

end GroupOptimization.DeltaModularIP.Shared.Shore

end

namespace GroupOptimization.DeltaModularIP.Shared.Shore

open Binary DisplayTree GroupSFM GroupSFM.Machine GroupConstrainedIP Certificates
open TrimodularIP.Margin TrimodularIP.Program
open private dualInput from GroupOptimization.DeltaModularIP.Shared.DisplayTree.DisplayOrder
open scoped Classical

theorem coarse :
    open Finset Matrix Module Function in
    open PortMinor Saturation PortMap Replication in
    open PortChart (Bin) in
    ∀ h k {Ω : Type} {src : Ω → Value} {n r : Ω → ℕ} {S : ∀ i, Family (n i)}
      {H : ∀ i, Matrix (Fin (r i)) (Fin (n i)) ℤ},
      BitData src (fun i ↦ RecoverRegular.capSource (H i)) → BitData src (fun i ↦ masks (S i)) →
      (∀ i, Partition (S i) ∧ Promising (Cap.rowSpace (H i)) (S i) ∧ Cap.rho (Cap.rowSpace (H i)) ≤ h) →
      BitRun src (fun i ↦ answer h k (Cap.rowSpace (H i)) (S i)) := by
  intro h k Ω src n r S H data sets pre
  have arg := bitData_iff.mp data
  have build : Computes (binaryEnv src) (fun i y ↦
      ∃ T, y = masks T ∧ Refinement (Cap.rowSpace (H i)) (S i) T) := by
    refine Gain.Reading.Core.chooseAct arg.fst (arg.snd.pair (bitData_iff.mp sets)) fun _ a ↦ ?_
    obtain ⟨T,out,ok⟩ := refineCode (H := H) (S := S) a.fst a.snd
      (fun i ↦ ⟨(pre i).1,(pre i).2.1⟩)
    exact ⟨_,out,fun i ↦ ⟨T i,rfl,ok i⟩⟩
  obtain ⟨_,code,spec⟩ := build
  choose T eq fine using spec
  have enc : Binary src (fun i ↦ masks (T i)) := actCongr code eq
  have good i := refines _ (pre i).1 (pre i).2.1 (fine i)
  have run := attempt h k (S := T) (H := H) data (bitData_iff.mpr enc)
    (fun i ↦ ⟨(good i).1,(good i).2.1,(pre i).2.2⟩)
  obtain ⟨y,out,ok⟩ := Procedure.iff_binary.mp (bitRun_iff.mp run)
  refine bitRun_iff.mpr (out.result fun i ↦ ?_)
  rcases ok i with ⟨fail,no⟩|yes
  · refine .inl ⟨fun cov ↦ fail ?_,no⟩
    obtain ⟨W,dist,view⟩ := cov
    exact ⟨W,dist,(good i).2.2 W view⟩
  exact .inr yes

private theorem other (flip : (
    open Finset Matrix Module Function in
    open PortMinor Saturation PortMap Replication in
    open PortChart (Bin) in
    open Assembly Packing Stable in
    ∀ {n : ℕ} {S : Family n} (L : Rational n), Promising L S → Promising (dual L) S)) (h k : ℕ) {Ω : Type} {src : Ω → Value}
    {n r : Ω → ℕ} {S : ∀ i, Family (n i)}
    {H : ∀ i, Matrix (Fin (r i)) (Fin (n i)) ℤ}
    (input : BitData src (fun i ↦ RecoverRegular.capSource (H i)))
    (sets : BitData src (fun i ↦ masks (S i)))
    (pre : ∀ i, Partition (S i) ∧ Promising (Cap.rowSpace (H i)) (S i) ∧
      Cap.rho (Cap.rowSpace (H i)) ≤ h ∧ covering (dual (Cap.rowSpace (H i))) (S i) k) :
    Procedure src (fun i ↦ nearby h k _ (Cap.rowSpace (H i))) := by
  have arg := bitData_iff.mp input
  have build : Computes (binaryEnv src) (fun i y ↦
      ∃ K : Matrix (Fin (n i)) (Fin (n i)) ℤ, y = OddPivot.input K ∧
        Cap.rowSpace K = dual (Cap.rowSpace (H i))) := by
    refine Gain.Reading.Core.chooseAct arg.fst arg.snd fun _ a ↦ ?_
    obtain ⟨K,out,eq⟩ := dualInput (H := H) a
    exact ⟨_,out,fun i ↦ ⟨K i,rfl,eq i⟩⟩
  obtain ⟨_,code,spec⟩ := build
  choose K eq valid using spec
  have enc : Binary src (fun i ↦ OddPivot.input (K i)) := actCongr code eq
  have run := coarse h k (H := K) (S := S) (bitData_iff.mpr (arg.fst.pair enc)) sets
    (fun i ↦ by
      rw [valid,Cap.rho_dual]
      exact ⟨(pre i).1,flip _ (pre i).2.1,(pre i).2.2.1⟩)
  obtain ⟨y,out,ok⟩ := Procedure.iff_binary.mp (bitRun_iff.mp run)
  refine out.result fun i ↦ ?_
  have claim := ok i
  rw [valid] at claim
  rcases claim with ⟨fail,_⟩|⟨X,z,dist,given,yes⟩
  · exact (fail (pre i).2.2.2).elim
  exact ⟨true,X,z,dist,given,yes⟩

theorem bothOf (flip : (
    open Finset Matrix Module Function in
    open PortMinor Saturation PortMap Replication in
    open PortChart (Bin) in
    open Assembly Packing Stable in
    ∀ {n : ℕ} {S : Family n} (L : Rational n), Promising L S → Promising (dual L) S)) :
    open Finset Matrix Module Function in
    open PortMinor Saturation PortMap Replication in
    open PortChart (Bin) in
    ∀ h k {Ω : Type} {src : Ω → Value} {n r : Ω → ℕ} {S : ∀ i, Family (n i)}
      {H : ∀ i, Matrix (Fin (r i)) (Fin (n i)) ℤ},
      BitData src (fun i ↦ RecoverRegular.capSource (H i)) → BitData src (fun i ↦ masks (S i)) →
      (∀ i, Partition (S i) ∧ Promising (Cap.rowSpace (H i)) (S i) ∧
        Cap.rho (Cap.rowSpace (H i)) ≤ h ∧ twoSided (Cap.rowSpace (H i)) (S i) k) →
      BitRun src (fun i ↦ nearby h k _ (Cap.rowSpace (H i))) := by
  intro h k Ω src n r S H input sets pre
  have run := coarse h k (H := H) (S := S) input sets
    (fun i ↦ ⟨(pre i).1,(pre i).2.1,(pre i).2.2.1⟩)
  obtain ⟨y,out,ok⟩ := Procedure.iff_binary.mp (bitRun_iff.mp run)
  have shape (i) : ∃ (b : Bool) (z : Value), y i = .pair (.bit b) z := by
    rcases ok i with ⟨_,no⟩|⟨_,_,_,_,yes⟩
    · exact ⟨false,_,no⟩
    exact ⟨true,_,yes⟩
  choose b z read using shape
  have pair := out.congr read
  apply bitRun_iff.mpr
  refine Procedure.branch (C := fun i ↦ b i = true) (pair.fst.congr fun _ ↦ by simp) ?_ ?_
  · have no : Binary src (fun _ ↦ .bit false) := Act.bool (bitData_iff.mp input).fst.fst false
    refine ((no.pair pair.snd).pull Subtype.val).result fun i ↦ ?_
    have claim := ok i.val
    rw [read,i.property] at claim
    rcases claim with ⟨_,bad⟩|⟨X,v,dist,given,yes⟩
    · simp [noResult] at bad
    exact ⟨false,X,v,dist,given,congrArg _ (Value.pair.inj yes).2⟩
  let π := fun i : {i // ¬ b i = true} ↦ i.val
  refine other flip h k (H := fun i ↦ H (π i)) (S := fun i ↦ S (π i))
    (bitData_iff.mpr ((bitData_iff.mp input).pull π))
    (bitData_iff.mpr ((bitData_iff.mp sets).pull π)) fun i ↦ ?_
  refine ⟨(pre _).1,(pre _).2.1,(pre _).2.2.1,(pre _).2.2.2.resolve_left ?_⟩
  have claim := ok i.val
  rw [read,Bool.eq_false_iff.mpr i.property] at claim
  rcases claim with fail|⟨_,_,_,_,bad⟩
  · exact fail.1
  simp [withResult] at bad

end GroupOptimization.DeltaModularIP.Shared.Shore

/-! # From clean incident shores to a two-sided search -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Shore

open Finset Matrix Module Function
open Binary PortMinor Saturation PortMap Replication DisplayTree
open PortChart (Bin)
open scoped Classical

open GroupConstrainedIP Assembly Packing

private theorem exchange {E : Type} {i j : Fintype E}
    {Q : Submodule ℚ (E → ℚ)} {W : Submodule Bin (E → Bin)} :
    @exactSide E i Q W → @exactSide E j Q W := by
  rw [Subsingleton.elim i j]
  exact id
theorem supply :
    open GroupSFM GroupSFM.Machine Stable in
    ∀ {n b k : ℕ} {L : Rational n} {W : Space n} {S : SignedTree n b k}
      {home : Fin n → Fin b} {u : Fin b}, S.Valid →
      DisplayTree.ready L W S home u → cleanNode W S home u →
        Partition (district S home u) ∧ Promising L (district S home u) := by
  intro n b k L W S home u v ready tags
  obtain ⟨part,region⟩ := districts home u v
  refine ⟨part,fun i ↦ ?_⟩
  rcases region i with empty | ⟨_,single⟩ | ⟨j,inc,eq⟩
  · rw [empty]
    exact small L _ (by simp)
  · rw [single]
    exact small L _ (by simp)
  rw [eq]
  let X := shore S home u j
  have fit : clean L W (↑X) := ready j inc
  have proj := (segmentScore L W X false).2.mpr (exchange fit.1)
  have sect := (segmentScore L W X true).2.mpr (exchange fit.2)
  refine ⟨Submodule.map_mono (sectionSpace_le_project L (↑X)),sect.1,proj.1,?_⟩
  rw [sect.2,proj.2]
  exact tags j inc

theorem both :
    open GroupSFM GroupSFM.Machine in
    ∀ h k {Ω : Type} {src : Ω → Value} {n r : Ω → ℕ} {S : ∀ i, Family (n i)}
      {H : ∀ i, Matrix (Fin (r i)) (Fin (n i)) ℤ},
      BitData src (fun i ↦ RecoverRegular.capSource (H i)) → BitData src (fun i ↦ masks (S i)) →
      (∀ i, Partition (S i) ∧ Promising (Cap.rowSpace (H i)) (S i) ∧
        Cap.rho (Cap.rowSpace (H i)) ≤ h ∧ twoSided (Cap.rowSpace (H i)) (S i) k) →
      BitRun src (fun i ↦ nearby h k _ (Cap.rowSpace (H i))) := bothOf promisingDual

end GroupOptimization.DeltaModularIP.Shared.Shore

end
