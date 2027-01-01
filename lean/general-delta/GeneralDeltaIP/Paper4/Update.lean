import GeneralDeltaIP.Paper4.Trace
import GeneralDeltaIP.DisplayReport.Results
import GeneralDeltaIP.CutRows.Results

/-! # Simultaneous section and projection with zero padding -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Paper.S4.Pruning

open GroupSFM GroupSFM.Machine GroupConstrainedIP Certificates
open TrimodularIP.Margin TrimodularIP.Program
open Binary DisplayTree BinaryCode RecoverRegular
open scoped Classical

open private dualInput from GeneralDeltaIP.DisplayRational.Results
open private masked masked_space maskedCode from GeneralDeltaIP.CutRows.Results

private theorem sec_pad {n : ℕ} (Y : Set (Fin n)) (M : Submodule ℚ (Y → ℚ)) :
    sectionSpace (cutSum Y M ⊥) Y = M := by
  ext x
  constructor
  · rintro ⟨y,hy,rfl⟩
    exact (mem_cutSum.mp hy.1).1
  intro hx
  obtain ⟨z,hz,eq⟩ := exists_zero_extension Y x
  exact mem_sectionSpace.mpr ⟨z,mem_cutSum.mpr ⟨eq.symm ▸ hx,by rw [Submodule.mem_bot]; exact hz⟩,
    hz,eq⟩

private theorem pin_dual {n : ℕ} (L : Rational n) (X : Finset (Fin n)) :
    remove (dual (remove (dual L) X false)) X false = remove L X true := by
  simp only [remove,DisplayTree.slice,Bool.false_eq_true,ite_false,ite_true]
  rw [← dual_sectionSpace,sec_pad,dual_project,dual_dual]

variable {Ω : Type} {E : Env Ω} {src : Ω → Value} {n r a : Ω → ℕ}
    {H : ∀ i, Matrix (Fin (r i)) (Fin (n i)) ℤ}
    {B : ∀ i, Matrix (Fin (a i)) (Fin (n i)) (ZMod 2)}
    {X : ∀ i, Finset (Fin (n i))} {p : Ω → Bool}

private theorem rational_keep
    (data : SP E (fun i ↦ OddPivot.input (H i))) (mask : SP E (fun i ↦ .mask (X i))) :
    ∃ T : ∀ i, Matrix (Fin (r i)) (Fin (n i)) ℤ,
      SP E (fun i ↦ OddPivot.input (T i)) ∧
      ∀ i, Cap.rowSpace (T i) = remove (Cap.rowSpace (H i)) (X i) false := by
  let s := fun i (j : Fin (n i)) ↦ decide (j ∈ X i)
  refine ⟨_,data.fst.both (maskedCode (H := H) (s := s) false data.snd mask),fun i ↦ ?_⟩
  have side : Gain.Cut.shore (s i) false = (↑(X i) : Set (Fin (n i)))ᶜ := by
    ext j
    simp [Gain.Cut.shore,s]
  rw [masked_space,side]
  rfl

private theorem rational_update
    (data : SP E (fun i ↦ OddPivot.input (H i))) (mask : SP E (fun i ↦ .mask (X i)))
    (pin : SP E (fun i ↦ .bit (p i))) :
    ∃ (d : Ω → ℕ) (M : ∀ i, Matrix (Fin (d i)) (Fin (n i)) ℤ),
      SP E (fun i ↦ OddPivot.input (M i)) ∧
      ∀ i, Cap.rowSpace (M i) = remove (Cap.rowSpace (H i)) (X i) (p i) := by
  obtain ⟨T,t,te⟩ := rational_keep (H := H) (X := X) data mask
  obtain ⟨K,k,ke⟩ := dualInput (H := H) data
  obtain ⟨J,j,je⟩ := rational_keep (H := K) (X := X) k mask
  obtain ⟨P,q,qe⟩ := dualInput (H := J) j
  obtain ⟨G,g,ge⟩ := rational_keep (H := P) (X := X) q mask
  let pair := fun i ↦ if p i then
    (⟨n i,G i⟩ : Σ d : ℕ, Matrix (Fin d) (Fin (n i)) ℤ) else ⟨r i,T i⟩
  refine ⟨fun i ↦ (pair i).1,fun i ↦ (pair i).2,(pin.holds.ite g t).congr fun i ↦ ?_,fun i ↦ ?_⟩
  · dsimp only [pair]
    cases p i <;> rfl
  dsimp only [pair]
  cases p i
  · exact te i
  exact (ge i).trans (by rw [qe,je,ke,pin_dual])

private theorem binary_update (data : SP E (fun i ↦ SignTable.source (B i)))
    (mask : SP E (fun i ↦ .mask (X i))) (pin : SP E (fun i ↦ .bit (p i))) :
    ∃ C : ∀ i, Mat (n i), SP E (fun i ↦ SignTable.source (C i)) ∧
      ∀ i, space (C i) = remove (space (B i)) (X i) (p i) := by
  have other : SP E (fun i ↦ .mask (X i)ᶜ) :=
    mask.len.mask fun _ l j ↦ ((mask.pull l).mem j).neg.iff fun _ ↦ Finset.mem_compl.symm
  have square := tableCode data.snd.fst data.snd.snd
  obtain ⟨up,down⟩ := RecoverRegular.shoreCode square other
  let C := fun i ↦ if p i then RecoverRegular.down (table (B i)) (X i)ᶜ
    else RecoverRegular.up (table (B i)) (X i)ᶜ
  refine ⟨C,data.fst.both (data.snd.fst.both ((pin.holds.ite down up).congr fun i ↦ ?_)),fun i ↦ ?_⟩
  · cases h : p i <;> simp [C,h]
  have pair := RecoverRegular.shoreMatrices (table (B i)) (X i)ᶜ
  rw [(sweep _).2,upper,lower,Finset.coe_compl] at pair
  cases h : p i
  · simpa [C,h,remove,DisplayTree.slice] using pair.1
  simpa [C,h,remove,DisplayTree.slice] using pair.2

theorem update
    (arg : Binary src (fun i ↦ capSource (H i))) (bin : Binary src (fun i ↦ SignTable.source (B i)))
    (mask : Binary src (fun i ↦ .mask (X i))) (pin : Binary src (fun i ↦ .bit (p i))) :
    ∃ (d : Ω → ℕ) (M : ∀ i, Matrix (Fin (d i)) (Fin (n i)) ℤ) (C : ∀ i, Mat (n i)),
      Binary src (fun i ↦ capSource (M i)) ∧ Binary src (fun i ↦ SignTable.source (C i)) ∧
      (∀ i, Cap.rowSpace (M i) = remove (Cap.rowSpace (H i)) (X i) (p i)) ∧
      ∀ i, space (C i) = remove (space (B i)) (X i) (p i) := by
  have both : Computes (binaryEnv src) (fun i y ↦
      ∃ (d : ℕ) (M : Matrix (Fin d) (Fin (n i)) ℤ) (C : Mat (n i)),
        y = .pair (OddPivot.input M) (SignTable.source C) ∧
        Cap.rowSpace M = remove (Cap.rowSpace (H i)) (X i) (p i) ∧
        space C = remove (space (B i)) (X i) (p i)) := by
    refine Gain.Reading.Core.chooseAct arg.fst ((arg.snd.pair bin).pair (mask.pair pin))
      fun _ data ↦ ?_
    obtain ⟨d,M,m,em⟩ := rational_update (H := H) (X := X) data.fst.fst data.snd.fst data.snd.snd
    obtain ⟨C,c,ec⟩ := binary_update (B := B) (X := X) data.fst.snd data.snd.fst data.snd.snd
    exact ⟨_,m.both c,fun i ↦ ⟨_,M i,C i,rfl,em i,ec i⟩⟩
  obtain ⟨_,code,ok⟩ := both
  choose d M C eq em ec using ok
  have data : Binary src (fun i ↦ .pair (OddPivot.input (M i)) (SignTable.source (C i))) :=
    actCongr code eq
  exact ⟨d,M,C,arg.fst.pair data.fst,data.snd,em,ec⟩

end GroupOptimization.GeneralDeltaIP.Paper.S4.Pruning
