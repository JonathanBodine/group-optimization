import GeneralDeltaIP.AstraApprox.Frame
import GeneralDeltaIP.DisplaySingle.Results

/-! # Theorem B. Reading orientation and the exceptional case from the signed tree. -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Astra.Approx.Hub

open Matrix IP GroupConstrainedIP GroupSFM GroupSFM.Machine
open scoped Classical

open Finset Module Function Binary Saturation DisplayTree Shore
open Terminals (Frame)
open Replication PortMinor PortMap
open PortChart (Bin)
open GroupConstrainedIP.Certificates TrimodularIP.Program TrimodularIP.Margin
open Assembly Packing
open private dualInput from GeneralDeltaIP.DisplayRational.Results


variable {n r m b k g : ℕ} {L : Rational n} {V W : Space n} {S T : Shore.Family n}

variable {Ω : Type} {src : Ω → Value} {n r a m g : Ω → ℕ}
    {H : ∀ i, Matrix (Fin (r i)) (Fin (n i)) ℤ}
    {A : ∀ i, Matrix (Fin (a i)) (Fin (n i)) ℤ}

variable {b k : Ω → ℕ} {B : ∀ i, SignedTree (n i) (b i) (k i)}
    {u : ∀ i, Fin (b i)} {p w : Ω → Bool}

def modeTag {n b k : ℕ} (B : SignedTree n b k) (u : Fin b) : ℕ :=
  match B.display u with
  | .graphic .. => 0
  | .cographic .. => 1
  | .matrix .. => 2

theorem modeCode {E : Env Ω} (tree : SP E (fun i ↦ (B i).encode))
    (key : SP E (fun i ↦ .idx (u i).val)) :
    SP E (fun i ↦ .pair (.bit (flipped (B i) (u i))) (.bit (discarded (B i) (u i)))) := by
  have data := (tree.snd.get (i := u) key).fst
  have shape (i) : ∃ y, Value.signedDisplay ((B i).display (u i)) =
      .pair (.idx (modeTag (B i) (u i))) y := by
    unfold modeTag
    cases (B i).display (u i) <;> exact ⟨_,rfl⟩
  choose v h using shape
  have tag := (data.congr h).fst
  refine ((tag.eq (Run.const E 1)).both (tag.eq (Run.const E 2))).congr fun i ↦ ?_
  unfold modeTag flipped discarded
  cases (B i).display (u i) <;> rfl

def integerCopy {n : ℕ} (M : Matrix (Fin n) (Fin n) Bin) :=
  M.map fun x ↦ (if x ≠ 0 then 1 else 0 : ℤ)

theorem integerCopyCode {E : Env Ω} {M : ∀ i, Matrix (Fin (n i)) (Fin (n i)) Bin}
    (h : SP E (fun i ↦ BinaryCode.matrix (M i))) :
    SP E (fun i ↦ .integerMatrix (integerCopy (M i))) := by
  refine h.len.vec fun _ l j ↦ ?_
  have row := (h.pull l).get (i := fun i ↦ i.2) j
  refine row.len.vector fun F p t ↦ ?_
  have entry := (row.pull p).get (i := fun i ↦ i.2) t
  exact (entry.ite (Run.oneQ F) (Run.zeroQ F)).congr fun i ↦ by
    simp [integerCopy,apply_ite Value.rat]

theorem integerCopySpace {n : ℕ} (M : Matrix (Fin n) (Fin n) Bin) :
    Binary.rowSpace (integerCopy M) = BinaryCode.space M := by
  have eq : (integerCopy M).map (Int.castRingHom Bin) = M := by
    ext i j
    change ((if M i j ≠ 0 then 1 else 0 : ℤ) : Bin) = _
    exact (by decide : ∀ v : Bin, ((if v ≠ 0 then 1 else 0 : ℤ) : Bin) = v) _
  rw [Binary.rowSpace,eq]
  rfl

open BinaryCode

def reorient {n a : ℕ} (p w : Bool) (M : Matrix (Fin a) (Fin n) Bin) :=
  if w then (0 : Matrix (Fin n) (Fin n) Bin) else if p then checks M else table M

theorem bitTest {E : Env Ω} (b : SP E (fun i ↦ .bit (p i))) :
    SP E (fun i ↦ .bit (decide (p i = true))) :=
  b.congr fun i ↦ by simp

theorem reorientCode {E : Env Ω} {M : ∀ i, Matrix (Fin (a i)) (Fin (n i)) Bin}
    (dim : SP E (fun i ↦ .idx (n i))) (mat : SP E (fun i ↦ matrix (M i)))
    (tag : SP E (fun i ↦ .pair (.bit (p i)) (.bit (w i)))) :
    SP E (fun i ↦ .integerMatrix (integerCopy (reorient (p i) (w i) (M i)))) := by
  have zero : SP E (fun i ↦ matrix (0 : Matrix (Fin (n i)) (Fin (n i)) Bin)) := by
    refine dim.vec fun _ l _ ↦ (dim.pull l).vec fun F _ _ ↦ ?_
    exact (Run.no F).congr fun i ↦ by simp
  apply integerCopyCode
  refine ((bitTest tag.snd).ite zero ((bitTest tag.fst).ite (dualCode dim mat) (tableCode dim mat))).congr fun i ↦ ?_
  cases p i <;> cases w i <;> simp [reorient]

theorem reorientSpace {n a : ℕ} (p w : Bool) (M : Matrix (Fin a) (Fin n) Bin) :
    Binary.rowSpace (integerCopy (reorient p w M)) = oriented p w (space M) := by
  rw [integerCopySpace,reorient,oriented]
  split
  · simp [space]
  split
  · exact BinaryCode.dual _
  exact (sweep _).2

theorem orientL (arg : Binary src (fun i ↦ RecoverRegular.capSource (H i)))
    (flip : Binary src (fun i ↦ .bit (p i))) :
    ∃ (s : Ω → ℕ) (K : ∀ i, Matrix (Fin (s i)) (Fin (n i)) ℤ),
      Binary src (fun i ↦ RecoverRegular.capSource (K i)) ∧
      ∀ i, Cap.rowSpace (K i) = polar (p i) (Cap.rowSpace (H i)) := by
  have build : Computes (binaryEnv src) (fun i y ↦
      ∃ (s : ℕ) (K : Matrix (Fin s) (Fin (n i)) ℤ),
        y = OddPivot.input K ∧ Cap.rowSpace K = polar (p i) (Cap.rowSpace (H i))) := by
    refine Gain.Reading.Core.chooseAct arg.fst (flip.pair arg.snd) fun _ a ↦ ?_
    obtain ⟨K,out,eq⟩ := dualInput (H := H) a.snd
    refine ⟨_,(bitTest a.fst).ite out a.snd,fun i ↦ ?_⟩
    by_cases h : p i = true
    · exact ⟨_,K i,ite_eq_left h,(eq i).trans (by simp [polar,h])⟩
    exact ⟨_,H i,ite_eq_right h,by simp [polar,h]⟩
  obtain ⟨_,code,spec⟩ := build
  choose s K eq valid using spec
  exact ⟨s,K,arg.fst.pair (actCongr code eq),valid⟩

end GroupOptimization.GeneralDeltaIP.Astra.Approx.Hub
