import GeneralDeltaIP.BitPrograms.Results
import GeneralDeltaIP.RegularEnforce.Coverage
import GeneralDeltaIP.SparseRepair.Basic
import GeneralDeltaIP.SignFinish.Results
import GroupOptimization.Minimization.Selection

/-! # Selecting a small set of pins enforcing the terminal equations -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.RecoverRegular

open Finset GroupSFM GroupSFM.Machine GroupConstrainedIP BinaryCode Binary Stable
open TrimodularIP.Margin
open scoped Classical

variable {n h : ℕ} {A B : Mat n}

private def candidate (B : Mat n) (k : ℕ) (j : Fin ((n+1)^k)) :=
  down B (smallSet (Numbering.fin n) k j)ᶜ

private theorem spaceCandidate (B : Mat n) (k : ℕ) (j : Fin ((n+1)^k)) :
    space (candidate B k j) = pin (space B) (smallSet (Numbering.fin n) k j) := by
  rw [candidate,(shoreMatrices _ _).2]
  ext x
  simp only [mem_lower,mem_pin,Finset.mem_compl,not_not]

private theorem candidateClose (ok : close (space A) h B) (j : Fin ((n+1)^(3*h))) :
    close (space A) (4*h) (candidate B (3*h) j) := by
  rw [close,spaceCandidate]
  refine ⟨ok.1.pin _,?_⟩
  let S := smallSet (Numbering.fin n) (3*h) j
  have card : S.card ≤ 3*h := smallSet_card _ _ _
  have left := deficit_pin_le (space A) (space B) S
  have right := deficit_mono (pin_le (space B) S) (space A)
  have bound := ok.2
  change codimSum (space A) (pin (space B) S) ≤ 4*h
  unfold codimSum at bound ⊢
  omega

private theorem candidateExists (ok : close (space A) h B) :
    ∃ j, Covers 3 (space A) (space (candidate B (3*h) j)) := by
  let F := {f : (Fin n → ZMod 2) →ₗ[ZMod 2] ZMod 2 |
    SparseEquation 3 f ∧ space A ≤ LinearMap.ker f}
  obtain ⟨S,card,_,_,all,_⟩ := sparseRepair (space A) (space B) 3 F ok.1 (fun _ p ↦ p)
  have bound : deficit (space B) (space A) ≤ h := (Nat.le_add_left _ _).trans ok.2
  obtain ⟨j,eq⟩ := smallSet_covers (Numbering.fin n) (3*h) S
    (card.trans (Nat.mul_le_mul_left 3 bound))
  change Fin ((n+1)^(3*h)) at j
  refine ⟨j,?_⟩
  rw [spaceCandidate,eq]
  exact fun f sparse valid ↦ all f ⟨sparse,valid⟩

private theorem candidateCode (k : ℕ) {Ω : Type} {E : Env Ω} {n : Ω → ℕ}
    {B : ∀ i, Mat (n i)} {j : ∀ i, Fin ((n i+1)^k)}
    (data : SP E (fun i ↦ matrix (B i))) (idx : SP E (fun i ↦ .idx (j i).val)) :
    SP E (fun i ↦ matrix (candidate (B i) k (j i))) := by
  have mask := smallMaskCode k (a := j) data.len idx
  have other : SP E (fun i ↦ .mask (smallSet (Numbering.fin (n i)) k (j i))ᶜ) := by
    refine mask.len.mask fun _ l u ↦ ?_
    exact ((mask.pull l).mem u).neg.iff fun _ ↦ Finset.mem_compl.symm
  exact (shoreCode data other).2

theorem enforce : Enforce := by
  intro h Ω src n A B input mat ok
  have arg := bitData_iff.mp input
  have data := bitData_iff.mp mat
  let R := fun i j ↦ Covers 3 (space (A i)) (space (candidate (B i) (3*h) j))
  have existsGood (i) : ∃ j, R i j := candidateExists (ok i)
  let choice := fun i ↦ Machine.pick (existsGood i)
  have result : Binary src (fun i ↦ matrix (candidate (B i) (3*h) (choice i))) := by
    refine Binary.map arg.fst (arg.snd.snd.pair data) fun E input ↦ ?_
    have count := smallCount (3*h) input.snd.len
    refine candidateCode (3*h) (j := choice) input.snd ?_
    refine count.selectIndex (R := R) existsGood fun D l j ↦ ?_
    have c := candidateCode (3*h) (E := D) (n := fun i ↦ n i.1) (B := fun i ↦ B i.1)
      (j := fun i ↦ i.2) (input.snd.pull l) j
    exact (coverageCode 3 (input.fst.pull l) c).iff fun _ ↦ Iff.rfl
  exact result.result fun i ↦ ⟨_,candidateClose (ok i) (choice i),
    Machine.pick_spec (existsGood i),rfl⟩

end GroupOptimization.GeneralDeltaIP.RecoverRegular
