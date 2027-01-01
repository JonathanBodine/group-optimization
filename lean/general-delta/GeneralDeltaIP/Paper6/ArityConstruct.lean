import GeneralDeltaIP.Paper6.ArityMasks

/-! # From the normalized block to a complete profile by a single binary algorithm -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Paper.S6.Arity.Local

open Finset Matrix Module Binary Function Block
open Polyhedra Schur PortMinor PortSign Clique Relations
open scoped Classical

variable {h m n : ℕ} {B : Input h m n}

open GroupSFM GroupSFM.Machine GroupConstrainedIP Certificates
open TrimodularIP.Program TrimodularIP.Margin
open Number
open PathTest (points graph)

namespace Program

variable {Ω : Type} {E : Env Ω} {src : Ω → Value} {h n m v : Ω → ℕ}
  {B : ∀ i, Input (h i) (m i) (n i)}

open private reduceCode from GeneralDeltaIP.PortBlockProgram.Results

abbrev Profile {h m n : ℕ} (B : Input h m n) (v : ℕ) := Plan B (names m n) v

def profile {h m n v : ℕ} {B : Input h m n} (R : Profile B v) :=
  Value.pair (Shore.masks R.S) (.pair (Shore.blocks R.S R.D) (graph R.a R.z))

theorem construct (arg : Binary src (fun i ↦ (B i).data))
    (r : ∀ i, (B i).Ready) (large : ∀ i, 3 ≤ m i) :
    ∃ (v : Ω → ℕ) (R : ∀ i, Profile (B i) (v i)), Binary src (fun i ↦ profile (R i)) := by
  have seed := arg.fst.fst
  have mat : Binary src (fun i ↦ .integerMatrix (H (B i))) :=
    Binary.map seed arg fun _ data ↦ boardCode (B := B) data
  have anchors : Binary src (fun i ↦ .mask (Number.K (m i) (n i))) :=
    Binary.map seed arg fun _ data ↦ anchorCode data.snd.len data.fst.snd.fst
  have width : Binary src (fun i ↦ .idx (Number.count (m i) (n i))) := anchors.len
  have cap (i) := (r i).one (names (m i) (n i))
  obtain ⟨A,enc,span⟩ := reduceCode (H := fun i ↦ H (B i)) seed width mat
    fun i ↦ le_antisymm (Cap.rho_le_iff.mpr (cap i).1) (Cap.rho_pos _)
  obtain ⟨q,p,code,good⟩ := partitionCode (A := A)
    (K := fun i ↦ Number.K (m i) (n i)) (bitData_iff.mpr (seed.pair (width.pair enc)))
    (bitData_iff.mpr anchors)
  have controlled (i) : (B i).Controlled (back (p i)) := by
    have up := good i
    rw [span] at up
    unfold H at up
    rw [(cap i).2] at up
    exact (B i).controlled up
  let P := fun i ↦ sets (B i) (p i)
  have masks : Binary src (fun i ↦ Shore.masks (P i)) :=
    Binary.map seed (arg.fst.snd.fst.pair (bitData_iff.mp code).snd) fun _ h ↦
      masksCode (B := B) (p := p) h.fst h.snd
  obtain ⟨S,s,D,v,a,z,out,correct⟩ := Path.articulate (P := P) (H := fun i ↦ H (B i))
    (bitData_iff.mpr (seed.pair (width.pair mat))) (bitData_iff.mpr masks)
    (fun i ↦ Plan.supported (r i) (large i) _ (controlled i))
  exact ⟨v,fun i ↦ ⟨r i,large i,_,S i,s i,D i,a i,z i,correct i⟩,bitData_iff.mp out⟩

end Program

end GroupOptimization.GeneralDeltaIP.Paper.S6.Arity.Local
