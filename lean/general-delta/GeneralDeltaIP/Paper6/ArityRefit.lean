import GeneralDeltaIP.Paper6.ArityLabelCode

/-! # One local chart program, run independently over all physical shores -/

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

open Draw

def Refit {h m n v : ℕ} {B : Input h m n} (R : Profile B v) (j : Fin n)
    (U : Wing v (R.width j)) :=
  let i := names m n (Input.physical m j)
  U.Valid ∧ ∀ x y, U.realizes x y ↔ y - field R.S R.D R.a R.z x i ∈
    Cap.rowSpace (R.D i).T

variable {R : ∀ i, Profile (B i) (v i)}

theorem refit {j : ∀ i, Fin (n i)}
    (seed : Binary src (fun _ ↦ Seed.seed true)) (args : Binary src (fun i ↦ incoming (R i) (j i))) :
    ∃ U : ∀ i, Wing (v i) ((R i).width (j i)),
      Binary src (fun i ↦ .pair (points ((R i).label (j i))) (U i).data) ∧
      ∀ i, Refit (R i) (j i) (U i) := by
  let d := fun i ↦ names (m i) (n i) (Input.physical (m i) (j i))
  obtain ⟨U,out,spec⟩ := wingCode (B := fun i ↦ (R i).D (d i))
    (u := fun i ↦ port (R i).z (d i)) (w := fun i ↦ port (R i).a (d i))
    (bitData_iff.mpr seed) (bitData_iff.mpr args.snd.fst)
    (bitData_iff.mpr args.snd.snd.fst) (bitData_iff.mpr args.snd.snd.snd)
    (fun i ↦ ((R i).result.valid _).1) (fun i ↦ allowedAt (R i).result _)
    (fun i ↦ onto (R i).result _)
  exact ⟨U,args.fst.pair (bitData_iff.mp out),spec⟩

theorem family (seed : Binary src (fun _ ↦ Seed.seed true))
    (dim : Binary src (fun i ↦ .idx (n i))) (data : Binary src (fun i ↦ profile (R i))) :
    ∃ U : ∀ i, ∀ j, Wing (v i) ((R i).width j),
      Binary src (fun i ↦ .vec (n i) fun j ↦
        .pair (points ((R i).label j)) (U i j).data) ∧
      ∀ i j, Refit (R i) j (U i j) := by
  let d := Binary.arg (fun i : Steps n ↦ src i.1) (fun i ↦ .idx i.2.val)
  have k := d.fst.seq (seed.pull Sigma.fst)
  have arg := d.fst.seq (data.pull Sigma.fst)
  have ins : Binary _ (fun i : Steps n ↦ incoming (R i.1) i.2) :=
    Binary.map k (arg.pair d.snd) fun E h ↦
      incomingCode (Ω := Steps n) (E := E) (B := fun i ↦ B i.1)
        (R := fun i ↦ R i.1) (j := fun i ↦ i.2) h.fst h.snd
  obtain ⟨U,words,ok⟩ := refit (Ω := Steps n) (B := fun i ↦ B i.1)
    (R := fun i ↦ R i.1) (j := fun i ↦ i.2) k ins
  exact ⟨fun i j ↦ U ⟨i,j⟩, Binary.tab dim words,fun i j ↦ ok ⟨i,j⟩⟩

end Program

end GroupOptimization.GeneralDeltaIP.Paper.S6.Arity.Local
