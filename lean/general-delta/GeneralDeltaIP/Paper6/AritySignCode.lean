import GeneralDeltaIP.Paper6.ArityTension

/-! # Compiling the incidence rows and orienting an unsigned graph -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Paper.S6.Arity.Local

open Finset Matrix Module Binary Function Block
open Polyhedra Schur PortMinor PortSign Clique Relations
open scoped Classical

variable {h m n : ℕ} {B : Input h m n}

open GroupSFM GroupSFM.Machine GroupConstrainedIP Certificates
open TrimodularIP.Program TrimodularIP.Margin
open Replication Saturation PortMap DisplayTree Subdivision PathTest
namespace Path

variable {Ω : Type} {E : Env Ω} {src : Ω → Value} {k r v : Ω → ℕ}
  {H : ∀ i, Mat ℤ (r i) (k i)} {a z : ∀ i, Fin (k i) → Fin (v i)}

theorem voltageCode (data : SP E (fun i ↦ graph (a i) (z i))) :
    SP E (fun i ↦ .integerMatrix (volts (a i) (z i))) := by
  refine data.fst.vec fun _ l j ↦ ?_
  refine (data.snd.fst.len.pull l).vector fun D t b ↦ ?_
  have p := ((data.snd.fst.pull l).pull t).get (i := fun i ↦ i.2) b
  have q := ((data.snd.snd.pull l).pull t).get (i := fun i ↦ i.2) b
  have x := (((j.pull t).eqFin q).ite (Run.oneQ D) (Run.zeroQ D)).congr
    fun _ ↦ (apply_ite Value.rat _ (1:ℚ) 0).symm
  have y := (((j.pull t).eqFin p).ite (Run.oneQ D) (Run.zeroQ D)).congr
    fun _ ↦ (apply_ite Value.rat _ (1:ℚ) 0).symm
  refine (x.subQ y).congr fun i ↦ ?_
  simp [volts]

theorem swapCode {X : ∀ i, Set (Fin (k i))} (A : SP E (fun i ↦ points (a i)))
    (Z : SP E (fun i ↦ points (z i))) (mask : SP E (fun i ↦ .mask (X i).toFinset)) :
    SP E (fun i ↦ points (swap (a i) (z i) (X i))) := by
  refine mask.len.vec fun _ l j ↦ ?_
  have p := (A.pull l).get (i := fun i ↦ i.2) j
  have q := (Z.pull l).get (i := fun i ↦ i.2) j
  refine (((mask.pull l).mem j).ite q p).congr fun i ↦ ?_
  by_cases h : i.2 ∈ X i.1 <;> simp [swap,h]

theorem orient (data : SP E (fun i ↦ graph (a i) (z i)))
    (rows : SP E (fun i ↦ .integerMatrix (H i)))
    (cap : ∀ i, Cap.rho (Cap.rowSpace (H i)) ≤ 1)
    (view : ∀ i, modTwo (Cap.rowSpace (H i)) = tension F (a i) (z i)) :
    ∃ (u v' : ∀ i, Fin (k i) → Fin (v i)), SP E (fun i ↦ graph (u i) (v' i)) ∧
      ∀ i, Cap.rowSpace (H i) = tension ℚ (u i) (v' i) := by
  let A := fun i ↦ volts (a i) (z i)
  have mat := voltageCode (a := a) (z := z) data
  obtain ⟨X,mask,agree⟩ := PortSign.locate (A := H) (B := A) (C := H) (D := A)
    data.snd.fst.len rows mat rows mat (fun i ↦ by
      obtain ⟨x,s⟩ := signing _ _ (cap i) (view i)
      exact ⟨x,s,s⟩)
  have u := swapCode (a := a) (z := z) (X := X) data.snd.fst data.snd.snd mask
  have w := swapCode (a := z) (z := a) (X := X) data.snd.snd data.snd.fst mask
  exact ⟨_,_,data.fst.both (u.both w),fun i ↦ signed (agree i).1⟩

end Path

end GroupOptimization.GeneralDeltaIP.Paper.S6.Arity.Local
