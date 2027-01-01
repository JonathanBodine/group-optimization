import GeneralDeltaIP.AstraApprox.Orientation

/-! # Theorem B. A center step costs at most a constant times the defect. -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Astra.Approx.Hub

open Matrix IP GroupConstrainedIP GroupSFM GroupSFM.Machine
open scoped Classical

open Finset Module Function Binary Saturation DisplayTree Shore
open Terminals (Frame)
open Replication PortMinor PortMap
open PortChart (Bin)
open GroupConstrainedIP.Certificates TrimodularIP.Program TrimodularIP.Margin
open Assembly Packing BinaryCode


variable {n r m b k g : ℕ} {L : Rational n} {V W : Space n} {S T : Shore.Family n}

variable {Ω : Type} {src : Ω → Value} {n r a m g : Ω → ℕ}
    {H : ∀ i, Matrix (Fin (r i)) (Fin (n i)) ℤ}
    {A : ∀ i, Matrix (Fin (a i)) (Fin (n i)) ℤ}

def rate := scale * 6

def finalFrame {n : ℕ} (L : Rational n) (d : ℕ) (z : Value) :=
  ∃ (p : Bool) (F : Frame n) (q : ℕ), z = .pair (.bit p) F.encode ∧
    q ≤ rate * d ∧ nearFrame (polar p L) q F

theorem center {b k : Ω → ℕ} {B : ∀ i, SignedTree (n i) (b i) (k i)}
    {u : ∀ i, Fin (b i)} {home : ∀ i, Fin (n i) → Fin (b i)}
    (arg : Binary src (fun i ↦ RecoverRegular.capSource (H i)))
    (mat : Binary src (fun i ↦ .integerMatrix (A i)))
    (tree : Binary src (fun i ↦ (B i).encode)) (key : Binary src (fun i ↦ .idx (u i).val))
    (model : ∀ i, Model (A i) (B i)) (own : ∀ i, Owns (B i) (home i))
    (ok : ∀ i, DisplayTree.ready (Cap.rowSpace (H i)) (Binary.rowSpace (A i)) (B i) (home i) (u i))
    (pos : ∀ i, 0 < defect (Cap.rowSpace (H i)) (Binary.rowSpace (A i))) :
    Procedure src (fun i ↦ finalFrame (Cap.rowSpace (H i))
      (defect (Cap.rowSpace (H i)) (Binary.rowSpace (A i)))) := by
  let S i := district (B i) (home i) (u i)
  have sets : Binary src (fun i ↦ masks (S i)) :=
    Binary.map arg.fst ((arg.snd.fst.pair tree).pair key) fun _ h ↦
      districtCode (S := B) (home := home) (u := u) own h.fst.fst h.fst.snd h.snd
  let p i := flipped (B i) (u i)
  let w i := discarded (B i) (u i)
  have tag : Binary src (fun i ↦ .pair (.bit (p i)) (.bit (w i))) :=
    Binary.map arg.fst (tree.pair key) fun _ d ↦ modeCode (B := B) (u := u) d.fst d.snd
  obtain ⟨s,K,code,eq⟩ := orientL (H := H) (p := p) arg tag.fst
  let V i := (A i).map (Int.castRingHom Bin)
  let C i := integerCopy (reorient (p i) (w i) (V i))
  have bin := parityMatrix arg.fst mat
  have comp : Binary src (fun i ↦ .integerMatrix (C i)) :=
    Binary.map arg.fst (arg.snd.fst.pair (bin.pair tag)) fun _ d ↦
      reorientCode (M := V) (p := p) (w := w) d.fst d.snd.fst d.snd.snd
  let g i := 6 * defect (Cap.rowSpace (H i)) (Binary.rowSpace (A i))
  have run := refineFrame (g := g) (H := K) (A := C) (S := S) code comp sets
    (fun i ↦ by
      unfold C
      rw [eq,reorientSpace]
      exact choosePlot (model i) (own i) (ok i) (pos i))
  obtain ⟨_,out,good⟩ := Procedure.iff_binary.mp run
  refine (tag.fst.pair out).result fun i ↦ ?_
  obtain ⟨F,q,e,bound,valid⟩ := good i
  rw [eq] at valid
  rw [e]
  exact ⟨p i,F,q,rfl,by rw [rate,mul_assoc]; exact bound,valid⟩

end GroupOptimization.GeneralDeltaIP.Astra.Approx.Hub
