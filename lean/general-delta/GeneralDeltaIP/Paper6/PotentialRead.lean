import GeneralDeltaIP.Paper6.PotentialRound

/-! # The search does not see labels or the target -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Paper.S6.Potential

open Finset Matrix Stable Stable.Box
open Stable.Clause (Literal)
open GroupSFM GroupSFM.Machine GroupConstrainedIP
open scoped Classical

open TrimodularIP.Margin

variable {Ω : Type} {src : Ω → Value} {E : Env Ω} {n : Ω → ℕ}
    {C : ∀ i, Stable.Box.System (Fin (n i))}
    {t w : ∀ i, Fin (n i) → ℤ} {r : ℕ}

def encode {n : ℕ} (X : Candidates n) := Value.list Result.encode X

theorem readCode {S : ∀ i, Finset (Fin (Clause.points (n i)).n)}
    (floors : SP E (fun i ↦ .integerVector (Stable.Box.floor (t i))))
    (out : SP E (fun i ↦ (Numbering.fin (Clause.points (n i)).n).bits (S i))) :
    SP E (fun i ↦ (read (t i) (S i)).encode) := by
  let Y := fun i ↦ pushSet (Clause.points (n i)) (S i)
  have a : SP E (fun i ↦ (Clause.points (n i)).bits (Y i)) :=
    out.congr fun i ↦ (pushBits ..).symm
  have b : SP E (fun i ↦ .mask (univ.filter fun j ↦ Clause.read (Y i) j = true)) := by
    have h := Clause.readCode floors.len a
    simp_rw [bits_mask] at h
    exact h
  refine (Clause.completeCode floors.len a).both (Q := fun _ _ ↦ True) ?_
  refine floors.len.vec fun D l j ↦ ?_
  have p := (floors.pull l).get (i := fun i ↦ i.2) j
  have test := (b.pull l).mem (i := fun i ↦ i.2) j
  refine (test.ite (p.addQ (Run.oneQ D)) p).congr fun i ↦ ?_
  cases h : Clause.read (Y i.1) i.2 <;>
    simp [read,Stable.Box.choose,option,Y] at h ⊢ <;> simp [h]

theorem ask
    (seed : Binary src (fun _ ↦ Seed.seed true))
    (arg : Binary src (fun i ↦ data (C i)))
    (cost : Binary src (fun i ↦ .integerVector (w i)))
    (gridData : Binary src (fun i ↦ .integerVector (t i))) :
    Binary src (fun i ↦ Stable.input (Clause.numbered (rounding (C i) (t i)))
      (Clause.domain (rounding (C i) (t i))) (Clause.prices (w i))) := by
  have graph := roundingCode seed arg gridData
  let A := fun i ↦ rounding (C i) (t i)
  let G := fun i ↦ Clause.numbered (A i)
  let U := fun i ↦ Clause.domain (A i)
  let W := fun i ↦ Clause.prices (w i)
  have request : Binary src (fun i ↦ Stable.input (G i) (U i) (W i)) := by
    refine Binary.map seed (seed.pair (graph.pair cost)) fun D a ↦ ?_
    have size : SP D (fun i ↦ .idx (n i)) := a.snd.snd.len
    have adj := Clause.graphCode (C := A) size a.snd.fst.snd
    have act := Clause.activeCode (C := A) size a.snd.fst.fst
    have pr := Clause.pricesCode (w := w) a.snd.snd
    simp only [G,U,W,Stable.input,Clause.domain,Clause.numbered,indexGraph_eq,indexBits]
    exact a.fst.both (adj.both (act.both pr))
  exact request

theorem decode {Y : ∀ i, Shelf.Sets (Clause.points (n i)).n}
    (seed : Binary src (fun _ ↦ Seed.seed true))
    (floors : Binary src (fun i ↦ .integerVector (Stable.Box.floor (t i))))
    (out : Binary src (fun i ↦ Shelf.enc (Y i))) :
    Binary src (fun i ↦ encode ((Y i).map (read (t i)))) := by
  refine Binary.map seed (floors.pair out) fun D a ↦ ?_
  refine Run.listMap (x := Y) (e := fun i ↦ (Numbering.fin (Clause.points (n i)).n).bits)
    (f := fun i ↦ read (t i)) (d := fun i ↦ @Result.encode (n i)) a.snd ?_
  intro F h b
  exact readCode (E := F) (n := fun i ↦ n i.1) (S := fun i ↦ (Y i.1).get i.2)
    (t := fun i ↦ t i.1) (a.fst.pull h) b

theorem menu (g d : ℕ)
    (seed : Binary src (fun _ ↦ Seed.seed true))
    (arg : Binary src (fun i ↦ data (C i)))
    (cost : Binary src (fun i ↦ .integerVector (w i)))
    (gridData : Binary src (fun i ↦ .integerVector (t i)))
    (pack : ∀ i, Clause.Packing (signs (C i)) r) :
    ∃ X : ∀ i, Candidates (n i), (∀ i, Includes g d (C i) (w i) (t i) (X i)) ∧
      Binary src (fun i ↦ encode (X i)) := by
  have floors := floorCode seed gridData
  let A := fun i ↦ rounding (C i) (t i)
  let G := fun i ↦ Clause.numbered (A i)
  let U := fun i ↦ Clause.domain (A i)
  let W := fun i ↦ Clause.prices (w i)
  have request := ask (C := C) (w := w) (t := t) seed arg cost gridData
  have packing (i) : Pack (G i) (U i) r :=
    indexPack _ (Clause.preserve _ r (retainPacking _ _ r (pack i)))
  obtain ⟨X,hX,code⟩ := Shelf.search g d r (G := G) (A := U) (w := W) request packing
  obtain ⟨Y,hit,valid,out⟩ := Shelf.legalize (G := G) (A := U) (w := W) request hX code
  refine ⟨fun i ↦ (Y i).map (read (t i)),fun i ↦ round (C := C i) (t := t i) (w := w i) (hit i) (valid i),?_⟩
  exact decode (t := t) (Y := Y) seed floors out

end GroupOptimization.GeneralDeltaIP.Paper.S6.Potential
