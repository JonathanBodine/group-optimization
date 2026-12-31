import GeneralDeltaChallenges.RegularSearch
import GeneralDeltaIP.RegularRequest.Results
import GeneralDeltaIP.RegularShoreCode.Results
import GeneralDeltaIP.RegularPiece.Results

/-! # Testing a lower regularity budget on both square shore presentations -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.RecoverRegular

open GroupSFM GroupSFM.Machine GroupConstrainedIP Certificates BinaryCode Binary
open TrimodularIP.Margin TrimodularIP.Program
open scoped Classical

private theorem unpack {n b h : ℕ} {U : Space n} {v : Value}
    (ans : output U b h v) :
    ∃ (t : Bool) (w : Value), v = .pair (.bit t) w ∧
      (t = false → ¬ regularCost U ≤ b) ∧
      (t = true → ∃ B, close U h B ∧ w = matrix B) := by
  rcases ans with ⟨no,rfl⟩ | ⟨B,ok,rfl⟩
  · exact ⟨false,_,rfl,fun _ ↦ no,fun h ↦ by contradiction⟩
  exact ⟨true,_,rfl,fun h ↦ by contradiction,fun _ ↦ ⟨B,ok,rfl⟩⟩

variable {b h : ℕ} {Ω : Type} {src : Ω → Value} {n : Ω → ℕ}
    {A D : ∀ i, Mat (n i)} {S : ∀ i, Finset (Fin (n i))}

private theorem tryShore (solve : At b h) (arg : Binary src (fun i ↦ query (A i) (S i)))
    (mat : Binary src (fun i ↦ matrix (D i)))
    (side : ∀ i, space (D i) = upper (space (A i)) (S i) ∨
      space (D i) = lower (space (A i)) (S i)) :
    ∃ (C : Ω → Prop) (B : ∀ i : {i // C i}, Mat (n i.val)),
      Binary src (fun i ↦ .bit (decide (C i))) ∧
      Binary (src ∘ Subtype.val) (fun i ↦ matrix (B i)) ∧
      (∀ i, piece (space (A i.val)) (S i.val) (h + order (space (A i.val)) (S i.val))
        (space (B i))) ∧ ∀ i, ¬ C i → ¬ regularCost (space (D i)) ≤ b := by
  obtain ⟨_,_,_,run⟩ := solve
  have size := indexBound arg.fst.snd.fst
  have data := arg.fst.fst.pair (arg.fst.snd.fst.pair mat)
  obtain ⟨v,dat,ok⟩ := subroutine data (size.add size) fun i ↦ run (D i)
  choose t w eq no yes using fun i ↦ unpack (ok i)
  have raw := (show Binary src v from dat).congr eq
  choose B good enc using fun i : {i // t i = true} ↦ yes i.val i.property
  refine ⟨fun i ↦ t i = true,fun i ↦ up (B i) (S i.val),raw.fst.congr (fun _ ↦ by simp),
    ?_,?_,fun i h ↦ no i (Bool.eq_false_iff.mpr h)⟩
  · have rows := (raw.snd.pull Subtype.val).congr enc
    exact Binary.map (arg.fst.fst.pull Subtype.val) (rows.pair (arg.snd.pull Subtype.val))
      fun _ v ↦ (shoreCode v.fst v.snd).1
  intro i
  rw [(shoreMatrices _ _).1]
  apply sectionPiece _ _ _ (good i).1
  have cost := (good i).2
  rcases side i.val with he|he
  · exact .inl (he ▸ cost)
  exact .inr (he ▸ cost)

theorem smallerStep : SmallerStep := by
  intro b h solve
  apply finishRequest
  intro Ω src n A S arg _
  have hi := Binary.map arg.fst.fst (arg.fst.snd.snd.pair arg.snd)
    fun _ x ↦ (shoreCode (B := A) (S := S) x.fst x.snd).1
  have lo := Binary.map arg.fst.fst (arg.fst.snd.snd.pair arg.snd)
    fun _ x ↦ (shoreCode (B := A) (S := S) x.fst x.snd).2
  have yes : Binary src (fun _ ↦ .bit true) := Act.bool arg.fst.snd.fst true
  have no : Binary src (fun _ ↦ .bit false) := Act.bool arg.fst.snd.fst false
  obtain ⟨C,B,test,mat,good,miss⟩ := tryShore solve arg hi
    (fun i ↦ .inl (shoreMatrices (A i) (S i)).1)
  refine Procedure.branch (C := C) test ?_ ?_
  · exact ((yes.pull Subtype.val).pair mat).result fun i ↦ .inr ⟨_,good i,rfl⟩
  obtain ⟨D,W,test',mat',good',miss'⟩ := tryShore solve arg lo
    (fun i ↦ .inr (shoreMatrices (A i) (S i)).2)
  let rest := fun i : {i // ¬ C i} ↦ i.val
  refine Procedure.branch (C := fun i ↦ D (rest i)) (test'.pull rest) ?_ ?_
  · let pick := fun i : {i // D (rest i)} ↦ (⟨rest i.val,i.property⟩ : {i // D i})
    exact ((yes.pull (Subtype.val ∘ pick)).pair (mat'.pull pick)).result fun i ↦
      .inr ⟨_,good' (pick i),rfl⟩
  refine ((no.pair no).pull (rest ∘ Subtype.val)).result fun i ↦ .inl ⟨?_,rfl⟩
  have upperMiss := miss _ i.val.property
  have lowerMiss := miss' _ i.property
  rw [(shoreMatrices _ _).1] at upperMiss
  rw [(shoreMatrices _ _).2] at lowerMiss
  exact fun ok ↦ ok.elim upperMiss lowerMiss

end GroupOptimization.GeneralDeltaIP.RecoverRegular
