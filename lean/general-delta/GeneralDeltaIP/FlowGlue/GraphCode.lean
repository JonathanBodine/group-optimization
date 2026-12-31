import GeneralDeltaIP.FlowGlue.SlotCode

/-! # Building the incidence matrix and right hand side -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Flow.Tables.Glue

open Finset Matrix GroupSFM GroupSFM.Machine FlowPrivate Terminals ResiduePatterns
open FlowScalar Cone Terrain.Sorted.Farm
open scoped Classical
open GroupConstrainedIP Certificates TrimodularIP.Margin
open private addressCode locate from GeneralDeltaIP.FarmLP.Numbering

variable {Ω : Type} {src : Ω → Value} {F : Env Ω} {n s p : Ω → ℕ}
    {D : ∀ i, Fin (s i) → Gadget} {A : ∀ i, Fin (s i) → Path (n i)}
    {L : ∀ i, Labelling.{0} (p i)} {T : ∀ i, Fin (s i) → Menu (L i).G}
    {j : ∀ i, Fin (s i)} {d : ∀ i, Fin (n i) → ℤ}

theorem graphProgram (P : ∀ i, Setup (A i) (D i))
    (num : SP F (fun i ↦ .idx (n i))) (h : SP F (fun i ↦ data (D i)))
    (ha : SP F (fun i ↦ paths (A i))) :
    SP F (fun i ↦ graphCode (P i).graph) := by
  have len := lenCode num h
  refine len.both (edgeCode (fun i e ↦ .integerVector (Values (P i).graph e)) h ?_)
  refine h.len.vec fun _ l j ↦ ?_
  have item := (h.pull l).get (i := fun i ↦ i.2) j
  have all := slotCode (num.pull l) (h.pull l) (ha.pull l) j
  refine item.snd.fst.len.vec fun _ r k ↦ ?_
  have a := (all.pull r).get (i := fun i ↦ (D i.1.1 i.1.2).head i.2)
    ((item.snd.snd.fst.pull r).get (i := fun i ↦ i.2) k)
  have b := (all.pull r).get (i := fun i ↦ (D i.1.1 i.1.2).tail i.2)
    ((item.snd.fst.pull r).get (i := fun i ↦ i.2) k)
  refine (len.pull (r.trans l)).vector fun _ t v ↦ ?_
  exact (((a.pull t).entry v).subQ ((b.pull t).entry v)).congr fun _ ↦
    by simp [Values,Dart.val,Setup.localArc]

theorem boundaryProgram {v : ∀ i, V (n i) (D i)}
    (num : SP F (fun i ↦ .idx (n i))) (h : SP F (fun i ↦ data (D i)))
    (ha : SP F (fun i ↦ paths (A i))) (hj : SP F (fun i ↦ .idx (j i).val))
    (hv : SP F (fun i ↦ .idx (v i).val)) :
    SP F (fun i ↦ .rat (boundary (A i) (D i) (j i) (D i (j i)).base (v i))) := by
  have base := (h.get hj).snd.snd.snd.snd.fst
  have terms : SP F (fun i ↦ .rats fun k ↦ ((D i (j i)).base k : ℚ) *
      (atom (place (A i) (D i) (j i) k) (v i) : ℚ)) := by
    refine base.len.vector fun _ l k ↦ ?_
    have col := placeCode (num.pull l) (h.pull l) (ha.pull l) (hj.pull l) k
    exact ((base.pull l).entry k).mulQ (col.entry (hv.pull l))
  exact terms.sumQArray.congr fun _ ↦ by simp [boundary,Finset.sum_apply]

theorem targetCode (hd : SP F (fun i ↦ .integerVector (d i)))
    (h : SP F (fun i ↦ data (D i))) (ha : SP F (fun i ↦ paths (A i))) :
    SP F (fun i ↦ .integerVector (target (A i) (D i) (d i))) := by
  have all := extendCode h hd
  refine all.len.vector fun K l v ↦ ?_
  have terms : SP K (fun i ↦ .rats fun j ↦
      (boundary (A i.1) (D i.1) j (D i.1 j).base i.2 : ℚ)) := by
    refine (h.len.pull l).vector fun _ r j ↦ ?_
    exact boundaryProgram (hd.len.pull (r.trans l)) (h.pull (r.trans l))
      (ha.pull (r.trans l)) j (v.pull r)
  exact (((all.pull l).entry v).subQ terms.sumQArray).congr fun _ ↦
    by simp [target,Finset.sum_apply]

end GroupOptimization.GeneralDeltaIP.Flow.Tables.Glue
