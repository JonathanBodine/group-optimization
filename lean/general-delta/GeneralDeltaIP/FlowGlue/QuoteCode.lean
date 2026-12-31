import GeneralDeltaIP.FlowGlue.Batch

/-! # Grouping edge losses and projecting every certificate shore -/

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

open Graphic.Grid

theorem projectCode {S : ∀ i, Finset (V (n i) (D i))}
    (num : SP F (fun i ↦ .idx (n i))) (mask : SP F (fun i ↦ .mask (S i))) :
    SP F (fun i ↦ .mask (project (S i))) := by
  refine num.mask fun _ l v ↦ ?_
  exact ((mask.pull l).mem (i := fun i : Steps n ↦ pub (D i.1) i.2) v).iff fun _ ↦ mem_project.symm

theorem quoteCode {t : ∀ i, Cert (n i) (D i)}
    (num : SP F (fun i ↦ .idx (n i))) (h : SP F (fun i ↦ data (D i)))
    (z : SP F (fun i ↦ (t i).encode)) :
    SP F (fun i ↦ (quote (t i)).encode) := by
  have price : SP F (fun i ↦ .integerVector (quote (t i)).price) := by
    refine num.vector fun _ l v ↦ ?_
    exact (z.fst.snd.pull l).entry (j := fun i : Steps n ↦ pub (D i.1) i.2) v
  have loss : SP F (fun i ↦ .integerVector (quote (t i)).loss) := by
    refine h.len.vector fun _ l j ↦ ?_
    have row := unpackCode (h.pull l) (z.snd.fst.pull l) j
    unfold Value.integerVector Value.rats at row
    exact row.sumQArray.congr fun _ ↦ by simp [quote,part]
  have R : SP F (fun i ↦ .rat (quote (t i)).R) := by
    unfold Value.integerVector Value.rats at loss
    exact loss.sumQArray.congr fun _ ↦ by simp [quote]
  have len := lenCode num h
  have flags : SP F (fun i ↦ .vec (blocks (widths (D i))).n fun j ↦
      .vec (full (n i) (sizes (D i))).n fun v ↦
      .pair (.bit (decide ((t i).active j v))) (.mask (project ((t i).shore j v)))) := by
    refine z.snd.snd.len.vec fun _ l j ↦ ?_
    have row := (z.snd.snd.pull l).get (i := fun i ↦ i.2) j
    refine row.len.vec fun _ r v ↦ ?_
    have cell := (row.pull r).get (i := fun i ↦ i.2) v
    exact cell.fst.both (projectCode (num.pull (r.trans l)) cell.snd)
  exact (z.fst.fst.both price).both ((R.both loss).both (flags.gridBlock len))

end GroupOptimization.GeneralDeltaIP.Flow.Tables.Glue
