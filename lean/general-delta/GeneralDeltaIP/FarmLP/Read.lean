import GeneralDeltaIP.FarmLP.Numbering
import GeneralDeltaIP.FarmLP.Flag

/-! # Encoding box endpoints and costs in row order -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Terrain.Sorted.Farm

open GroupSFM GroupSFM.Machine GroupConstrainedIP Certificates
open Pricing (widths)

variable {Ω : Type} {E : Env Ω} {s n : Ω → ℕ} {F : ∀ i, Farm (n i) (s i)}
  {lo hi w : ∀ i, Fin (n i) → ℤ} {m : Ω → ℤ}

abbrev rows {n s : ℕ} (F : Farm n s) := full n F.N
abbrev cols {n s : ℕ} (F : Farm n s) := full n F.K

theorem rowWidths (a : SP E (fun i ↦ (F i).input)) :
    SP E (fun i ↦ widths (F i).N) :=
  a.snd.fst.len.vec fun _ l j ↦ ((a.snd.fst.pull l).get (i := fun u ↦ u.2) j).snd.fst.len

theorem colWidths (a : SP E (fun i ↦ (F i).input)) :
    SP E (fun i ↦ widths (F i).K) :=
  a.snd.fst.len.vec fun _ l j ↦ ((a.snd.fst.pull l).get (i := fun u ↦ u.2) j).fst.len

theorem lowCode (a : SP E (fun i ↦ (F i).input)) (b : SP E (fun i ↦ .integerVector (lo i))) :
    SP E (fun i ↦ (F i).rows.weights ((F i).band (lo i) (hi i) (w i) (m i)).lo) := by
  refine fullCode (n := n) (fun i j ↦ .rat (((F i).band (lo i) (hi i) (w i) (m i)).lo j))
    (rowWidths a) b ?_
  refine a.snd.fst.len.vec fun _ l j ↦ ?_
  have D := ((a.snd.fst.pull l).get (i := fun u ↦ u.2) j).snd.snd.snd
  refine D.fst.len.vec fun _ r k ↦ ?_
  exact (((D.snd.fst.fst.pull r).entry k).subQ ((D.fst.pull r).entry k)).congr
    fun _ ↦ by simp [band]

theorem highCode (a : SP E (fun i ↦ (F i).input)) (b : SP E (fun i ↦ .integerVector (hi i))) :
    SP E (fun i ↦ (F i).rows.weights ((F i).band (lo i) (hi i) (w i) (m i)).hi) := by
  refine fullCode (n := n) (fun i j ↦ .rat (((F i).band (lo i) (hi i) (w i) (m i)).hi j))
    (rowWidths a) b ?_
  refine a.snd.fst.len.vec fun _ l j ↦ ?_
  have D := ((a.snd.fst.pull l).get (i := fun u ↦ u.2) j).snd.snd.snd
  refine D.fst.len.vec fun _ r k ↦ ?_
  exact (((D.snd.fst.snd.pull r).entry k).subQ ((D.fst.pull r).entry k)).congr
    fun _ ↦ by simp [band]

theorem weightCode (a : SP E (fun i ↦ (F i).input))
    (b : SP E (fun i ↦ .integerVector (w i))) (c : SP E (fun i ↦ .rat (m i))) :
    SP E (fun i ↦ (F i).rows.weights ((F i).band (lo i) (hi i) (w i) (m i)).w) := by
  refine fullCode (n := n) (fun i j ↦ .rat (((F i).band (lo i) (hi i) (w i) (m i)).w j))
    (rowWidths a) b ?_
  refine a.snd.fst.len.vec fun _ l j ↦ ?_
  have D := ((a.snd.fst.pull l).get (i := fun u ↦ u.2) j).snd.snd.snd.snd.snd
  refine D.len.vec fun _ r k ↦ ?_
  have z := (c.addQ c).pull (r.trans l)
  exact (z.mulQ ((D.pull r).entry k)).congr fun _ ↦ by simp [band,two_mul]

end GroupOptimization.GeneralDeltaIP.Terrain.Sorted.Farm
