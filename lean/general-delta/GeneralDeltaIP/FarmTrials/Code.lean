import GeneralDeltaIP.FarmTrials.Pins
import GeneralDeltaIP.GuessBounds.Code
import GeneralDeltaIP.WalkCode.Arc
import GeneralDeltaIP.FarmLP.Results

/-! # Computing each trial's signed bounds, perturbation and LP output -/

noncomputable section
namespace GroupOptimization.GeneralDeltaIP.Terrain.Sorted.Farm.Trials

open Stable GroupSFM GroupSFM.Machine GroupConstrainedIP Certificates TrimodularIP.Margin
open Stable.Clause (Literal)
open Stable.Box.Guess

variable {Ω : Type} {E : Env Ω} {src : Ω → Value} {n s k : Ω → ℕ}
  {F : ∀ i, Farm (n i) (s i)} {t : ℕ}

private theorem digitsCode (ncode : SP E (fun i ↦ .idx (n i)))
    (kcode : SP E (fun i ↦ .idx (k i))) :
    SP E (fun i ↦ .integerVector (digits (n i) (k i))) := by
  refine Box.tiltCode (w := fun i ↦ (0 : Fin (n i) → ℤ)) kcode ?_
  exact ncode.vector fun D _ _ ↦ (Run.zeroQ D).congr fun _ ↦ by simp

private theorem scaleCode (ncode : SP E (fun i ↦ .idx (n i)))
    (kcode : SP E (fun i ↦ .idx (k i))) :
    SP E (fun i ↦ .rat (scale (n i) (k i))) := by
  have w := digitsCode ncode kcode
  unfold Value.integerVector Value.rats at w
  have a := w.sumQArray.mulQ (kcode.castQ.addQ kcode.castQ)
  exact ((a.addQ a).addQ (Run.oneQ E)).congr fun _ ↦ by simp [scale,noise,two_mul]

private theorem slotsCode (ncode : SP E (fun i ↦ .idx (n i)))
    (kcode : SP E (fun i ↦ .idx (k i))) :
    SP E (fun i ↦ .idx (slots (n i) (k i)).n) :=
  (ncode.mul (Run.const E 2)).mul ((kcode.add kcode).add (Run.one E))

theorem countCode (t : ℕ) (ncode : SP E (fun i ↦ .idx (n i)))
    (kcode : SP E (fun i ↦ .idx (k i))) :
    SP E (fun i ↦ .idx (count (n i) (k i) t)) :=
  smallCount (2*t) (slotsCode ncode kcode)

private theorem capCode {d : ∀ i, Literal (Fin (n i)) → ℤ} (b : Bool)
    (ncode : SP E (fun i ↦ .idx (n i))) (kcode : SP E (fun i ↦ .idx (k i)))
    (data : SP E (fun i ↦ (Numbering.fin (n i)).node.weights (d i))) :
    SP E (fun i ↦ .integerVector (cap (k i) (d i) b)) := by
  refine ncode.vector fun _ l j ↦ ?_
  have x := (data.pull l).entry
    (j := fun i : Steps n ↦ (Numbering.fin (n i.1)).node.e.symm (i.2,b))
    (WalkLP.nodeKey j b)
  have a := (kcode.pull l).castQ
  exact ((a.addQ a).minQ x).congr fun _ ↦ by simp [cap,two_mul]

private theorem endpoints {j : ∀ i, Fin (count (n i) (k i) t)}
    (ncode : SP E (fun i ↦ .idx (n i))) (kcode : SP E (fun i ↦ .idx (k i)))
    (key : SP E (fun i ↦ .idx (j i).val)) :
    SP E (fun i ↦ .pair (.integerVector (low (k i) (limitsAt (n i) (k i) t (j i))))
      (.integerVector (high (k i) (limitsAt (n i) (k i) t (j i))))) := by
  have bits := smallCode (2*t) (L := fun i ↦ slots (n i) (k i)) (a := j)
    (slotsCode ncode kcode) key
  have d := decodeCode ncode kcode bits
  exact (negProgram (capCode false ncode kcode d)).both (capCode true ncode kcode d)

theorem solveOne {j : ∀ i, Fin (count (n i) (k i) t)}
    (seed : Binary src (fun _ ↦ Seed.seed true))
    (data : Binary src (fun i ↦ (F i).input)) (radius : Binary src (fun i ↦ .idx (k i)))
    (key : Binary src (fun i ↦ .idx (j i).val)) (ok : ∀ i, (F i).Valid) :
    ∃ y : ∀ i, Fin (n i) → ℤ, Binary src (fun i ↦ .integerVector (y i)) ∧
      ∀ i, let d := limitsAt (n i) (k i) t (j i)
        (∃ u, (F i).inBox (low (k i) d) (high (k i) d) u) →
          (F i).Opt (low (k i) d) (high (k i) d) (digits (n i) (k i)) (scale (n i) (k i)) (y i) := by
  have arg := data.fst.pair radius
  have w := Binary.map seed arg fun _ h ↦ digitsCode h.fst h.snd
  have m := Binary.map seed arg fun _ h ↦ scaleCode h.fst h.snd
  have bounds := Binary.map seed (arg.pair key) fun _ h ↦
    endpoints (j := j) h.fst.fst h.fst.snd h.snd
  let d := fun i ↦ limitsAt (n i) (k i) t (j i)
  obtain ⟨flag,y,code,spec⟩ := farmLP (F := F)
    (lo := fun i ↦ low (k i) (d i)) (hi := fun i ↦ high (k i) (d i))
    (w := fun i ↦ digits (n i) (k i)) (m := fun i ↦ scale (n i) (k i))
    (bitData_iff.mpr seed) (bitData_iff.mpr data) (bitData_iff.mpr bounds.fst)
    (bitData_iff.mpr bounds.snd) (bitData_iff.mpr w) (bitData_iff.mpr m) ok
    (fun _ ↦ scale_pos _ _) (fun _ ↦ separates _ _ _)
  exact ⟨y,(bitData_iff.mp code).snd,fun i h ↦ (spec i).2 ((spec i).1.mpr h)⟩

end GroupOptimization.GeneralDeltaIP.Terrain.Sorted.Farm.Trials
