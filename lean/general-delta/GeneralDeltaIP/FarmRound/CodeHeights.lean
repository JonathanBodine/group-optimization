import GeneralDeltaIP.FarmRound.Table
import GeneralDeltaIP.LayerBonus.Results
import GeneralDeltaIP.BitPrograms.Results
import GroupOptimization.RAM.Division

/-! # Computing rounded global and signed terminal heights -/

namespace GroupOptimization.GeneralDeltaIP.Terrain.Sorted.Cube

open Matrix GroupSFM GroupSFM.Machine GroupConstrainedIP Certificates
open TrimodularIP.Program TrimodularIP.Margin Stable
open scoped Classical

variable {Ω : Type} {src : Ω → Value} {n s : Ω → ℕ}
  {y : ∀ i, Fin (n i) → ℤ} {b : ∀ i, Fin (n i) → Bool}
  {A : ∀ i, Placement (n i)} {F : ∀ i, Farm (n i) (s i)} {j : ∀ i, Fin (s i)}

theorem roundCode (seed : Binary src (fun _ ↦ Seed.seed true))
    (v : Binary src (fun i ↦ .integerVector (y i)))
    (mask : Binary src (fun i ↦ .mask (Clause.Tested.bits (b i)))) :
    Binary src (fun i ↦ .integerVector (roundAt (y i) (b i))) := by
  refine Binary.integer seed (v.pair mask) fun E hs h ↦ ?_
  have num : SP E (fun i ↦ .heights fun j ↦ y i j + if b i j then 1 else 0) := by
    refine h.fst.len.vector fun D l j ↦ ?_
    have bit := (h.snd.pull l).mem j
    have add : SP D (fun u ↦ .rat (if b u.1 u.2 then 1 else 0)) :=
      (bit.ite (Run.oneQ D) (Run.zeroQ D)).congr fun _ ↦ by simp [Clause.Tested.bits,apply_ite]
    exact (((h.fst.pull l).entry j).addQ add).congr fun _ ↦ by simp [apply_ite]
  have den : SP E (fun i ↦ .heights fun _ : Fin (n i) ↦ (2:ℤ)) := by
    exact h.fst.len.vector fun D _ _ ↦ (Run.const D 2).castQ.congr fun _ ↦ by simp
  have both := num.divArrayPass den hs fun _ _ ↦ by decide
  exact both.share hs fun _ l q ↦ q.fst.integer (l.silent hs)

private theorem mulVec_path {n : ℕ} (A : Placement n) (y : Fin n → ℤ) :
    Terminals.pathMatrix A *ᵥ y = place A y := by
  funext j
  rcases e : A j with _ | ⟨k,s⟩
  · simp [place,Terminals.pathMatrix,e,Terminals.pin,mulVec,dotProduct]
  cases s <;> simp [place,Terminals.pathMatrix,e,Terminals.pin,mulVec,dotProduct,
    Gain.Reading.unit,Box.act]

theorem placeCode (seed : Binary src (fun _ ↦ Seed.seed true))
    (path : Binary src (fun i ↦ .integerMatrix (Terminals.pathMatrix (A i))))
    (v : Binary src (fun i ↦ .integerVector (y i))) :
    Binary src (fun i ↦ .integerVector (place (A i) (y i))) :=
  Binary.map seed (path.pair v) fun _ h ↦ (h.fst.matrixVecZ h.snd).congr fun _ ↦ by
    rw [mulVec_path]
    rfl

theorem fetch (seed : Binary src (fun _ ↦ Seed.seed true))
    (a : Binary src (fun i ↦ (F i).input))
    (key : Binary src (fun i ↦ .idx (j i).val)) :
    Binary src (fun i ↦ ((F i).site (j i)).input) ∧
    Binary src (fun i ↦ .integerMatrix (Terminals.pathMatrix ((F i).path (j i)))) :=
  ⟨Binary.map seed (a.snd.fst.pair key) fun _ h ↦ h.fst.get (i := j) h.snd,
    Binary.map seed (a.snd.snd.pair key) fun _ h ↦ h.fst.get (i := j) h.snd⟩

end GroupOptimization.GeneralDeltaIP.Terrain.Sorted.Cube
