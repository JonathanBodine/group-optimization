import GeneralDeltaIP.RegularFactor.Equations
import GeneralDeltaIP.Uniform.Solver
import TrimodularIP.SearchCode.Compose

/-! # Calling the uniform equation solver with an encoded extension

The solver's dimension bound uses only array lengths and the fixed bound
on the extended group order. All objective entries retain their full width.
-/

noncomputable section
namespace GroupOptimization.GeneralDeltaIP.Gain.RegularFactor

open GroupSFM GroupSFM.Machine GroupConstrainedIP Certificates
open TrimodularIP.Program TrimodularIP.Margin

variable {Ω : Type} {src : Ω → Value}

private theorem ends {E : Env Ω} {n : Ω → ℕ} {v : ∀ i, Fin (n i) → ℤ}
    (hv : SP E (fun i ↦ .integerVector (v i))) :
    SP E (fun i ↦ .ends (fun j ↦ some (v i j))) := by
  refine hv.len.vec fun D l j ↦ ?_
  exact (Run.yes D).both ((hv.pull l).entry j)

/-- Remove the direction flag only on the branch carrying a minimizer. -/
private theorem strip {tag : Ω → Bool} {v : Ω → Value}
    (h : Binary src (fun i ↦ .pair (.bit (tag i))
      (if tag i then .pair (.bit false) (v i) else v i))) :
    Binary src (fun i ↦ .pair (.bit (tag i)) (v i)) := by
  refine h.fst.pair ?_
  let C := fun i ↦ tag i = true
  refine Binary.split (C := C) (h.fst.congr fun i ↦ by simp [C]) ?_ ?_
  · have yes : Binary (fun i : {i // C i} ↦ src i.val)
        (fun i ↦ .pair (.bit false) (v i.val)) :=
      (h.snd.pull Subtype.val).congr fun i ↦ ite_eq_left i.property
    exact yes.snd
  exact (h.snd.pull Subtype.val).congr fun i ↦ ite_eq_right i.property

variable {J : Ω → Task} {I : ∀ i, Box (J i).n} {b : ∀ i, Fin (J i).n → ℤ}
  {L : ∀ i, Labelling.{0} (J i).n}

private theorem encode (arg : Binary src (fun i ↦ (J i).query (I i) (b i)))
    (table : Binary src (fun i ↦ (L i).input)) :
    Binary src (fun i ↦ (equations (J i) (I i) (b i) (L i)).input) := by
  have seed : Binary src (fun _ ↦ Seed.seed true) := arg.fst.fst
  have sys := arg.fst.snd.snd.snd.snd
  have hl := Binary.map seed arg.snd.fst.fst fun _ g ↦ ends g
  have hu := Binary.map seed arg.snd.fst.snd fun _ g ↦ ends g
  have obj := PriceLP.rhsAct (b := b) seed arg.snd.snd
  exact table.pair (sys.fst.pair (sys.snd.fst.pair (hl.pair (hu.pair obj))))

theorem call (arg : Binary src (fun i ↦ (J i).query (I i) (b i)))
    (table : Binary src (fun i ↦ (L i).input)) (ext : ∀ i, (J i).Extends (L i))
    {g : ℕ} (order : ∀ i, (L i).m ≤ g)
    (full : ∀ i, LinearIndependent ℚ (overQ (J i).T).row)
    (cap : ∀ i, Cap.AtMost (Cap.rowSpace (J i).T) 1) :
    Procedure src (fun i ↦ (J i).relaxed (I i) (b i)) := by
  let A := fun i ↦ equations (J i) (I i) (b i) (L i)
  have data : Act (binaryEnv src) (fun i ↦ (A i).input) :=
    encode (J := J) (I := I) (b := b) (L := L) arg table
  have rows := indexBound data.snd.fst.len
  have cols := indexBound data.snd.snd.snd.fst.len
  have dim : Time (binaryEnv src).N (fun i ↦ (A i).size) :=
    (rows.add cols).add ((Small.const g).mono order)
  obtain ⟨q,d,e,run⟩ := Pricing.uniformEquations g
  obtain ⟨out,ho,ok⟩ := subroutine data dim fun i ↦ run (A i) (full i) (cap i) (order i)
  choose tag v he hv using fun i ↦ decode (J i) (I i) (b i) (L i) (ext i) (ok i)
  exact (strip (tag := tag) (v := v) (actCongr ho he)).result hv

end GroupOptimization.GeneralDeltaIP.Gain.RegularFactor
