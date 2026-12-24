import TrimodularIP.BitCode.Leaf
import TrimodularIP.BitCode.Guards

/-!
# Program for an individual trial
-/

noncomputable section

namespace GroupOptimization.TrimodularIP.Nearby.Node

open Matrix Circuits Polyhedra IP GroupConstrainedIP GroupSFM GroupSFM.Machine Finset Margin UnitBox
open scoped Classical

variable {Ω : Type} {E : Env Ω} {A : Ω → Node}

theorem solveCode (h : SP E (fun i ↦ (A i).source)) :
    SP E (fun i ↦ (A i).solve) :=
  FaceLP.solveCode h.fst.snd.fst.fst h.fst.snd.snd.fst (Job.flippedCode h.fst h.snd)

theorem compatibleCode (hs : ∀ i, E.oracle i = silent)
    (h : SP E (fun i ↦ (A i).source)) :
    ISP E (fun i ↦ .bit (decide (A i).compatible)) :=
  Job.compatibleCode hs h.fst (Job.flippedCode h.fst h.snd)

theorem comparisonCode {x : ∀ i, Vec ℤ (A i).I.n}
    (h : SP E (fun i ↦ (A i).source)) (hv : SP E (fun i ↦ .integerVector (x i))) :
    SP E (fun i ↦ (A i).comparison (x i)) := by
  have hw := h.fst.snd.fst.fst.snd.snd.snd
  have ht := h.fst.snd.fst.snd.fst
  have hp : SP E (fun i ↦ .rat ((A i).I.w ⬝ᵥ x i : ℤ)) :=
    (hw.dot hv).congr fun i ↦ by simp [dotProduct]
  have ok := (ht.leQ hp).iff (B := fun i ↦ (A i).I.t ≤ (A i).I.w ⬝ᵥ x i)
    fun _ ↦ Int.cast_le
  exact ok.ite ((Run.yes E).both hv) ((Run.no E).both (.no E))

theorem seed : Binary (fun i ↦ (A i).source) (fun _ ↦ Seed.seed true) :=
  (Binary.arg (fun i ↦ (A i).I.src) (fun i ↦ Value.mask (A i).F)).fst.fst

theorem arg : Binary (fun i ↦ (A i).source) (fun i ↦ (A i).source) :=
  Certificates.Act.arg _ rfl

theorem missCode : Binary (fun i ↦ (A i).source) (fun _ ↦ Job.miss) :=
  Binary.map seed arg fun D _ ↦ (Run.no D).both (.no D)

theorem positiveProgram {v : Ω → Value}
    (h : Binary (fun i ↦ (A i).source) v) (hv : ∀ i, (A i).positive (v i)) :
    Procedure (fun i ↦ (A i).source) (fun i ↦ (A i).reply 0) := by
  choose x z y e he ok using hv
  have hh := (h.congr e).fst
  have hx : Binary (fun i ↦ (A i).source) (fun i ↦ .integerVector (x i)) :=
    Binary.map seed hh fun _ t ↦ t.fractionValues.congr fun i ↦ congrArg Value.rats (he i)
  have code := Binary.map (z := fun i ↦ (A i).comparison (x i)) seed (arg.pair hx)
    fun _ d ↦ comparisonCode d.fst d.snd
  exact code.result ok

theorem active (hc : ∀ i, (A i).compatible) :
    Procedure (fun i ↦ (A i).source) (fun i ↦ (A i).reply 0) := by
  have sol : Binary (fun i ↦ (A i).source) (fun i ↦ (A i).solve) :=
    Binary.map seed arg (fun _ h ↦ solveCode h)
  choose b v e hno hy using fun i ↦ (A i).evaluate (hc i)
  have r := sol.congr e
  let C := fun i ↦ b i = true
  have test : Binary (fun i ↦ (A i).source) (fun i ↦ .bit (decide (C i))) :=
    r.fst.fst.congr fun i ↦ by simp [C]
  refine Procedure.branch test ?_ ?_
  · exact positiveProgram (A := fun i : {i // C i} ↦ A i.val)
      (r.snd.pull Subtype.val) fun i ↦ hy i.val i.property
  exact (missCode (A := fun i : {i // ¬ C i} ↦ A i.val)).result
    fun i ↦ hno i.val (Bool.eq_false_iff.mpr i.2)

/-- Test the mask before optimizing over the face. -/
theorem leaf (A : Ω → Node) :
    Procedure (fun i ↦ (A i).source) (fun i ↦ (A i).reply 0) := by
  let C := fun i ↦ (A i).compatible
  have test : Binary (fun i ↦ (A i).source) (fun i ↦ .bit (decide (C i))) :=
    Binary.integer seed arg fun _ hs h ↦ compatibleCode hs h
  refine Procedure.branch test ?_ ?_
  · exact active (A := fun i : {i // C i} ↦ A i.val) fun i ↦ i.property
  exact (missCode (A := fun i : {i // ¬ C i} ↦ A i.val)).result
    fun i ↦ (A i.1).incompatible i.2

end GroupOptimization.TrimodularIP.Nearby.Node
