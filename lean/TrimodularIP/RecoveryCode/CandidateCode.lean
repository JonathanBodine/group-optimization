import TrimodularIP.RecoveryCode.Candidate
import TrimodularIP.RecoveryCode.WeightCode

/-! # Computing and checking the integer quotient candidate -/

noncomputable section

namespace GroupOptimization.TrimodularIP.UnitBox.Recovery

open Matrix Finset Circuits Polyhedra IP GroupConstrainedIP Certificates GroupSFM GroupSFM.Machine
open Short Program Margin
open scoped Classical

variable {Ω : Type} {E : Env Ω} {m n : Ω → ℕ} {X Y : ∀ i, UnitBox (Fin (m i)) (n i)}
  {x y w c : ∀ i, Vec ℤ (n i)} {a b t : Ω → ℤ} {k T : Ω → ℕ} {src : Ω → Value}

theorem multiplyCode {A : ∀ i, Mat ℤ (m i) (n i)}
    (ha : SP E (fun i ↦ .integerMatrix (A i))) (hx : SP E (fun i ↦ .integerVector (x i))) :
    SP E (fun i ↦ .integerVector (A i *ᵥ x i)) := by
  have h : SP E (fun i ↦ .mat (overQ (A i))) := ha
  exact (h.mulVec (x := fun i ↦ intVec ℚ (x i)) hx).congr
    fun i ↦ congrArg Value.rats (castVec _ _).symm

theorem numeratorCode (h : ∀ i, (Y i).Admissible)
    (arg : SP E (fun i ↦ (Y i).encoded (w i))) :
    SP E (fun i ↦ .integerVector (numerator (h i))) :=
  multiplyCode (A := fun i ↦ (basis (h i)).adjugate)
    ((basisCode h arg.fst).adjugateZ (fun _ ↦ block_det _))
    (negProgram (offsetCode h arg))

theorem candidateCode (h : ∀ i, (Y i).Admissible)
    (seed : Binary src (fun _ ↦ Seed.seed true))
    (arg : Binary src (fun i ↦ (Y i).encoded (w i))) :
    Binary src (fun i ↦ .integerVector (candidate (h i))) := by
  refine computeAct seed arg fun D hs a ↦ ?_
  have hn := numeratorCode (w := w) h a
  have hd := determinantCode h a.fst
  exact (hn.len.integer hs).vec fun F t hj ↦
    ISP.quotientZ (t.silent hs) ((hn.pull t).entry hj) (hd.pull t)

theorem consistentCode (arg : SP E (fun i ↦ (Y i).encoded (w i)))
    (ht : SP E (fun i ↦ .rat (t i))) (hx : SP E (fun i ↦ .integerVector (x i))) :
    SP E (fun i ↦ .bit (decide (consistent (Y i) (w i) (t i) (x i)))) := by
  have prod := multiplyCode (A := fun i ↦ (Y i).Q) arg.fst hx
  have hz : SP E (fun i ↦ .bit (decide (∀ j, (Y i).bits (x i) j = 0))) := by
    refine arg.fst.len.all (R := fun i j ↦ (Y i).bits (x i) j = 0) fun D l hj ↦ ?_
    have ha := (arg.snd.fst.pull l).entry hj
    exact ((ha.addQ ((prod.pull l).entry hj)).eqQ (Run.zeroQ D)).iff fun i ↦ by
      rw [← Int.cast_inj (α := ℚ)]
      simp [bits]
  have score := Run.dotZ (x := w) (y := x) arg.snd.snd.snd hx
  exact (hz.conj (ht.leQ score)).iff fun _ ↦ and_congr Iff.rfl Int.cast_le

end GroupOptimization.TrimodularIP.UnitBox.Recovery
