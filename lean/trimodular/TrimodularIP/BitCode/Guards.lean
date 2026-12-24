import TrimodularIP.BitCode.Slacks

/-!
# Discarding fixed-bit violations and testing the congruence
-/

noncomputable section

namespace GroupOptimization.TrimodularIP.Nearby.Job

open Matrix Circuits Polyhedra IP GroupConstrainedIP GroupSFM GroupSFM.Machine Finset Margin UnitBox
open scoped Classical

variable {Ω : Type} {E : Env Ω} {I : Ω → Job}

theorem fixedCode {b : ∀ i, Vec ℤ (I i).m}
    (h : SP E (fun i ↦ (I i).src)) (hb : SP E (fun i ↦ .integerVector (b i))) :
    SP E (fun i ↦ .bit (decide (∀ j ∈ (I i).J, j ∈ (I i).X.fixed → b i j = 0))) := by
  refine hb.len.all fun D l hj ↦ ?_
  have mem := (h.snd.snd.fst.pull l).get (i := fun i ↦ i.2) hj
  have fx := (h.snd.fst.fst.snd.snd.fst.pull l).get (i := fun i ↦ i.2) hj
  exact mem.imp (fx.imp (((hb.pull l).entry hj).eqZ (.literalInt D 0)))

theorem scalarCode {b : ∀ i, Vec ℤ (I i).m}
    (h : SP E (fun i ↦ (I i).src)) (hb : SP E (fun i ↦ .integerVector (b i)))
    (hv : SP E (fun i ↦ .integerVector (I i).coeff)) :
    SP E (fun i ↦ .rat ((I i).coeff ⬝ᵥ (b i - (I i).X.a) : ℤ)) := by
  have ha := h.snd.fst.fst.snd.fst
  have hd : SP E (fun i ↦ .integerVector (b i - (I i).X.a)) := by
    refine hb.len.vector fun D l hj ↦ ?_
    exact (((hb.pull l).entry hj).subQ ((ha.pull l).entry hj)).congr fun i ↦ by simp
  exact (hv.dot hd).congr fun i ↦ by simp [dotProduct]

theorem compatibleCode {b : ∀ i, Vec ℤ (I i).m} (hs : ∀ i, E.oracle i = silent)
    (h : SP E (fun i ↦ (I i).src)) (hb : SP E (fun i ↦ .integerVector (b i))) :
    ISP E (fun i ↦ .bit (decide ((I i).X.Compatible (I i).J (I i).p (I i).coeff (b i)))) := by
  refine (coefficientCode hs h).share hs fun D l hv ↦ ?_
  have x := scalarCode (h.pull l) (hb.pull l) hv
  have p := modulusCode (h.pull l)
  have div := ((x.both p).integer (l.silent hs)).divMod
    (fun i ↦ show 0 < (I i).p from by have := (I i).prime; omega)
  refine div.share (l.silent hs) fun R t y ↦ ?_
  have isZero := y.snd.eqZ (Run.literalInt R 0)
  have ok := ((fixedCode h hb).pull (t.trans l)).conj isZero
  exact (ok.iff (B := fun i ↦ (I i).X.Compatible (I i).J (I i).p (I i).coeff (b i))
    (fun _ ↦ and_congr_right' Int.dvd_iff_emod_eq_zero.symm)).integer (t.silent (l.silent hs))

end GroupOptimization.TrimodularIP.Nearby.Job
