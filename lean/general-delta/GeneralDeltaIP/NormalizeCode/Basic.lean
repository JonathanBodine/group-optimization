import GeneralDeltaIP.Normal.Pivot
import TrimodularIP.Program
import GroupOptimization.GroupConstrainedIP.Lemmas.Signing.SignProgram
import GroupOptimization.GroupConstrainedIP.Lemmas.Lattice.ClassTable

/-!
# Charged change of equations

Scan the transpose to obtain the pivot. The denominator of its inverse
remains a register through every division. Only row and column counts
and constants depending on the fixed cap are used as loop bounds.
-/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Normal

open Matrix Polyhedra IP GroupConstrainedIP Certificates GroupSFM GroupSFM.Machine
open TrimodularIP.Program Pricing
open scoped Classical

variable {Ω : Type*} {E : Env Ω}

section Rows

variable {n p d : Ω → ℕ} {v w : ∀ i, Vec ℤ (p i)} {H : ∀ i, Mat ℤ (p i) (n i)}

private theorem scale (k : ℕ) (hv : SP E (fun i ↦ .integerVector (v i))) :
    SP E (fun i ↦ .integerVector ((k : ℤ) • v i)) := by
  refine hv.len.vector fun F l j ↦ ?_
  exact ((Run.const F k).castQ.mulQ ((hv.pull l).entry j)).congr fun _ ↦ by simp

private theorem divide (hs : ∀ i, E.oracle i = silent)
    (hd : SP E (fun i ↦ .rat (d i))) (pos : ∀ i, 0 < d i)
    (hv : SP E (fun i ↦ .integerVector (v i))) :
    ISP E (fun i ↦ .integerVector (fun j ↦ v i j / (d i : ℤ))) := by
  have hb : SP E (fun i ↦ .heights fun _ : Fin (p i) ↦ (d i : ℤ)) := by
    refine hv.len.vector fun _ l _ ↦ ?_
    exact (hd.pull l).congr fun _ ↦ by simp
  have pair := hv.divArrayPass hb hs fun i _ ↦ by exact_mod_cast pos i
  exact pair.share hs fun _ l h ↦ h.fst.integer (l.silent hs)

private theorem transform (k : ℕ) (hs : ∀ i, E.oracle i = silent)
    (hd : SP E (fun i ↦ .rat (d i))) (pos : ∀ i, 0 < d i)
    (h : SP E (fun i ↦ .integerMatrix (H i))) :
    ISP E (fun i ↦ .integerMatrix (((k : ℤ) • H i).map (fun x ↦ x / (d i : ℤ)))) := by
  refine (h.len.integer hs).vec fun _ l hj ↦ ?_
  have row := (h.pull l).get (i := fun j ↦ j.2) hj
  exact divide (l.silent hs) (hd.pull l) (fun j ↦ pos j.1) (scale k row)

private theorem test (k : ℕ) (hd : SP E (fun i ↦ .rat (d i)))
    (hn : SP E (fun i ↦ .idx (n i)))
    (hv : SP E (fun i ↦ .integerVector (v i)))
    (hw : SP E (fun i ↦ .integerVector (w i))) :
    SP E (fun i ↦ .bit (decide (∀ j, (d i : ℤ) * w i j = v i j ∧
      |w i j| ≤ ((n i * k : ℕ) : ℤ)))) := by
  have cap := (hn.mul (Run.const E k)).castQ
  refine hv.len.all (R := fun i j ↦ (d i : ℤ) * w i j = v i j ∧
    |w i j| ≤ ((n i * k : ℕ) : ℤ)) fun _ l hj ↦ ?_
  have t := (hw.pull l).entry hj
  have eq := ((hd.pull l).mulQ t).eqQ ((hv.pull l).entry hj)
  exact (eq.conj (t.absQ.leQ (cap.pull l))).iff fun _ ↦ by norm_cast

private theorem pivotCode (h : ∀ i, LinearIndependent ℚ (overQ (H i)).row)
    (ht : SP E (fun i ↦ .mat (overQ (H i)))) (hn : SP E (fun i ↦ .idx (n i))) :
    SP E (fun i ↦ .inverseZ (IP.Lattice.Inverse.ofDet (nonsingular (h i)))) := by
  have tr := ht.transposed hn
  have r := tr.greedyOrder tr.len.empty (fun i ↦ rank (h i))
  have b : SP E (fun i ↦ .mat (overQ (block (h i)))) := ht.pickColumns r
  exact b.integerInverse _

end Rows

variable {D g a : ℕ} {J : Ω → Center.Data}

/-- Compute both arrays and compare the scaled demand against its
reconstruction, even when the demand has no integral preimage. -/
theorem prepareCode (hs : ∀ i, E.oracle i = silent)
    (arg : SP E (fun i ↦ (J i).input)) (u : ∀ i, Eligible D g a (J i)) :
    ISP E (fun i ↦ .pair (.bit (decide (Ready (u i)))) (data (u i)).input) := by
  have hn := arg.snd.snd.snd.snd.snd.fst.len
  have ht : SP E (fun i ↦ .mat (overQ (J i).sys.T)) := arg.snd.fst
  have inv := pivotCode (fun i ↦ (u i).full) ht hn
  have pos := fun i ↦ (IP.Lattice.Inverse.ofDet (nonsingular (u i).full)).pos
  have product : SP E (fun i ↦ .integerMatrix
      (IP.Lattice.numerator (block (u i).full) * (J i).sys.T)) := by
    refine (inv.snd.matrixMul ht hn).congr fun i ↦ ?_
    rw [overQ, overQ, ← Matrix.map_mul]
    rfl
  have mat := transform D.factorial hs inv.fst pos product
  have num := scale D.factorial (inv.snd.matrixVecZ arg.snd.snd.fst)
  have rhs := divide hs inv.fst pos num
  refine rhs.share hs fun _ l b ↦ ?_
  have silent' := l.silent hs
  have ok := test (D.factorial * D) (inv.fst.pull l) (hn.pull l) (num.pull l) b
  have ready := ok.iff (B := fun i ↦ Ready (u i)) fun _ ↦ Iff.rfl
  exact (ready.integer silent').pair (((arg.fst.pull l).integer silent').pair
    ((mat.pull l silent').pair ((b.both (arg.snd.snd.snd.pull l)).integer silent')))

private theorem empty {I : Center.Data} (u : Eligible D g a I) (hn : I.n = 0) :
    Ready u ∧ (data u).input = I.input := by
  have row (i : Fin I.p) : False := by
    have := (cols u.full i).isLt
    omega
  have mat : matrix D u.full = I.sys.T := Matrix.ext fun i _ ↦ (row i).elim
  have rhs : demand D u.full I.sys.b = I.sys.b := funext fun i ↦ (row i).elim
  exact ⟨fun i ↦ (row i).elim, by simp only [Center.Data.input, data, replaceEquations, mat, rhs]⟩

/-- The original cost denominators supply the arithmetic seed for every
nonempty input. With no variables, independence forces the rows to be
empty as well, so the original arrays already encode the normalized data. -/
theorem prepareAct (arg : Act E (fun i ↦ (J i).input)) (u : ∀ i, Eligible D g a (J i)) :
    Act E (fun i ↦ .pair (.bit (decide (Ready (u i)))) (data (u i)).input) := by
  have cost := arg.snd.snd.snd.snd.snd
  refine cost.fst.len.byZero ?_ ?_
  · have orig := (cost.fst.len.bool true).pair arg
    refine actCongr (actOn orig (fun i ↦ (J i).n = 0)) fun i ↦ ?_
    obtain ⟨yes, he⟩ := empty (u i.val) i.property
    rw [he, decide_eq_true yes]
  have seed := seedOfFractions (actOn cost (fun i ↦ (J i).n ≠ 0))
    (fun i ↦ Nat.pos_of_ne_zero i.property)
  exact computeAct seed (actOn arg (fun i ↦ (J i).n ≠ 0)) fun _ hs input ↦
    prepareCode (J := fun i : {i // (J i).n ≠ 0} ↦ J i.val) hs input (fun i ↦ u i.val)

end GroupOptimization.GeneralDeltaIP.Normal
