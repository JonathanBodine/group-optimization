import GroupOptimization.GroupConstrainedIP.Lemmas.Normalization.RowMatch
import GroupOptimization.GroupConstrainedIP.Lemmas.Normalization.RowDiv

namespace GroupOptimization.GroupSFM.Machine.Run

open Polyhedra Matrix

variable {Ω : Type*} {E : Env Ω} {n p s : Ω → ℕ} {A : ∀ u, Mat ℤ (p u) (n u)}
  {B : ∀ u, Mat ℤ (n u) (n u)} {I : ∀ u, Fin (s u) → Fin (n u)}
  {x : ∀ u, Vec ℤ (n u)} {t : Ω → ℤ}

theorem adjugateZ (hb : SP E (fun u ↦ .mat (overQ (B u)))) (h : ∀ u, (B u).det ≠ 0) :
    SP E (fun u ↦ .mat (overQ (B u).adjugate)) := by
  have hn (u) : (overQ (B u)).det ≠ 0 := by
    rw [← IP.Lattice.Inverse.detCast]
    exact Int.cast_ne_zero.mpr (h u)
  refine ((hb.invertQ hn).matrixScale hb.determinant).congr fun u ↦ congrArg Value.mat ?_
  have he : overQ (B u).adjugate = (overQ (B u)).adjugate :=
    (Int.castRingHom ℚ).map_adjugate (B u)
  rw [he]
  symm
  conv => lhs; rw [← Matrix.mul_one (overQ (B u)).adjugate,
    ← mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (hn u))]
  rw [← Matrix.mul_assoc, adjugate_mul, smul_mul_assoc, Matrix.one_mul]

theorem selectedHeights (hx : SP E (fun u ↦ .heights (x u)))
    (hi : SP E (fun u ↦ .indices (fun i ↦ (I u i).val))) :
    SP E (fun u ↦ .heights (x u ∘ I u)) :=
  hi.len.vector fun _ l hj ↦ (hx.pull l).entry ((hi.pull l).indexAt hj)

theorem timesHeights (ht : SP E (fun u ↦ .rat (t u)))
    (hx : SP E (fun u ↦ .heights (x u))) :
    SP E (fun u ↦ .heights (t u • x u)) := by
  refine hx.len.vector fun _ l hi ↦ ?_
  exact ((ht.pull l).mulQ ((hx.pull l).entry hi)).congr fun _ ↦ by simp

end GroupOptimization.GroupSFM.Machine.Run

noncomputable section
namespace GroupOptimization.GroupConstrainedIP.RowBound

open Polyhedra Matrix Finset MinorBounds OrderedRow IP GroupSFM GroupSFM.Machine
open Circuits (columns realMat μ)
open scoped Classical
variable {p n k r D : ℕ} {T : Mat ℤ p n} {w v : Fin k → OrderedRow n} {U : Submodule ℝ (Vec ℝ n)}
open Certificates

def data (T : Mat ℤ p n) (b : Vec ℤ p) (w : Fin k → OrderedRow n) :=
  Value.pair (.pair (.idx n) (.integerMatrix T))
    (.pair (.integerVector b) (.vec k fun i ↦ (w i).input))

variable {Ω : Type*} {E : Env Ω} {P N : Ω → ℕ} {A : ∀ u, Mat ℤ (P u) (N u)}
    {b : ∀ u, Vec ℤ (P u)} {W : ∀ u, Fin k → OrderedRow (N u)}
    {i : Ω → Fin k}

theorem denominators (ha : SP E (fun u ↦ data (A u) (b u) (W u))) :
    SP E (fun u ↦ .fractions (rhs (W u))) := by
  have hw := ha.snd.snd
  exact (hw.len.vec fun _ l hi ↦ ((hw.pull l).get (i := fun j ↦ j.2) hi).snd.fst).both
    (hw.len.vec fun _ l hi ↦ ((hw.pull l).get (i := fun j ↦ j.2) hi).snd.snd)

theorem baseValues (ha : SP E (fun u ↦ data (A u) (b u) (W u)))
    (hi : SP E (fun u ↦ .idx (i u).val)) :
    SP E (fun u ↦ .heights (baseTargets (b u) (W u) (i u))) := by
  have hw := denominators ha
  have hs : SP E (fun u ↦ .rat ((factor (rhs (W u))) : ℤ)) :=
    (factors hw).congr fun _ ↦ by simp
  have pref : SP E (fun u ↦ .integerVector fun j : Fin (i u).val ↦
      clearVec (rhs (W u)) (j.castLE (i u).isLt.le)) := by
    refine hi.vec fun _ l hj ↦ ?_
    exact ((clearProgram hw).pull l).get (i := fun j ↦ j.2.castLE (i j.1).isLt.le) hj
  exact appendProgram (hs.timesHeights ha.snd.fst) pref

theorem frameMatrix (ha : SP E (fun u ↦ data (A u) (b u) (W u)))
    (hi : SP E (fun u ↦ .idx (i u).val)) :
    SP E (fun u ↦ .mat (overQ (frameAt (A u) (W u) (i u)))) := by
  let M := fun u ↦ Matrix.of fun j : Fin (i u).val ↦ (W u (j.castLE (i u).isLt.le)).w
  have ht : SP E (fun u ↦ .integerMatrix (M u)) := by
    refine hi.vec fun _ l hj ↦ ?_
    exact ((ha.snd.snd.pull l).get (i := fun j ↦ j.2.castLE (i j.1).isLt.le) hj).fst
  have st : SP E (fun u ↦ .mat (overQ (stack (A u) (M u)))) := stackProgram ha.fst.snd ht
  exact ha.fst.fst.vec fun _ l hj ↦ (st.pull l).matrixColumn hj

theorem compute (ha : SP E (fun u ↦ data (A u) (b u) (W u)))
    (hr : ∀ u, Retained (A u) (W u) D) (hi : SP E (fun u ↦ .idx (i u).val)) :
    SP E (fun u ↦ .pair (.heights (raw (frameAt (A u) (W u) (i u))
      (pivot (hr u) (i u)) (W u (i u)).w)) (.rat (numer (b u) (hr u) (i u)))) := by
  let L := fun u ↦ frameAt (A u) (W u) (i u)
  let K := fun u ↦ pivot (hr u) (i u)
  have hw := (ha.snd.snd.get (i := i) hi).fst
  have hm := frameMatrix ha hi
  have hk := hm.greedyOrder hm.len.empty (fun u ↦ rankAt (hr u) (i u))
  have sub : SP E (fun u ↦ .mat (overQ ((L u).submatrix (K u) id))) := hm.pickRows hk
  have hd : SP E (fun u ↦ .rat (orderedDet (L u) (K u))) :=
    sub.determinant.congr fun _ ↦ by rw [orderedDet,IP.Lattice.Inverse.detCast]
  have adj := sub.adjugateZ (fun u ↦ pivot_ne (hr u) (i u))
  have hc : SP E (fun u ↦ .heights (coeff (L u) (K u) (W u (i u)).w)) :=
    Run.matrixVecZ (A := fun u ↦ ((L u).submatrix (K u) id).adjugate)
      adj (hw.selectedHeights hk)
  have hx := (hd.timesHeights hw).subHeights (Run.matrixVecZ (A := L) hm hc)
  have ht := (clearProgram (denominators ha)).get (i := i) hi
  have prod : SP E (fun u ↦ .rat (orderedDet (L u) (K u) * clearVec (rhs (W u)) (i u) : ℤ)) :=
    (hd.mulQ ht).congr fun _ ↦ by simp
  exact hx.both (prod.subZ (hc.dotZ (baseValues ha hi)))

end GroupOptimization.GroupConstrainedIP.RowBound
