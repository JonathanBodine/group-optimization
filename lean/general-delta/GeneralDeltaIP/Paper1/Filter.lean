import GeneralDeltaIP.Paper1.Layout

/-! # Machine tests for the branch filters -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Paper.S1

open Polyhedra IP Matrix GroupSFM GroupSFM.Machine GroupConstrainedIP
open scoped Classical

open Certificates TrimodularIP.Program TrimodularIP.Margin

open Gain.Panel.PivotRead GeneralDeltaIP.Normal

namespace Layout

variable {Ω : Type} {n : Ω → ℕ} {E : Env Ω} {src : Ω → Value} {D g C K R L Z B : ℕ}
    {S : ∀ i, Source (n i)} {A : ∀ i, Layout (n i)}
    {s : ∀ i, Vec ℤ (A i).j} (a : ∀ i, Good (S i) (A i) K R L Z B)

theorem bound_code (L C : ℕ) (hn : SP E fun i ↦ .idx (n i)) :
    SP E fun i ↦ .idx (bound L C (n i)) :=
  let b := hn.add (Run.one E)
  ((Run.const E (L*C)).mul b).mul b

theorem filter_code (C : ℕ) (hs : SP E fun i ↦ (S i).input)
    (ha : SP E fun i ↦ (A i).input)
    (hp : SP E fun i ↦ .integerVector (s i))
    (hf : SP E fun i ↦ .integerVector ((a i).f (s i)))
    (ht : SP E fun i ↦ .integerVector ((a i).t (s i))) :
    SP E fun i ↦ .bit (decide ((a i).keep (s i) C)) := by
  let h := fun i ↦ (a i).valid
  have dim := hs.snd.snd.snd.fst.len
  have mat : SP E (fun i ↦ .mat (overQ (panel (S i) (A i)).A)) :=
    stack (D := fun i ↦ panel (S i) (A i)) hs.snd.fst.fst ha.snd.fst
  have tr := mat.transposed dim
  have order := tr.greedyOrder tr.len.empty (fun i ↦ rank (h i).full)
  have pivot : SP E (fun i ↦ .mat (overQ (block (h i).full))) := mat.pickColumns order
  have inv := pivot.integerInverse (fun i ↦ IP.Lattice.Inverse.ofDet (nonsingular (h i).full))
  have y := inv.snd.matrixVecZ (hs.snd.fst.snd.appendHeights hp)
  have t : SP E (fun i ↦ .integerMatrix ((A i).T.submatrix id (cols (h i).full))) :=
    ha.fst.fst.pickColumns order
  have w : SP E (fun i ↦ .integerMatrix ((A i).W.submatrix id (cols (h i).full))) :=
    ha.snd.snd.pickColumns order
  have check {m : Ω → ℕ} {v u : ∀ i, Vec ℤ (m i)}
      (x : SP E fun i ↦ .integerVector (v i)) (z : SP E fun i ↦ .integerVector (u i)) :
      SP E fun i ↦ .bit (decide (Pivot.den (h i) • v i = u i)) := by
    refine Slice.match_code (y := u) ?_ z
    refine x.len.vector fun _ l j ↦ ?_
    exact ((inv.fst.pull l).mulQ ((x.pull l).entry j)).congr fun _ ↦ by
      simp only [Pi.smul_apply,smul_eq_mul,Int.cast_mul,Pivot.den,Int.cast_natCast]
      rfl
  have eq1 := check hf (t.matrixVecZ y)
  have eq2 := check ht (w.matrixVecZ y)
  have b := (bound_code L C dim).castQ
  have small := ht.len.all (R := fun i j ↦ |(a i).t (s i) j| ≤ (bound L C (n i) : ℤ))
    fun _ l j ↦ (((ht.pull l).entry j).absQ.leQ (b.pull l)).iff fun _ ↦ by norm_cast
  exact (eq1.conj (eq2.conj small)).iff fun _ ↦ Iff.rfl

theorem targets (arg : Binary src fun i ↦ (S i).input)
    (ha : Binary src fun i ↦ (A i).input)
    (hp : Binary src fun i ↦ .integerVector (s i)) :
    Binary src fun i ↦ .pair (.integerVector ((a i).f (s i))) (.integerVector ((a i).t (s i))) := by
  refine Binary.integer arg.fst (arg.pair (ha.pair hp)) fun _ hs g ↦ ?_
  have mat := stack (D := fun i ↦ panel (S i) (A i)) g.fst.snd.fst.fst g.snd.fst.snd.fst
  exact readCode (D := fun i ↦ panel (S i) (A i)) (v := s) (fun i ↦ (a i).valid) hs
    g.fst.snd.snd.snd.fst.len mat (g.fst.snd.fst.snd.appendHeights g.snd.snd)
    g.snd.fst.fst.fst g.snd.fst.snd.snd

end Layout

end GroupOptimization.GeneralDeltaIP.Paper.S1
