import GeneralDeltaIP.Encoding.Table
import GroupOptimization.GroupConstrainedIP.Lemmas.Columns.Expanding

/-!
# Shifting a pivot table and the objective

The column evaluation adapts the labelling program of Paper II in
`GroupConstrainedIP/RankOrderMinorsRestriction.lean`. The target must
also account for the (possibly very large) lower endpoint.
-/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Pivot.Data

open Matrix Polyhedra IP GroupConstrainedIP Certificates GroupSFM GroupSFM.Machine
open TrimodularIP.Program

variable {Δ : ℕ} {Ω : Type} {E : Env Ω} {I : Ω → Instance}
  {F : ∀ i, Data (I i)} {R : ∀ i, Labelling.{0} (I i).n}
  {Q : ∀ i, Window.Query (I i) Δ}

theorem shiftedCode (hs : ∀ i, E.oracle i = silent)
    (t : SP E (fun i ↦ (R i).input)) (p : SP E (fun i ↦ .integerMatrix (F i).P))
    {ℓ : ∀ i, Vec ℤ (I i).m} (l : SP E (fun i ↦ .integerVector (ℓ i))) :
    ISP E (fun i ↦ ((F i).shifted (R i) (ℓ i)).input) := by
  have g : ISP E (fun i ↦ .labels (R i).e ((F i).shifted (R i) (ℓ i)).γ) := by
    refine (l.len.integer hs).vec fun D k hj ↦ ?_
    have c : SP D (fun i ↦ .heights ((F i.1).P.col i.2)) := (p.pull k).matrixColumn hj
    exact (t.pull k).evaluateZ c (k.silent hs)
  exact (t.fst.integer hs).pair (g.pair (t.evaluateZ (negProgram (p.matrixVecZ l)) hs))

/-- Scale by the absolute determinant and negate for minimization. -/
theorem costCode (h : ∀ i, (F i).Valid Δ)
    (b : SP E (fun i ↦ .integerMatrix (F i).B))
    (p : SP E (fun i ↦ .integerMatrix (F i).P))
    (m : SP E (fun i ↦ .idx (I i).m))
    {f : ∀ i, Vec ℤ (I i).n} (c : SP E (fun i ↦ .integerVector (f i))) :
    SP E (fun i ↦ .fractions (TrimodularIP.Short.integers (-(F i).cost (f i)))) := by
  have inv := b.integerInverse (fun i ↦ IP.Lattice.Inverse.ofDet (h i).nonsingular)
  have mat : SP E (fun i ↦ .mat (overQ (IP.Lattice.numerator (F i).B * (F i).P))) := by
    refine (inv.snd.matrixMul p m).congr fun i ↦ congrArg Value.mat ?_
    exact Matrix.map_mul.symm
  have num : SP E (fun i ↦ .integerVector ((F i).cost (f i))) := by
    refine m.vector fun D k hj ↦ ?_
    exact ((c.pull k).dot ((mat.pull k).matrixColumn hj)).congr fun i ↦
      congrArg Value.rat ((Int.castRingHom ℚ).map_vecMul
        (IP.Lattice.numerator (F i.1).B * (F i.1).P) (f i.1) i.2).symm
  exact (negProgram num).both (m.vector fun D _ _ ↦
    (Run.oneQ D).congr fun _ ↦ by simp [TrimodularIP.Short.integers])

end GroupOptimization.GeneralDeltaIP.Pivot.Data
