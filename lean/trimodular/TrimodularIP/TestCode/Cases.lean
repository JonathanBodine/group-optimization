import TrimodularIP.TestCode.Guards

/-!
# Decision program after the vertex LP
-/

noncomputable section

namespace GroupOptimization.TrimodularIP.UnitBox.Test

open Matrix Circuits Polyhedra IP GroupConstrainedIP GroupSFM GroupSFM.Machine Finset Margin Certificates
open scoped Classical

variable {Ω : Type} {I : Ω → Test} {x : ∀ i, Fractions (I i).n}
    {y : ∀ i, Fractions ((I i).m + (I i).m)}

/-- Branch to the fractional-vertex algorithm only after the threshold
has passed and at least one coordinate failed the integrality test. -/
theorem fractional (h : FractionalTrials)
    (hx : Binary (fun i ↦ (I i).src) (fun i ↦ .fractions (x i)))
    (hy : Binary (fun i ↦ (I i).src) (fun i ↦ .fractions (y i)))
    (hv : ∀ i, (I i).X.Vertex (liftQ (x i).val))
    (ho : ∀ i, SearchLP.Optimal (FaceLP.rows (I i).X) (FaceLP.rhs (I i).X ∅ 0)
      (I i).w (x i).val (y i).val)
    (hg : ∀ i, 0 ≤ gap (I i).w (I i).t (liftQ (x i).val))
    (hi : ∀ i, ¬IntegralPoint (liftQ (x i).val)) :
    Procedure (fun i ↦ (I i).src) (fun i ↦ (I i).ok) := by
  have a := arg (I := I)
  exact h (X := fun i ↦ (I i).X) (w := fun i ↦ (I i).w) (t := fun i ↦ (I i).t)
    (T := fun i ↦ (I i).T) (x := x) (c := fun i ↦ FaceLP.prices (I i).X (x i).val (y i))
    a.fst a.snd.fst a.snd.snd.fst a.snd.snd.snd hx (priceCode hx hy)
    (fun i ↦ (I i).full) (fun i ↦ (I i).small)
    hv hi (fun i ↦ FaceLP.optimal_prices (ho i)) hg

theorem vertex (h : FractionalTrials)
    (hx : Binary (fun i ↦ (I i).src) (fun i ↦ .fractions (x i)))
    (hy : Binary (fun i ↦ (I i).src) (fun i ↦ .fractions (y i)))
    (hv : ∀ i, (I i).X.FaceAnswer (I i).w ∅ 0 (some (liftQ (x i).val)))
    (ho : ∀ i, SearchLP.Optimal (FaceLP.rows (I i).X) (FaceLP.rhs (I i).X ∅ 0)
      (I i).w (x i).val (y i).val) :
    Procedure (fun i ↦ (I i).src) (fun i ↦ (I i).ok) := by
  let P := fun i ↦ 0 ≤ gap (I i).w (I i).t (liftQ (x i).val)
  refine Procedure.branch (C := P) (gapCode hx) ?_ ?_
  · let f := Subtype.val (p := P)
    let Q := fun i : {i // P i} ↦ IntegralPoint (liftQ (x (f i)).val)
    refine Procedure.branch (C := Q) (integralCode (hx.pull f)) ?_ ?_
    · exact (yes (I := fun i : {i // Q i} ↦ I i.1.1)).result fun i ↦
        (I i.1.1).accept _ (hv i.1.1).2.1 i.1.2 i.2
    let g := fun i : {i // ¬ Q i} ↦ i.1.1
    exact fractional h (hx.pull g) (hy.pull g) (fun i ↦ (hv (g i)).2.1)
      (fun i ↦ ho (g i)) (fun i ↦ i.1.2) (fun i ↦ i.2)
  exact (no (I := fun i : {i // ¬P i} ↦ I i.1)).result fun i ↦
    (I i.val).below _ (hv i.val) i.2

theorem first (h : FractionalTrials) : Procedure src ok := by
  choose b v e hn hp using fun j : Test ↦ j.solve_spec
  have r := (solveCode (I := id)).congr e
  let P := fun j ↦ b j = true
  have test : Binary src (fun j ↦ .bit (decide (P j))) :=
    r.fst.fst.congr fun j ↦ by simp [P]
  refine Procedure.branch test ?_ ?_
  · let f := Subtype.val (p := P)
    choose x y eq hv ho using fun j : {j // P j} ↦ hp j.val j.property
    have z := (r.snd.pull f).congr eq
    exact vertex (I := f) h z.fst z.snd hv ho
  exact (no (I := fun j : {j // ¬P j} ↦ j.1)).result fun j ↦
    hn j.1 (Bool.eq_false_iff.mpr j.2)

end GroupOptimization.TrimodularIP.UnitBox.Test
