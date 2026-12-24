import TrimodularIP.SearchCode.PaddedLabel
import TrimodularIP.Timing.ShiftCode
import TrimodularIP.Algorithm.Shift

/-! # Computations for the optimality gap and trial ray -/

noncomputable section
namespace GroupOptimization.TrimodularIP.UnitBox.Chart

open Matrix Circuits GroupSFM GroupSFM.Machine GroupConstrainedIP Certificates IP Polyhedra Margin
open GroupOptimization.TrimodularIP.Positive
open scoped Classical

variable {m n : ℕ} {X : UnitBox (Fin m) n} {v : Point n}
    {D : Matrix (X.Tight v) (Fin n) ℤ}

def gapQ (w : Vec ℤ n) (t : ℤ) (x : Query n) := intVec ℚ w ⬝ᵥ x - t
def costQ (A : Mat ℤ m n) (c : Fractions m) (y : Vec ℤ n) :=
  c.val ⬝ᵥ intVec ℚ (A *ᵥ y)

theorem gap_val (w : Vec ℤ n) (t : ℤ) (x : Query n) :
    (gapQ w t x : ℝ) = gap w t (liftQ x) := by
  simp [gapQ,gap,liftQ,dotProduct,intVec]

theorem cost_val (c : Fractions m) (y : Vec ℤ n) :
    (costQ (Pad.matrix D) c y : ℝ) =
      (liftQ c.val ∘ Subtype.val) ⬝ᵥ realVec (D *ᵥ y) := by
  rw [← cost_eq]
  simp [costQ, liftQ, dotProduct, intVec]

section
variable {Ω : Type} {E : Env Ω} {m n : Ω → ℕ}
    {X : ∀ i, UnitBox (Fin (m i)) (n i)} {x : ∀ i, Query (n i)}
    {w y : ∀ i, Vec ℤ (n i)} {t : Ω → ℤ} {c : ∀ i, Fractions (m i)}
    {D : ∀ i, Matrix ((X i).Tight (liftQ (x i))) (Fin (n i)) ℤ}
    {A : ∀ i, Mat ℤ (m i) (n i)} {o : ∀ i, Option (Vec ℤ (n i))}

theorem gapCode (hw : SP E (fun i ↦ .integerVector (w i))) (ht : SP E (fun i ↦ .rat (t i)))
    (hx : SP E (fun i ↦ .rats (x i))) :
    SP E (fun i ↦ .rat (gapQ (w i) (t i) (x i))) :=
  (hw.dot hx).subQ ht

theorem costCode (ha : SP E (fun i ↦ .integerMatrix (A i)))
    (hc : SP E (fun i ↦ .fractions (c i))) (hy : SP E (fun i ↦ .integerVector (y i))) :
    SP E (fun i ↦ .rat (costQ (A i) (c i) (y i))) :=
  hc.fractionValues.dot (Short.Translation.productCode ha hy)

theorem underCode (hg : SP E (fun i ↦ .rat (gapQ (w i) (t i) (x i))))
    (ha : SP E (fun i ↦ .integerMatrix (Pad.matrix (D i))))
    (hc : SP E (fun i ↦ .fractions (c i))) (ho : SP E (fun i ↦ Label.packed (o i))) :
    SP E (fun i ↦ .bit (decide (UnderGap (D i) (liftQ (c i).val ∘ Subtype.val)
      (w i) (t i) (o i)))) := by
  have q := costCode (y := fun i ↦ (o i).getD 0) ha hc ho.snd
  refine (ho.fst.holds.conj (q.leQ hg)).iff fun i ↦ ?_
  cases o i with
  | none => simp [UnderGap]
  | some y =>
    simp only [Option.isSome_some, true_and, Option.getD_some, UnderGap]
    rw [← Rat.cast_le (K := ℝ), cost_val, gap_val]

theorem smallCode {a b : Ω → ℚ} (hg : SP E (fun i ↦ .rat (a i)))
    (hc : SP E (fun i ↦ .rat (b i))) :
    SP E (fun i ↦ .bit (decide (0 < (b i : ℝ) ∧ (a i : ℝ) ≤ 2 * (b i : ℝ)))) := by
  refine (((Run.zeroQ E).ltQ hc).conj (hg.leQ ((Run.literalInt E 2).mulQ hc))).iff
    fun i ↦ ?_
  norm_cast

end
end GroupOptimization.TrimodularIP.UnitBox.Chart
