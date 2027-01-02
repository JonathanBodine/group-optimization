import TrimodularIP.SearchCode.Gap
import TrimodularIP.Algorithm.OddPrices

/-! # Denominator two, computing the small-gap prices as fraction pairs -/

noncomputable section
namespace GroupOptimization.TrimodularIP.UnitBox.Chart

open Matrix Circuits GroupSFM GroupSFM.Machine GroupConstrainedIP Certificates IP Polyhedra Margin
open GroupOptimization.TrimodularIP.Positive
open scoped Classical

variable {m n : ℕ} {X : UnitBox (Fin m) n} {v : Point n}
    {D : Matrix (X.Tight v) (Fin n) ℤ} {c : Fractions m} {r : Vec ℤ n}

def scaled (A : Mat ℤ m n) (c : Fractions m) (r : Vec ℤ n) := clearVec c ⬝ᵥ (A *ᵥ r)

theorem clear_real (c : Fractions m) :
    realVec (clearVec c) = (factor c : ℝ) • liftQ c.val := by
  ext i
  have e : ((clearVec c i : ℤ) : ℚ) = (factor c : ℚ) * c.val i := congrFun (cleared c) i
  simpa [liftQ] using congrArg (fun q : ℚ ↦ (q : ℝ)) e

theorem scaled_val :
    (scaled (Pad.matrix D) c r : ℝ) =
      (factor c : ℝ) * ((liftQ c.val ∘ Subtype.val) ⬝ᵥ realVec (D *ᵥ r)) := by
  rw [scaled, cast_dot_chart, clear_real, smul_dotProduct, smul_eq_mul, cost_eq]

theorem scaled_pos (hd : 0 < (liftQ c.val ∘ Subtype.val) ⬝ᵥ realVec (D *ᵥ r)) :
    0 < scaled (Pad.matrix D) c r := by
  apply Int.cast_pos (R := ℝ) |>.mp
  rw [scaled_val]
  exact mul_pos (by exact_mod_cast positive c) hd

def bill (X : UnitBox (Fin m) n) (c : Fractions m) (d : ℤ) (hd : 0 < d) : Fractions m where
  num i := (if i ∈ X.fixed then d else 0) + clearVec c i
  den _ := d.toNat
  pos _ := by omega

theorem bill_val (hd : 0 < (liftQ c.val ∘ Subtype.val) ⬝ᵥ realVec (D *ᵥ r)) :
    liftQ (bill X c _ (scaled_pos hd)).val ∘ Subtype.val = X.oddPrices v
      (liftQ c.val ∘ Subtype.val) ((liftQ c.val ∘ Subtype.val) ⬝ᵥ realVec (D *ᵥ r)) := by
  ext i
  have hc := congrFun (clear_real c) i.val
  rw [realVec_apply,Pi.smul_apply,smul_eq_mul] at hc
  have he : (↑(scaled (Pad.matrix D) c r).toNat : ℝ) = (scaled (Pad.matrix D) c r : ℝ) := by
    exact_mod_cast Int.toNat_of_nonneg (scaled_pos hd).le
  have hp : 0 < (factor c : ℝ) := by exact_mod_cast positive c
  rw [Function.comp_apply, liftQ, bill, Fractions.val, oddPrices, Function.comp_apply]
  simp only [Rat.cast_div, Rat.cast_intCast, Rat.cast_natCast]
  simp only [Int.cast_add, apply_ite Int.cast,
    Int.cast_zero, he, scaled_val, hc]
  change _ = (if i.val ∈ X.fixed then (1:ℝ) else 0) + _
  split <;> field_simp
  ring

section
variable {Ω : Type} {E : Env Ω} {m n : Ω → ℕ}
    {X : ∀ i, UnitBox (Fin (m i)) (n i)} {w r : ∀ i, Vec ℤ (n i)}
    {A : ∀ i, Mat ℤ (m i) (n i)} {c : ∀ i, Fractions (m i)} {d : Ω → ℤ}

theorem scaledCode (ha : SP E (fun i ↦ .integerMatrix (A i)))
    (hc : SP E (fun i ↦ .fractions (c i))) (hr : SP E (fun i ↦ .integerVector (r i))) :
    SP E (fun i ↦ .rat (scaled (A i) (c i) (r i))) := by
  refine ((clearProgram hc).dot (Short.Translation.productCode ha hr)).congr fun i ↦ ?_
  simp [scaled,dotProduct]

theorem billCode (h : SP E (fun i ↦ (X i).encoded (w i)))
    (hc : SP E (fun i ↦ .fractions (c i))) (hd : SP E (fun i ↦ .rat (d i)))
    (hp : ∀ i, 0 < d i) : SP E (fun i ↦ .fractions (bill (X i) (c i) (d i) (hp i))) := by
  apply Run.both
  · refine hc.fst.len.vector fun F l hj ↦ ?_
    have a := (h.snd.snd.fst.pull l).get (i := fun i ↦ i.2) hj
    exact ((a.iteQ (hd.pull l) (Run.zeroQ F)).addQ (((clearProgram hc).pull l).entry hj)).congr
      fun i ↦ by simp [bill,apply_ite Int.cast]
  refine hc.fst.len.vector fun _ l _ ↦ ?_
  exact (hd.pull l).congr fun i ↦ congrArg Value.rat (by
    change (d i.1 : ℚ) = (↑(d i.1).toNat : ℚ)
    exact_mod_cast (Int.toNat_of_nonneg (hp i.1).le).symm)

end
end GroupOptimization.TrimodularIP.UnitBox.Chart
