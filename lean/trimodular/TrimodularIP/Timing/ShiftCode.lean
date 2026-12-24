import TrimodularIP.Timing.Fractions

/-!
Program for the integral shift and its image.
-/

noncomputable section

namespace GroupOptimization.TrimodularIP.Short.Translation

open Matrix Polyhedra IP GroupConstrainedIP Certificates GroupSFM GroupSFM.Machine
open scoped Classical

open Program
variable {Ω : Type*} {E : Env Ω} {m n : Ω → ℕ}
    {M : ∀ u, Mat ℤ (m u) (n u)} {b : ∀ u, Vec ℤ (m u)} {v : ∀ u, Fractions (n u)}

theorem shiftCode (hs : ∀ i, E.oracle i = silent) (hv : SP E (fun i ↦ .fractions (v i))) :
    ISP E (fun i ↦ .integerVector (shift (v i).val)) := by
  simp only [shift_eq]
  refine (hv.fst.len.integer hs).vec fun _ l hj ↦ ?_
  have hx := (hv.fst.pull l).entry hj
  have hd := (hv.snd.pull l).entry hj
  exact ISP.quotientZ (a := fun j ↦ (v j.1).num j.2)
    (b := fun j ↦ ((v j.1).den j.2 : ℤ)) (l.silent hs) hx
    (hd.congr fun _ ↦ by simp)

theorem productCode {x : ∀ u, Vec ℤ (n u)}
    (hm : SP E (fun i ↦ .integerMatrix (M i))) (hx : SP E (fun i ↦ .integerVector (x i))) :
    SP E (fun i ↦ .integerVector (M i *ᵥ x i)) := by
  have hM : SP E (fun i ↦ .mat (overQ (M i))) := hm
  have hX : SP E (fun i ↦ .rats (intVec ℚ (x i))) := hx
  exact (hM.mulVec hX).congr fun _ ↦ congrArg Value.rats (CircuitRows.product _ _)

def divide {m : ℕ} (x : Vec ℤ m) (d : ℕ) : Vec ℤ m :=
  fun j ↦ x j / d

theorem divideCode {x : ∀ i, Vec ℤ (m i)} {d : Ω → ℕ}
    (hs : ∀ i, E.oracle i = silent) (hx : SP E (fun i ↦ .integerVector (x i)))
    (hd : SP E (fun i ↦ .rat (d i))) :
    ISP E (fun i ↦ .integerVector (divide (x i) (d i))) := by
  refine (hx.len.integer hs).vec fun _ l hi ↦ ?_
  exact ISP.quotientZ (a := fun j ↦ x j.1 j.2)
    (b := fun j ↦ (d j.1 : ℤ)) (l.silent hs) ((hx.pull l).entry hi)
    ((hd.pull l).congr fun _ ↦ by simp)

theorem imagesCode
    (hs : ∀ i, E.oracle i = silent)
    (hm : SP E (fun i ↦ .integerMatrix (M i))) (hv : SP E (fun i ↦ .fractions (v i))) :
    ISP E (fun i ↦ .pair
      (.integerVector (divide (-imageNum (M i) (v i)) (factor (v i))))
      (.integerVector (divide (imageNum (M i) (v i)) (factor (v i))))) := by
  have hx := productCode hm (clearProgram hv)
  have hy := factors hv
  exact (divideCode hs (negProgram hx) hy).pair (divideCode hs hx hy)

end GroupOptimization.TrimodularIP.Short.Translation
