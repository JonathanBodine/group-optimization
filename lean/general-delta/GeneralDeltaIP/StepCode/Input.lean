import GeneralDeltaIP.FiberCode.Step
import GeneralDeltaIP.StoredLP.Results

/-! # Arithmetic for one cutting step

The list is a matrix of words. Evaluate each stored word against the gain
matrix and the original cost to build the restricted LP. The supplied
width bound is deliberately loose so it needs only index arithmetic.
-/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Gain

open Matrix Polyhedra GroupSFM GroupSFM.Machine GroupConstrainedIP Certificates
open TrimodularIP.Program TrimodularIP.Margin

namespace StepCode

variable {Ω : Type} {E : Env Ω} {n r : Ω → ℕ}
  {W : ∀ i, Mat ℤ (r i) (n i)} {t : ∀ i, Vec ℤ (r i)}
  {c x : ∀ i, Vec ℤ (n i)} {V : Ω → ℤ} {p : ∀ i, Price (r i)}

private theorem dot {u v : ∀ i, Vec ℤ (n i)}
    (a : SP E (fun i ↦ .integerVector (u i)))
    (b : SP E (fun i ↦ .integerVector (v i))) :
    SP E (fun i ↦ .rat (u i ⬝ᵥ v i : ℤ)) := by
  exact (a.dot b).congr fun _ ↦ by simp [dotProduct]

private theorem center (a : SP E (fun i ↦ .integerMatrix (W i)))
    (b : SP E (fun i ↦ .integerVector (t i)))
    (v : SP E (fun i ↦ .integerVector (x i))) :
    SP E (fun i ↦ .integerVector (W i *ᵥ x i - t i)) := by
  have z := a.matrixVecZ v
  refine b.len.vector fun _ l j ↦ ?_
  exact (((z.pull l).entry j).subQ ((b.pull l).entry j)).congr fun _ ↦ by simp

/-- Compute both arrays in list order, even if no word has been stored yet. -/
theorem input (M : ℕ) {J : Ω → Task} {I : ∀ i, Box (J i).n}
    {c : ∀ i, Fin (J i).n → ℤ} {xs : ∀ i, List (Fin (J i).n → ℤ)}
    (arg : SP E (fun i ↦ (J i).test (I i) (c i) (V i)))
    (list : SP E (fun i ↦ WordList.encode (xs i))) :
    SP E (fun i ↦ priceInput (2 * (J i).n * M) ((J i).fiber.rows (xs i))
      (bounds (c i) (V i) (xs i))) := by
  have gain := arg.fst.fst.snd.fst
  have cost := arg.fst.snd.snd
  have B := ((Run.const E 2).mul cost.len).mul (Run.const E M)
  have rows : SP E (fun i ↦ .integerMatrix ((J i).fiber.rows (xs i))) := by
    refine list.len.vec fun _ l j ↦ ?_
    have v := (list.pull l).get (i := fun i ↦ i.2) j
    exact center (gain.fst.pull l) (gain.snd.pull l) v
  have rhs : SP E (fun i ↦ .integerVector (bounds (c i) (V i) (xs i))) := by
    refine list.len.vector fun _ l j ↦ ?_
    have v := (list.pull l).get (i := fun i ↦ i.2) j
    exact ((dot (cost.pull l) v).subQ (arg.snd.pull l)).congr fun _ ↦ by
      simp only [bounds, Int.cast_sub]
      rfl
  exact arg.fst.fst.fst.both ((B.both gain.snd.len).both (rows.both rhs))

/-- Form the integral pricing objective by reading columns of the gain matrix. -/
theorem objective (a : SP E (fun i ↦ .integerMatrix (W i)))
    (b : SP E (fun i ↦ .integerVector (c i)))
    (price : SP E (fun i ↦ (p i).encode)) :
    SP E (fun i ↦ .integerVector ((p i).objective (W i) (c i))) := by
  refine b.len.vector fun D l j ↦ ?_
  have col : SP D (fun i ↦ .integerVector ((W i.1)ᵀ i.2)) := by
    refine (a.len.pull l).vector fun _ k d ↦ ?_
    exact (((a.pull l).pull k).get (i := fun i ↦ i.2) d).entry (j.pull k)
  have z := (price.fst.pull l).mulQ ((b.pull l).entry j)
  exact (z.subQ (dot col (price.snd.pull l))).congr fun _ ↦ by
    simp only [Price.objective, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Int.cast_sub,
      Int.cast_mul]
    rfl

/-- Compare the relaxed minimum to the scaled intercept. -/
theorem test (b : SP E (fun i ↦ .integerVector (c i)))
    (v : SP E (fun i ↦ .rat (V i))) (target : SP E (fun i ↦ .integerVector (t i)))
    (price : SP E (fun i ↦ (p i).encode))
    (word : SP E (fun i ↦ .integerVector (x i))) :
    SP E (fun i ↦ .bit (decide ((p i).den * V i - (p i).num ⬝ᵥ t i ≤ c i ⬝ᵥ x i))) := by
  have z := (price.fst.mulQ v).subQ (dot price.snd target)
  exact (z.leQ (dot b word)).iff fun _ ↦ by norm_cast

end StepCode

end GroupOptimization.GeneralDeltaIP.Gain
