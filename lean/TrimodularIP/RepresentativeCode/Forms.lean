import TrimodularIP.RepresentativeCode.SectionCode
import TrimodularIP.RepresentativeCode.Choice

/-! # Integral color forms computed by the normalized section -/

set_option autoImplicit false
noncomputable section

namespace GroupOptimization.TrimodularIP.RepresentativeCode

open Matrix Finset Circuits Representatives Polyhedra IP GroupConstrainedIP GroupSFM GroupSFM.Machine
open scoped Classical

variable {m n p : ℕ} {M : Mat ℤ m n}

open Sites

variable {A : Mat ℚ n m} {I : Finset (Fin n)} {r : Fin n → ℤ}
    {c : Fin n → Fin p} {x : Fin n → ℝ} {k : Fin n → ℤ}

def exteriorForm (I : Finset (Fin n)) (L : Mat ℤ n n) (k : Fin n → ℤ) :=
  hide I (k ᵥ* L)

theorem exterior_eval (I : Finset (Fin n)) (L : Mat ℤ n n) (k : Fin n → ℤ)
    (x : Fin n → ℝ) : realVec (exteriorForm I L k) ⬝ᵥ x =
      realVec k ⬝ᵥ (realMat L *ᵥ hide I x) := by
  have h : realVec (k ᵥ* L) = realVec k ᵥ* realMat L := by
    ext i
    simp [vecMul,dotProduct,realMat]
  rw [dotProduct_mulVec,← h,exteriorForm,← hide_realVec]
  exact sum_congr rfl fun i _ ↦ by by_cases hi : i ∈ I <;> simp [hide,hi]

theorem exterior_realizes (hv : UnitSpace (image A)) {w : Fin n → ℤ}
    (h : Realizes (image A) I k w) :
    Realizes (image A) I k (exteriorForm I (liftMatrix A I hv) k) := by
  refine ⟨fun i hi ↦ hide_of_mem _ hi,fun x hx ↦ ?_⟩
  rw [exterior_eval,liftReal]
  have hn := normal A I hv (hide_mem I hx)
  rw [← h.eq _ hn.1,← h.eq _ hx]
  apply sum_congr rfl
  intro i _
  by_cases hi : i ∈ I
  · simp [h.exterior i hi]
  have e := congrFun hn.2.1 i
  rw [show (extend (sectionMatrix A I) *ᵥ hide I x) i = x i by simpa [hide,hi] using e]

def computed (I : Finset (Fin n)) (L : Mat ℤ n n) (r : Fin n → ℤ)
    (c : Fin n → Fin p) (d : Fin p) := exteriorForm I L (colorRow I r c d)

theorem computed_spec (s : ColoringSetup (image A) I p r) (hc : Valid (image A) I c) :
    ColorForms (image A) I r c (computed I (liftMatrix A I s.unit) r c) := by
  intro d
  obtain ⟨_,h⟩ := s.color_descent hc d
  exact exterior_realizes s.unit h

variable {Ω : Type*} {E : Env Ω} {m n p : Ω → ℕ}
    {A : ∀ u, Mat ℚ (m u) (n u)} {I : ∀ u, Finset (Fin (n u))}
    {c : ∀ u, Fin (n u) → Fin (p u)} {a b : ∀ u, Fin (p u)}
    {L : ∀ u, Fin (n u) → Fin (n u)} {σ : ∀ u, Fin (n u) → ℤ}
    {B : ∀ u, Mat ℤ (n u) (n u)} {r : ∀ u, Fin (n u) → ℤ} {d : ∀ u, Fin (p u)}

    {w : ∀ u, Fin (n u) → ℤ}

theorem exteriorCode (hI : SP E (fun u ↦ .mask (I u)))
    (hB : SP E (fun u ↦ .integerMatrix (B u))) (hw : SP E (fun u ↦ .integerVector (w u))) :
    SP E (fun u ↦ .integerVector (exteriorForm (I u) (B u) (w u))) := by
  have hq : SP E (fun u ↦ .mat (overQ (B u))) := hB
  refine hI.len.vector fun D l hi ↦ ?_
  have hv := (hw.pull l).dot ((hq.pull l).matrixColumn hi)
  exact (((hI.pull l).mem hi).iteQ (Run.zeroQ D) hv).congr fun u ↦ by
    by_cases he : u.2 ∈ I u.1 <;> simp [he,exteriorForm,hide,vecMul,dotProduct,overQ]

theorem computedCode (hp : SP E (fun u ↦ .idx (p u))) (hI : SP E (fun u ↦ .mask (I u)))
    (hr : SP E (fun u ↦ .integerVector (r u)))
    (hc : SP E (fun u ↦ .indices fun j ↦ (c u j).val))
    (hB : SP E (fun u ↦ .integerMatrix (B u))) (hd : SP E (fun u ↦ .idx (d u).val)) :
    SP E (fun u ↦ .integerVector (computed (I u) (B u) (r u) (c u) (d u))) :=
  exteriorCode hI hB (colorCode hp hI hr hc hd)

end GroupOptimization.TrimodularIP.RepresentativeCode
