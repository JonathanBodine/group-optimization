import TrimodularIP.SupportCode.Code
import TrimodularIP.SupportCode.Transfer

/-! # Lemma 3.3(b) on a padded chart with rational slack readout -/

set_option autoImplicit false
noncomputable section

namespace GroupOptimization.TrimodularIP.UnitBox.SupportCode

open Matrix Finset Function Circuits Polyhedra IP GroupConstrainedIP Certificates GroupSFM
open GroupSFM.Machine Representatives
open scoped Classical


variable {Ω : Type} {E : Env Ω} {m n : Ω → ℕ} {A : ∀ i, Mat ℤ (m i) (n i)}
  {r : ∀ i, Vec ℤ (m i)} {x : ∀ i, Vec ℚ (m i)} {S : ∀ i, Finset (Fin (m i))}
  {b : Ω → ℚ} {j : ∀ i, Fin (m i)}

/-- Clamping at zero preserves all the tight positions, and avoids a sign
condition on the unused entries. -/
def clamp {d : ℕ} (x : Vec ℚ d) := fun i ↦ max 0 (x i)

theorem clampCode (hx : SP E (fun i ↦ .rats (x i))) :
    SP E (fun i ↦ .rats (clamp (x i))) := by
  refine hx.len.vector fun D t hj ↦ ?_
  have y := (hx.pull t).entry hj
  exact (((Run.zeroQ D).leQ y).iteQ y (Run.zeroQ D)).congr fun i ↦ by
    simp [clamp,max_def]

theorem chosenAllCode (ha : SP E (fun i ↦ .integerMatrix (A i)))
    (hr : SP E (fun i ↦ .integerVector (r i))) (hx : SP E (fun i ↦ .rats (x i))) :
    SP E (fun i ↦ .mask (chosen (A i) (r i) (x i))) := by
  refine (ha.len.eq (Run.zero E)).branchOn ?_ ?_
  · intro D t
    refine (ha.pull t).len.univ.congr fun i ↦ congrArg Value.mask ?_
    ext j
    have he : m i.val = 0 := i.property
    exact (Nat.not_lt_zero _ (j.isLt.trans_le he.le)).elim
  intro D t
  let z (i : {i // ¬ m i = 0}) : Fin (m i.val) := ⟨0,Nat.pos_of_ne_zero i.property⟩
  exact chosenCode (ha.pull t) (((ha.pull t).line (i := z) (Run.zero D)).len)
    (hr.pull t) (hx.pull t)

end GroupOptimization.TrimodularIP.UnitBox.SupportCode

namespace GroupOptimization.TrimodularIP.UnitBox

open Matrix Finset Function Circuits Polyhedra IP GroupConstrainedIP Certificates GroupSFM
open GroupSFM.Machine Representatives SupportCode
open scoped Classical

/-- Timed row selection uses only the padded chart, representative and rational
position costs. The congruence and cost promises are needed on tight indices alone. -/
theorem closeRowsCode {Ω : Type} {E : Env Ω} {m n : Ω → ℕ}
    {X : ∀ i, UnitBox (Fin (m i)) (n i)} {v u : ∀ i, Vec ℝ (n i)}
    {B : ∀ i, Mat ℤ (n i) (n i)} {D : ∀ i, Matrix ((X i).Tight (v i)) (Fin (n i)) ℤ}
    {p : Ω → ℤ} {w H : ∀ i, Vec ℤ (n i)} {r : ∀ i, Vec ℤ (m i)}
    {x : ∀ i, Vec ℚ (m i)} {K : Ω → ℕ}
    (h : ∀ i, (X i).Coordinates (v i) (B i) (D i) (w i) (p i))
    (ht : ∀ i, ChartTest (B i) (v i) (w i) (p i) (H i))
    (hu : ∀ i, (X i).Feasible (u i))
    (hx : ∀ i (j : (X i).Tight (v i)), (x i j.val : ℝ) =
      (realMat (D i) *ᵥ coordinatesOf (B i) (v i) (u i)) j)
    (ha : ∀ i (y : Vec ℤ (n i)), (r i ∘ Subtype.val) ⬝ᵥ (D i *ᵥ y) ≡ H i ⬝ᵥ y [ZMOD p i])
    (hb : ∀ i, cost (realVec (r i ∘ Subtype.val))
      (realMat (D i) *ᵥ coordinatesOf (B i) (v i) (u i)) ≤ (K i : ℝ))
    (hd : SP E (fun i ↦ .integerMatrix (Positive.Pad.matrix (D i))))
    (hr : SP E (fun i ↦ .integerVector (r i))) (hc : SP E (fun i ↦ .rats (x i))) :
    ∃ J : ∀ i, Finset (Fin (m i)), SP E (fun i ↦ .mask (J i)) ∧
      ∀ i, ∃ μ, (X i).CloseRows (u i) (K i) (J i) (p i) μ := by
  refine ⟨_,chosenAllCode hd hr (clampCode hc),fun i ↦
    selected_close (h i) (ht i) (hu i) (fun _ ↦ le_max_left _ _) ?_ (ha i) (hb i)⟩
  ext j
  change ((max 0 (x i j.val) : ℚ) : ℝ) = _
  have hn : 0 ≤ x i j.val := by
    have he : 0 ≤ (x i j.val : ℝ) := by rw [hx]; exact ((h i).bounds (hu i)).1 j
    exact_mod_cast he
  rw [max_eq_right hn,hx]

end GroupOptimization.TrimodularIP.UnitBox
