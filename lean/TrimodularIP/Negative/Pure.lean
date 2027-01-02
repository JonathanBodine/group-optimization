import TrimodularIP.Negative.Cover
import TrimodularIP.Negative.Theorem

/-!
# Pure faces, both orientations, and the chart

This transfers the two signed hypotheses to the position LP. The LP
keeps all positions of the original instance, including those with
zero budget.
-/

noncomputable section

namespace GroupOptimization.TrimodularIP.Negative

open Circuits Matrix Sites Representatives Marked Finset Function
open scoped Classical

variable {ι κ τ : Type} {n : ℕ} {D : Matrix ι (Fin n) ℤ}
  {F : Matrix κ (Fin n) ℝ} {γ : Fin n → ℤ}

variable [Fintype ι] {L : (Fin n → ℝ) →ₗ[ℝ] ℝ} {z : Fin n → ℝ}
  {j : κ} {h P Q : ι → ℤ}

/-- Evaluating h on a position vector preserves the original residue. -/
theorem residues (hM : MassRows D F γ)
    (he : ∀ x, realVec h ⬝ᵥ (realMat D *ᵥ x) = gain F j x) (r : Fin n → ℤ) :
    (¬ (3:ℤ) ∣ h ⬝ᵥ (D *ᵥ r) ↔ Charged γ r) ∧
    ((3:ℤ) ∣ h ⬝ᵥ (D *ᵥ r) - 2 ↔ TargetResidue γ r) := by
  obtain ⟨t,ht⟩ := hM.gain_eq r j
  have h' := (he (realVec r)).trans ht
  rw [← realVec_mulVec, realVec_dot] at h'
  have e := Int.cast_injective (α := ℝ) h'
  unfold Charged TargetResidue
  omega

variable [Fintype (Dir (columns D))]

theorem chart_pack (hM : MassRows D F γ) {w : Dir (columns D) → ℝ}
    (hw : Fits (realMat D *ᵥ z) w) :
    ∃ r : Dir (columns D) → Fin n → ℤ, (∀ q, D *ᵥ r q = q.vec) ∧
      Packing D z r w ∧ realMat D *ᵥ displacement r w = load w := by
  choose r hr using fun q : Dir (columns D) ↦ hM.rounding.lift q.mem
  have e : realMat D *ᵥ displacement r w = load w := by
    rw [positions_displacement]
    apply sum_congr rfl
    intro q _
    rw [← realVec_mulVec,hr]
  refine ⟨r,hr,⟨hw.nn,?_,e.trans_le hw.le⟩,e⟩
  intro q _
  unfold PositionRay
  rw [hr]
  exact ⟨q.circ,q.nn⟩

theorem target_cap (hM : MassData D F γ L z)
    (he : ∀ x, realVec h ⬝ᵥ (realMat D *ᵥ x) = gain F j x) :
    Cap (realMat D *ᵥ z) (fun q : Dir (columns D) ↦ (3:ℤ) ∣ h ⬝ᵥ q.vec - 2) 2 := by
  intro w hw hs
  obtain ⟨r,hr,hp,_⟩ := chart_pack hM.rows hw
  apply le_trans _ (hp.target_weight hM)
  apply sum_le_sum
  intro q _
  rcases (show 0 ≤ w q from hw.nn q).eq_or_lt with hz|hz
  · simp [← hz]
  have ht := (residues hM.rows he (r q)).2.mp (by rw [hr]; exact hs q hz)
  simp [ht]

/-- Instance of a signed gain bound, at the same z, for the given
choice of loose row and this LP's finite index type. -/
def SignedAt (D : Matrix ι (Fin n) ℤ) [Fintype (Dir (columns D))]
    (F : Matrix κ (Fin n) ℝ) (z : Fin n → ℝ) (j : κ) (g B : ℝ) : Prop :=
  ∀ (r : Dir (columns D) → Fin n → ℤ) (w : Dir (columns D) → ℝ),
    Packing D z r w → (∀ q, 0 < w q → gain F j (realVec (r q)) = g) →
    (∀ y, OnSupportFace D (displacement r w) y → 0 ≤ g * gain F j y) →
    ∑ q, w q ≤ B

theorem pure_cap (hM : MassData D F γ L z)
    (he : ∀ x, realVec h ⬝ᵥ (realMat D *ᵥ x) = gain F j x)
    {Bp Bn : ℝ} (hpos : SignedAt D F z j 1 Bp) (hneg : SignedAt D F z j (-2) Bn) :
    Pure (columns D) h (realMat D *ᵥ z) (2 + max Bp Bn) := by
  intro P Q hr
  let p := fun q : Dir (columns D) ↦
    live h q ∧ Q ⬝ᵥ q.vec = 0 ∧ ¬ (3:ℤ) ∣ h ⬝ᵥ q.vec - 2
  suffices hc : Cap (realMat D *ᵥ z) p (max Bp Bn) by
    apply ((target_cap hM he).union hc).mono
    intro q hq
    by_cases ht : (3:ℤ) ∣ h ⬝ᵥ q.vec - 2
    · exact Or.inl ht
    exact Or.inr ⟨hq.1,hq.2,ht⟩
  intro w hw hs
  obtain ⟨r,hray,hp,hd⟩ := chart_pack hM.rows hw
  have hQ : pay Q (load w) = 0 := by
    rw [load_eval]
    apply sum_eq_zero
    intro q _
    rcases (show 0 ≤ w q from hw.nn q).eq_or_lt with hz|hz
    · simp [← hz]
    rw [pay_cast,(hs q hz).2.1,Int.cast_zero,mul_zero]
  have hface (y : Fin n → ℝ) (hy : OnSupportFace D (displacement r w) y) :
      pay Q (realMat D *ᵥ y) = 0 ∧ 0 ≤ pay P (realMat D *ᵥ y) := by
    refine ⟨pay_zero_of_subset hr.right (load_nn hw.nn) hQ ?_,pay_nn hr.left hy.1⟩
    rw [← hd]
    exact fun i hi hi' ↦ hi (hy.2 i hi')
  have hg (q) (hq : 0 < w q) :
      gain F j (realVec (r q)) = 1 ∨ gain F j (realVec (r q)) = -2 := by
    have e := residues hM.rows he (r q)
    rw [hray] at e
    exact hM.rows.other_gains (hp.rays q hq) (e.1.mp (hs q hq).1)
      (mt e.2.mpr (hs q hq).2.2) j
  rcases hr.form with hf|hf
  · have hn (y) (hy : OnSupportFace D (displacement r w) y) : 0 ≤ gain F j y := by
      rw [← he]
      change 0 ≤ pay h (realMat D *ᵥ y)
      rw [← hf (realMat D *ᵥ y) ⟨y,rfl⟩,(hface y hy).1,sub_zero]
      exact (hface y hy).2
    apply le_trans (hpos r w hp ?_ ?_) (le_max_left _ _)
    · intro q hq
      exact (hg q hq).resolve_right (by linarith [hn _ (hp.member hq)])
    · intro y hy
      simpa using hn _ hy
  have hn (y) (hy : OnSupportFace D (displacement r w) y) : gain F j y ≤ 0 := by
    rw [← he]
    change pay h (realMat D *ᵥ y) ≤ 0
    rw [← hf (realMat D *ᵥ y) ⟨y,rfl⟩,(hface y hy).1]
    exact sub_nonpos.mpr (hface y hy).2
  apply le_trans (hneg r w hp ?_ ?_) (le_max_right _ _)
  · intro q hq
    exact (hg q hq).resolve_left (by linarith [hn _ (hp.member hq)])
  · intro y hy
    linarith [hn y hy]

end GroupOptimization.TrimodularIP.Negative
