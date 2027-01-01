import GeneralDeltaIP.AstraPacking.MarkedPacking
import GeneralDeltaIP.BasicBox.Results

/-! # Rational supporting points for arbitrary integral equation blocks -/
noncomputable section
namespace GroupOptimization.GeneralDeltaIP.AstraPacking
open Matrix Finset Gain Paper.S7
open scoped Classical

variable {N h r m : ℕ} {G : Type} [AddCommGroup G]
  {T : Matrix (Fin h) (Fin N) ℤ} {W : Matrix (Fin r) (Fin N) ℤ}
  {γ : Fin N → G}

namespace Marks
variable {p d : ℕ} {w : ℝ} {a : Fin r → ℤ} {c z q : Fin N → ℤ}

theorem priced (T : Matrix (Fin h) (Fin N) ℤ) (x c : Fin N → ℝ)
    (box : ∀ i, 0 ≤ x i ∧ x i ≤ 1) :
    ∃ y : Fin N → ℝ, (∀ i, 0 ≤ y i ∧ y i ≤ 1) ∧
      realMatrix T *ᵥ y = realMatrix T *ᵥ x ∧ c ⬝ᵥ y ≤ c ⬝ᵥ x ∧
      ∀ w : Fin N → ℝ, On (free y) w → realMatrix T *ᵥ w = 0 → w = 0 := by
  let P (n : ℕ) := ∃ y : Fin N → ℝ, (∀ i, 0 ≤ y i ∧ y i ≤ 1) ∧
    realMatrix T *ᵥ y = realMatrix T *ᵥ x ∧ c ⬝ᵥ y ≤ c ⬝ᵥ x ∧ (free y).card = n
  have ex : ∃ n, P n := ⟨_, x, box, rfl, le_rfl, rfl⟩
  obtain ⟨y, hy, he, hl, hm⟩ := Nat.find_spec ex
  refine ⟨y,hy,he,hl,?_⟩
  intro w hs hk
  by_contra hn
  have choose : ∃ v, On (free y) v ∧ realMatrix T *ᵥ v = 0 ∧ v ≠ 0 ∧ c ⬝ᵥ v ≤ 0 := by
    rcases le_total (c ⬝ᵥ w) 0 with a|a
    · exact ⟨w,hs,hk,hn,a⟩
    exact ⟨-w,fun i hi ↦ by simp [hs i hi],by rw [mulVec_neg,hk,neg_zero],neg_ne_zero.mpr hn,
      by rw [dotProduct_neg];exact neg_nonpos.mpr a⟩
  obtain ⟨v,hv,t,n,p⟩ := choose
  obtain ⟨s,pos,b,l⟩ := BoxVertex.step hy hv n
  apply (card_lt_card l).not_ge
  refine hm.trans_le (Nat.find_min' ex ⟨y+s • v,b,?_,?_,rfl⟩)
  · rw [mulVec_add,mulVec_smul,t,smul_zero,add_zero,he]
  rw [dotProduct_add,dotProduct_smul,smul_eq_mul]
  exact (add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos pos.le p)).trans hl

theorem common (s : MaxMinors (fromRows T W) d) : ∃ b : ℕ, MaxMinors T b := by
  obtain ⟨I,hI⟩ := Circuits.full_iff.mp (top_full s)
  let F := fun J : Fin h → Fin N ↦ (T.submatrix id J).det.natAbs
  refine ⟨univ.sup F,⟨I,?_⟩,fun J ↦ le_sup (f := F) (mem_univ J)⟩
  simpa [Circuits.orderedDet,← transpose_submatrix] using hI

theorem points (u : MaxMinors T d) (x : Fin N → ℝ) (c : Fin N → ℝ)
    (box : ∀ i, 0 ≤ x i ∧ x i ≤ 1) (ker : realMatrix T *ᵥ x = 0) :
    ∃ z : Fin N → ℤ, (∀ i, 0 ≤ z i ∧ z i ≤ d.factorial) ∧
      let y := (d.factorial : ℝ)⁻¹ • realGain z
      realMatrix T *ᵥ y = 0 ∧ c ⬝ᵥ y ≤ c ⬝ᵥ x := by
  obtain ⟨y,b,h,e,w⟩ := priced T x c box
  choose z a using vertex_denominators u y 0 b
    (by simpa only [Pi.zero_apply,Int.cast_zero] using! h.trans ker) w
  have hd := Nat.factorial_pos d
  have eq : realGain z = (d.factorial : ℝ) • y := funext fun j ↦ (a j).symm
  refine ⟨z,fun i ↦ ?_,?_⟩
  · have l := mul_nonneg (Nat.cast_nonneg (α := ℝ) d.factorial) (b i).1
    have v := mul_le_of_le_one_right (Nat.cast_nonneg (α := ℝ) d.factorial) (b i).2
    rw [a] at l v
    exact ⟨by exact_mod_cast l,by exact_mod_cast v⟩
  simp only [eq,inv_smul_smul₀ (show (d.factorial : ℝ) ≠ 0 by positivity)]
  exact ⟨h.trans ker,e⟩

end Marks
end GroupOptimization.GeneralDeltaIP.AstraPacking