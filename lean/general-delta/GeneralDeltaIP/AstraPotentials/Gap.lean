import GeneralDeltaChallenges.AstraLimits

/-! # Bounding potentials by separating consecutive absolute values -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Astra.Potentials

open Matrix Polyhedra IP GroupConstrainedIP GroupSFM GroupSFM.Machine
open scoped Classical

open Finset Paper.S6 Paper.S6.Potential FlowPrivate ResiduePatterns Stable Stable.Box
open Stable.Clause (Literal)

variable {n : ℕ}


namespace Limits

variable {A : Limits n} {t : Entries} {x : Vec ℤ n} {i j : Literal (Fin n)} {b : ℤ}


/-- Among n+1 adjacent bands of height H at least one contains no
absolute coordinate. A coordinate beyond all bands can move outward. -/
theorem gap (x : Vec ℤ n) (H : ℕ) :
    ∃ l : ℤ, 0 ≤ l ∧ l ≤ (↑((n+1)*H) : ℤ) ∧
      ∀ i, |x i| ≤ l ∨ l + H < |x i| := by
  by_contra missing
  have hit (b : Fin (n+1)) : ∃ i, (↑(b.val * H) : ℤ) < |x i| ∧
      |x i| ≤ (↑(b.val * H) : ℤ) + H := by
    by_contra fail
    push Not at fail
    refine missing ⟨↑(b.val * H), by positivity, ?_, fun i ↦ ?_⟩
    · exact_mod_cast Nat.mul_le_mul_right H b.isLt.le
    exact or_iff_not_imp_left.mpr fun h ↦ fail i (lt_of_not_ge h)
  choose f lo hi using hit
  obtain ⟨i,j,ne,eq⟩ := Fintype.exists_ne_map_eq_of_card_lt f (by simp)
  have apart (a b : Fin (n+1)) (lt : a < b) (same : f a = f b) : False := by
    have le := Nat.mul_le_mul_right H (show a.val+1 ≤ b.val from lt)
    rw [Nat.add_mul, one_mul] at le
    have u := hi a
    rw [same] at u
    have := lo b
    omega
  exact (lt_or_gt_of_ne ne).elim (fun h ↦ apart i j h eq) (fun h ↦ apart j i h eq.symm)

def stretch (l r a : ℤ) : ℤ :=
  if l < a then a + r else if a < -l then a - r else a

theorem stretch_neg {l : ℤ} (r a : ℤ) (hl : 0 ≤ l) :
    stretch l r (-a) = -stretch l r a := by unfold stretch; split_ifs <;> omega

theorem stretch_zero {l : ℤ} (r : ℤ) (hl : 0 ≤ l) :
    stretch l r 0 = 0 := by unfold stretch; split_ifs <;> omega

def band (l h x : ℤ) := |x| ≤ l ∨ l + h < |x|

theorem band_neg {l h v : ℤ} (a : band l h v) : band l h (-v) := by
  simpa only [band,abs_neg] using a

theorem stretch_bound {l h u v r b : ℤ} (hl : 0 ≤ l) (hr : 0 ≤ r)
    (a : band l h u) (c : band l h v) (hb : b ≤ h) (le : u-v ≤ b) :
    stretch l r u - stretch l r v ≤ b := by
  simp only [band,abs_le,lt_abs] at a c
  unfold stretch
  split_ifs <;> omega

theorem stretch_diff {l h u v r : ℤ} (hl : 0 ≤ l) (hr : 0 ≤ r)
    (a : band l h u) (c : band l h v) (le : |u-v| ≤ h) :
    stretch l r u - stretch l r v = u-v := by
  obtain ⟨lo,hi⟩ := abs_le.mp le
  have f := stretch_bound hl hr a c hi le_rfl
  have g := stretch_bound hl hr c a (show v-u ≤ h by omega) le_rfl
  omega

theorem stretch_large {l u r : ℤ} (hl : 0 ≤ l) (hu : l < |u|) :
    r < |stretch l r u| := by
  rw [lt_abs] at hu ⊢
  unfold stretch
  split_ifs <;> omega

end Limits

end GroupOptimization.GeneralDeltaIP.Astra.Potentials
