import GeneralDeltaIP.Paper2.FlagBounds
import GeneralDeltaIP.SlotRoster.Results

/-! # Enumerating two sparse coefficient vectors at fixed cap -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Paper.S2.ShortFlag

open Matrix Module Saturation Cap GroupConstrainedIP Finset Polyhedra
open scoped Classical

variable {h k r n D : ℕ} {X Y : Submodule ℚ (Fin n → ℚ)}

def bump (j : Fin (r+1)) (i : Fin r) : ℤ := if j.val = i.val then 1 else 0

theorem bump_last : bump (Fin.last r) = 0 := by
  ext i
  simp [bump,i.isLt.ne']

theorem bump_eq (j : Fin r) : bump j.castSucc = Pi.single j 1 := by
  ext i
  simp [bump,Pi.single_apply,Fin.val_inj,eq_comm]

def digits (r : ℕ) : (d : ℕ) → Fin ((r+1)^d) → Fin r → ℤ
  | 0, _ => 0
  | d+1, i => bump (Graphic.Grid.col i) + digits r d (Graphic.Grid.row i)

theorem digit_bound (r d : ℕ) (i : Fin ((r+1)^d)) : Counts (digits r d i) d := by
  induction d with
  | zero => exact ⟨by simp [digits], by simp [digits]⟩
  | succ d ih =>
    rw [digits]
    obtain ⟨j,hj⟩ : ∃ j, Graphic.Grid.col i = j := ⟨_,rfl⟩
    rw [hj]
    cases j using Fin.lastCases with
    | last => rw [bump_last,zero_add]; exact (ih _).mono (Nat.le_succ _)
    | cast j => rw [bump_eq]; exact (ih _).add_one j

theorem digit_surjective {w : Fin r → ℤ} (hw : Counts w D) :
    ∃ i, digits r D i = w := by
  induction D generalizing w with
  | zero =>
    refine ⟨0,?_⟩
    ext j
    exact le_antisymm (hw.nonneg _) (hw.entry _)
  | succ d ih =>
    have one {v : Fin r → ℤ} (h : Counts v d) (j : Fin (r+1)) :
        ∃ i, digits r (d+1) i = bump j + v := by
      obtain ⟨a,rfl⟩ := ih h
      refine ⟨finProdFinEquiv (a,j),?_⟩
      simp only [digits,Graphic.Grid.col,Graphic.Grid.row,Equiv.symm_apply_apply]
    by_cases h : ∃ j, 0 < w j
    · obtain ⟨j,hj⟩ := h
      have e : Counts (w - Pi.single j 1) d := by
        constructor
        · intro i
          by_cases hij : i = j
          · subst i; simp; omega
          · simpa [hij] using hw.nonneg i
        · simp only [Pi.sub_apply,sum_sub_distrib]
          simp [Pi.single_apply]
          have := hw.mass
          omega
      simpa only [bump_eq,add_sub_cancel] using one e j.castSucc
    · push Not at h
      have hz : w = 0 := funext fun j ↦ le_antisymm (h j) (hw.nonneg j)
      subst w
      simpa only [bump_last,add_zero] using
        (one (v := (0 : Fin r → ℤ)) ⟨by simp, by simp⟩ (Fin.last r))

abbrev OptionCount (h r D : ℕ) := (h+1)^D * (r+1)^D

namespace Frame

variable (F : Frame X Y h k r)

def option (D : ℕ) (i : Fin (OptionCount h r D)) : Fin n → ℚ :=
  F.candidate (digits h D (Graphic.Grid.row i)) (digits r D (Graphic.Grid.col i))

theorem listed (D : ℕ) {w : Fin h → ℤ} {z : Fin r → ℤ}
    (hw : Counts w D) (hz : Counts z D) : ∃ i, F.option D i = F.candidate w z := by
  obtain ⟨a,rfl⟩ := digit_surjective hw
  obtain ⟨b,rfl⟩ := digit_surjective hz
  refine ⟨finProdFinEquiv (a,b),?_⟩
  simp [option,Graphic.Grid.col,Graphic.Grid.row]

end Frame
end GroupOptimization.GeneralDeltaIP.Paper.S2.ShortFlag
