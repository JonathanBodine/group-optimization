import GeneralDeltaIP.Lipschitz.Shorten

/-! # A one-row extension costs at most one for each parameter -/

set_option autoImplicit false

namespace GroupOptimization.GeneralDeltaIP.Triangular

open Matrix Submodule

variable {ι : Type} [Fintype ι] {r : ℕ}

theorem maxLength_extendRow (A : Matrix (Fin r) ι ℤ) (v : ι → ZMod 2) :
    maxLength (extendRow A v) ≤ maxLength A + 1 := by
  have h := exists_longest (extendRow A v)
  cases he : maxLength (extendRow A v) with
  | zero => exact Nat.zero_le _
  | succ k =>
    rw [he] at h
    obtain ⟨x, t, hl⟩ := h
    obtain ⟨_, _, hs, _⟩ := hl.shorten
    exact Nat.succ_le_succ hs.le_maxLength

theorem fullLength_extendRow (A : Matrix (Fin r) ι ℤ) (v : ι → ZMod 2) :
    fullLength (extendRow A v) ≤ fullLength A + 1 := by
  have h := exists_longest_full (extendRow A v)
  cases he : fullLength (extendRow A v) with
  | zero => exact Nat.zero_le _
  | succ k =>
    rw [he] at h
    obtain ⟨x, t, hl⟩ := h
    obtain ⟨y, u, hs, hc⟩ := hl.toIsList.shorten
    have hf : FullList A y u := ⟨hs, hc hl.cross⟩
    exact Nat.succ_le_succ hf.le_fullLength

variable {U : Submodule (ZMod 2) (ι → ZMod 2)} {v : ι → ZMod 2}

theorem tau_insert (hv : v ∉ U) : tau (U ⊔ span (ZMod 2) {v}) ≤ tau U + 1 := by
  obtain ⟨_, A, h, he⟩ := exists_optimal U
  rw [← he]
  exact (h.extendRow hv).tau_le.trans (maxLength_extendRow A v)

theorem sigma_insert (hv : v ∉ U) : sigma (U ⊔ span (ZMod 2) {v}) ≤ sigma U + 1 := by
  obtain ⟨_, A, h, he⟩ := exists_optimal_full U
  rw [← he]
  exact (h.extendRow hv).sigma_le.trans (fullLength_extendRow A v)

end GroupOptimization.GeneralDeltaIP.Triangular
