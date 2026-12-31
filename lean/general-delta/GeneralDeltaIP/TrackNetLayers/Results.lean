import GeneralDeltaChallenges.TrackNetLayers

namespace GroupOptimization.GeneralDeltaIP.TrackNet

open Finset Function
open scoped Classical

theorem makeLayers : MakeLayers := by
  intro V n b G p A B ladder
  have hit (v : V) : ∃ j : ℕ, v ∈ A (j+1) :=
    ⟨n, by rw [ladder.full]; exact Set.mem_univ _⟩
  refine ⟨fun v ↦ Nat.find (hit v), ?_⟩
  intro i v
  constructor
  · intro hv
    cases i with
    | zero => rw [ladder.empty] at hv; exact (Set.notMem_empty _ hv).elim
    | succ j => exact Nat.lt_succ_of_le (Nat.find_min' (hit v) hv)
  · intro lt
    exact ladder.increasing (Nat.succ_le_of_lt lt) (Nat.find_spec (hit v))

private theorem block_lt {M u v a b : ℕ} (ha : a < M) (hb : b < M) :
    M*u + a < M*v + b ↔ u < v ∨ u = v ∧ a < b := by
  have step {x y i j : ℕ} (hi : i < M) (lt : x < y) : M*x+i < M*y+j := by
    have bound := Nat.mul_le_mul_left M (Nat.succ_le_of_lt lt)
    rw [Nat.mul_succ] at bound
    omega
  rcases lt_trichotomy u v with lt|rfl|gt
  · exact iff_of_true (step ha lt) (.inl lt)
  · simp
  exact iff_of_false (step hb gt).not_gt (by omega)

theorem tieBreak : TieBreak := by
  intro V _ z f inj
  let M := univ.sup f + 1
  have small (v : V) : f v < M := Nat.lt_succ_of_le (Finset.le_sup (f := f) (mem_univ v))
  refine ⟨fun x ↦ M*z x + f x, ?_, ?_⟩
  · intro x y eq
    apply inj
    have xy := (block_lt (u := z x) (v := z y) (small x) (small y)).not.mp eq.not_lt
    have yx := (block_lt (u := z y) (v := z x) (small y) (small x)).not.mp eq.not_gt
    omega
  · intro t
    refine ⟨t/M, t%M, ?_⟩
    ext x
    have h := block_lt (u := z x) (v := t/M) (small x) (Nat.mod_lt t (Nat.succ_pos _))
    rw [Nat.div_add_mod] at h
    exact h

end GroupOptimization.GeneralDeltaIP.TrackNet
