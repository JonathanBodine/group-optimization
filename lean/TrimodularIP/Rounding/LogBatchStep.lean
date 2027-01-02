import TrimodularIP.Rounding.BatchStep
import TrimodularIP.Rounding.LogBatchCount

/-! # Rounding one scale with the logarithmic batch estimate -/

set_option autoImplicit false
noncomputable section

namespace GroupOptimization.TrimodularIP.Batching
namespace System

variable {ι κ : Type} [Fintype ι] [Fintype κ] {n : ℕ} {X : System ι κ n}

/-- A complete pass as a sequence of nonempty good batches. Each step
partitions the remaining input, certifies its own rounded output with
unit cost and contributes one to the natural count. The output list
and total vector are the sums of exactly these step outputs. -/
inductive BatchPartition (X : System ι κ n) (c : ℝ) :
    Rays n → Rays n → (Fin n → ℝ) → ℕ → Prop where
  | nil : BatchPartition X c 0 0 0 0
  | step {s b u t t' : Rays n} {v v' : Fin n → ℝ} {N : ℕ}
      (split : s = b + u) (smaller : u.card < s.card)
      (ok : X.ListOK b) (nonempty : 0 < b.card) (size : batchSize c s.card ≤ b.card)
      (good : Good X.D X.H X.q b) (rounded : X.Pass b t v 1)
      (rest : BatchPartition X c u t' v' N) :
      BatchPartition X c s (t + t') (v + v') (N+1)

omit [Fintype κ] in
/-- The count and error bound hold for every such partition,
independently of the choices made by extraction or rounding. -/
theorem BatchPartition.estimate {s t : Rays n} {v : Fin n → ℝ} {N : ℕ} {c T : ℝ}
    (h : X.BatchPartition c s t v N) (hc : 0 < c) (hT : 1 ≤ T) :
    (N : ℝ) ≤ logPotential c T s.card ∧ X.Pass s t v N := by
  induction h with
  | nil => exact ⟨by simp [logPotential_zero c T hT],by simpa using X.emptyPass⟩
  | @step s b u t t' v v' N split _ _ nonempty size _ rounded _ ih =>
    have hcard : s.card = b.card + u.card := by rw [split,Multiset.card_add]
    have hle : (b.card : ℝ) ≤ s.card := by rw [hcard,Nat.cast_add]; simp
    have hp := logPotential_drop hc hT (by exact_mod_cast nonempty) hle size
    have hu : (s.card : ℝ) - b.card = u.card := by rw [hcard,Nat.cast_add]; ring
    rw [hu] at hp
    rw [Nat.cast_add,Nat.cast_one,add_comm (N : ℝ)]
    exact ⟨(add_le_add le_rfl ih.1).trans hp,by rw [split]; exact rounded.add ih.2⟩

/-- Remove one good batch, then recurse on the strictly smaller remainder. -/
theorem round_scale_counted {s : Rays n} {c T : ℝ} (hc : 0 < c) (hT : 1 ≤ T)
    (hex : Extracts X.D X.I X.L X.H X.q X.ε c) (hs : X.ListOK s) :
    ∃ (t : Rays n) (v : Fin n → ℝ) (N : ℕ), X.BatchPartition c s t v N ∧
      (N : ℝ) ≤ logPotential c T s.card ∧ X.Pass s t v N := by
  by_cases hz : s = 0
  · subst s
    have h : X.BatchPartition c 0 0 0 0 := .nil
    exact ⟨0,0,0,h,h.estimate hc hT⟩
  have hsp : 0 < s.card := Multiset.card_pos.mpr hz
  obtain ⟨b, hb, hb0, hsize, hgood⟩ := hex s hs hsp
  obtain ⟨u, hu⟩ := exists_add_of_le hb
  have hle : u ≤ s := by rw [hu]; exact le_add_self
  have hcard : s.card = b.card + u.card := by rw [hu, Multiset.card_add]
  have hlt : u.card < s.card := by omega
  obtain ⟨t, v, htv⟩ := round_good (hs.subset hb) hgood
  obtain ⟨t',v',N,rest,_⟩ := round_scale_counted (s := u) hc hT hex (hs.subset hle)
  have h := BatchPartition.step hu hlt (hs.subset hb) hb0 hsize hgood htv rest
  exact ⟨_,_,_,h,h.estimate hc hT⟩
termination_by s.card

/-- Charge the counted pass to the allowance used by the doubling step. -/
theorem round_scale_log {s : Rays n} {c T : ℝ} (hc : 0 < c) (hT : 1 ≤ T) (hex : Extracts X.D X.I X.L X.H X.q X.ε c)
    (hs : X.ListOK s) :
    ∃ (t : Rays n) (v : Fin n → ℝ), X.Pass s t v (logPotential c T s.card) := by
  obtain ⟨t,v,_,_,hN,h⟩ := round_scale_counted hc hT hex hs
  exact ⟨t,v,h.mono hN⟩

end System
end GroupOptimization.TrimodularIP.Batching
