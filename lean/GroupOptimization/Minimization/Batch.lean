import GroupOptimization.Minimization.Exchange
import GroupOptimization.Minimization.Pivots
import GroupOptimization.Minimization.Compress

/-!
# Forming and compressing the post-pivot batch

All old slots and one slot for each moved order fit in 2n+1 positions.
Unused slots have zero weight. There is no support search on permutations.
-/

namespace GroupOptimization.GroupSFM.Schrijver.Pack

open SchrijverSFM
open scoped Classical
open private moveMass pivot_step from GroupOptimization.Algorithms.SubmodularMin

variable {n : ℕ} {P : State n} {f : ValueFunction n} {p : Triple n} {e : Exchange n}

/-- Mass computation on the selected slot. -/
noncomputable def amount (P : State n) (f : ValueFunction n) (p : Triple n) (e : Exchange n) :=
  if e.delta = 0 then P.wt p.i else min (P.wt p.i) (-point f P.mix p.t / e.delta)

/-- Concatenate the retained and moved orders before support reduction. -/
def batch (P : State n) (p : Triple n) (e : Exchange n) (a : ℚ) : Pack n (n+1+n) :=
  ⟨Fin.append P.ord e.moved, Fin.append
    (fun j ↦ P.wt j - if j = p.i then a else 0)
    (fun v ↦ if v ∈ interval (P.ord p.i) p.s p.t then a * e.share v else 0)⟩

theorem batch_mix (P : State n) (p : Triple n) (e : Exchange n) (a : ℚ) :
    (P.batch p e a).mix = redistribute P.mix (P.ord p.i) p.s p.t e a := by
  rw [mix, Fin.sum_univ_add]
  simp only [batch, Fin.append_left, Fin.append_right, Finsupp.single_sub,
    Finset.sum_sub_distrib, redistribute]
  congr 1
  · rw [Finset.sum_eq_single_of_mem p.i (Finset.mem_univ p.i) (f := fun j ↦
        Finsupp.single (P.ord j) (if j = p.i then a else 0))]
    · simp [mix]
    · intro j _ hj; simp [hj]
  · rw [show interval (P.ord p.i) p.s p.t =
        Finset.univ.filter (fun v ↦ v ∈ interval (P.ord p.i) p.s p.t) by ext; simp,
      Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro v _
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    split <;> simp

theorem batch_nonneg (hp : P.Valid) (h : Test P f p.s p.t p.i)
    (he : Triangular f (P.ord p.i) p.s p.t e) :
    ∀ j, 0 ≤ (P.batch p e (P.amount f p e)).wt j := by
  have hd : 0 ≤ e.delta := he.2.1.elim (fun h ↦ h.1.ge) fun h ↦ h.1.le
  have ha : 0 ≤ P.amount f p e := by
    unfold amount
    split
    · exact hp.nonneg _
    · exact le_min (hp.nonneg _) (div_nonneg (neg_nonneg.mpr h.1.1.le) hd)
  have hb : P.amount f p e ≤ P.wt p.i := by
    unfold amount
    split
    · exact le_rfl
    · exact min_le_left ..
  intro j
  cases j using Fin.addCases with
  | left j =>
    simp only [batch, Fin.append_left]
    split
    · rename_i hj; rw [hj]; exact sub_nonneg.mpr hb
    · rw [sub_zero]; exact hp.nonneg j
  | right v =>
    simp only [batch, Fin.append_right]
    split
    · rename_i hv; exact mul_nonneg ha (he.2.2.1 _ hv)
    · exact le_rfl

noncomputable def raw (P : State n) (hf : Submodular f) (p : Triple n) : Pack n (n+1+n) :=
  let e := exchange hf (P.ord p.i) p.s p.t
  P.batch p e (P.amount f p e)

theorem raw_nonneg (hf : Submodular f) (hp : P.Valid) (h : Test P f p.s p.t p.i) :
    ∀ j, 0 ≤ (P.raw hf p).wt j :=
  batch_nonneg hp h (triangular hf h.2.2.2.1)

/-- A single deterministic legal SchrijverSFM iteration with compressed output. -/
theorem raw_correct (hf : Submodular f) (hp : P.Valid) (h : Test P f p.s p.t p.i) :
    ((P.raw hf p).compress f).Valid ∧ Iteration f P.mix ((P.raw hf p).compress f).mix := by
  obtain ⟨hpiv, hi⟩ := (test_iff hp _ _ _).mp h
  have hs : ConvexWeights (P.raw hf p).mix ∧
      ∀ next, Reduces f (P.raw hf p).mix next → Iteration f P.mix next := by
    have H := pivot_step hp.convex hpiv (triangular hf h.2.2.2.1)
    dsimp only [moveMass] at H
    rw [hp.at_index hi] at H
    rw [raw, batch_mix]
    exact H
  obtain ⟨hv, hr⟩ := (P.raw hf p).compress_correct f (raw_nonneg hf hp h) hs.1
  exact ⟨hv, hs.2 _ hr⟩

end GroupOptimization.GroupSFM.Schrijver.Pack
