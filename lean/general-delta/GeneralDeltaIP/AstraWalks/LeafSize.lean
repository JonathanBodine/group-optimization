import GeneralDeltaChallenges.AstraWalksFragments

/-! # Branch accounting, including the discarded positions and the retained mass -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.AstraWalks.Cells

open Finset GroupSFM GroupSFM.Machine GainGraphs GroupConstrainedIP
open Paper.S6.Orders
open scoped Classical

variable {n e C K : ℕ}

namespace Leaf

namespace Stream
variable {L : Stream n} {B : Finset (Mask n)} {T : Mask n} {i j k : ℕ}


theorem mass_le {A D} (h : A ⊆ D) : L.mass A ≤ L.mass D :=
  sum_le_sum_of_subset_of_nonneg h fun _ _ _ ↦ L.nn _

theorem Branch.skipped (p : 1 ≤ C) (h : L.Branch C B T) : (L.skip B).card ≤ discarded C := by
  have l : L.long.card ≤ 16*C := by
    have a : ∑ _i ∈ L.long, (1/16 : ℚ) ≤ (C:ℚ) :=
      (sum_le_sum (fun _ m ↦ (mem_filter.mp m).2.le)).trans
        ((mass_le (L := L) (filter_subset ..)).trans h.length)
    rw [sum_const,nsmul_eq_mul] at a
    exact_mod_cast (show (L.long.card : ℚ) ≤ 16*C by linarith)
  have z := (card_biUnion_le_card_mul B L.crossing (33*C) h.sparse).trans
    (Nat.mul_le_mul_right _ h.balls)
  have d : 1 ≤ height C := by
    unfold height depth
    exact Nat.one_le_iff_ne_zero.mpr (by positivity)
  unfold skip discarded
  refine (card_union_le ..).trans ?_
  have a := (card_union_le L.closing L.long).trans (Nat.add_le_add h.closing l)
  linarith [Nat.le_mul_of_pos_right C d]

theorem Part.bound {S A : Finset ℕ} (p : L.Part T k S) (sub : A ⊆ S)
    (q : ∀ i ∈ A, L.inside T i) : L.mass A * 2^k ≤ L.mass S := by
  induction p with
  | zero => simpa using mass_le (L := L) sub
  | empty => simp [subset_empty.mp sub,mass]
  | split Z d hit le _ ih =>
    have h := ih (fun i m ↦ Classical.byContradiction fun g ↦
      (hit i (sub m) g).elim (disjoint_right.mp d (q i m).1) (disjoint_right.mp d (q i m).2))
    rw [pow_succ]
    linarith

theorem Branch.light (p : 1 ≤ C) (h : L.Branch C B T) : L.mass (L.kept B T) < 1/1000 := by
  obtain ⟨r,S,b,cover,trace⟩ := h.segments
  let K := L.kept B T
  let M i := K.filter (· ∈ S i)
  have a : L.mass K ≤ ∑ i, L.mass (M i) := by
    simp only [M,mass,sum_filter]
    rw [sum_comm]
    refine sum_le_sum fun j m ↦ ?_
    obtain ⟨u,v⟩ := mem_sdiff.mp (mem_filter.mp m).1
    have miss : j ∉ L.closing ∪ L.long := fun p ↦ v (mem_union_left _ p)
    obtain ⟨i,t⟩ := cover j (mem_range.mp u) (fun p ↦ miss (mem_union_left _ p))
      (fun p ↦ miss (mem_union_right _ p))
    have z := single_le_sum (f := fun i ↦ if j ∈ S i then L.w j else 0)
      (fun _ _ ↦ ite_nonneg (L.nn _) le_rfl) (mem_univ i)
    simpa only [t,ite_true] using z
  have u : L.mass K * 2^(depth C) ≤ (r:ℚ)*(1/16) := by
    refine (mul_le_mul_of_nonneg_right a (by positivity : 0 ≤ (2:ℚ)^depth C)).trans ?_
    rw [sum_mul]
    have m (i : Fin r) (_ : i ∈ univ) : L.mass (M i) * 2^(depth C) ≤ 1/16 :=
      ((trace i).2.bound (A := M i) (fun _ g ↦ (mem_filter.mp g).2)
        (fun _ g ↦ (mem_filter.mp (mem_filter.mp g).1).2)).trans (trace i).1
    simpa using sum_le_sum m
  have c : (C:ℚ) ≤ 2^Nat.clog 2 C := by exact_mod_cast Nat.le_pow_clog (by decide : 1 < 2) C
  have one : 1 ≤ (C:ℚ) := by exact_mod_cast p
  have m : (r:ℚ) ≤ 49*C := by exact_mod_cast b
  apply lt_of_mul_lt_mul_right _ (by positivity : 0 ≤ (2:ℚ)^depth C)
  change L.mass K * _ < _
  refine u.trans_lt ?_
  rw [depth,pow_add]
  linarith

end Stream
end Leaf
end GroupOptimization.GeneralDeltaIP.AstraWalks.Cells
