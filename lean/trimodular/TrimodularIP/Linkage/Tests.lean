import TrimodularIP.Linkage.Family

/-! # Deletion optimality and the exclusive positions -/

set_option autoImplicit false
noncomputable section

namespace GroupOptimization.TrimodularIP.Linkage

open Circuits Representatives Sites Sites.Projection Matrix Finset Function
open scoped Classical

variable {ι κ τ : Type} [Fintype ι] {n : ℕ} {D : Matrix ι (Fin n) ℤ}
  {F : Matrix κ (Fin n) ℝ} {γ r : Fin n → ℤ} {I J S T : Finset ι}
  {x y z d : Fin n → ℝ} {i j a b : ι} {P c : Form n}

variable {p : τ → ι} {u : τ → Fin n → ℝ} {B : Set ι} {w : B → Fin n → ℝ}
  {s t : τ} {K : Finset τ}

variable [Fintype τ]

structure Tests (D : Matrix ι (Fin n) ℤ) (I : Finset ι) (c : Form n)
    (p : τ → ι) (u : τ → Fin n → ℝ) (K : Finset τ) : Prop
    extends LiftFamily D I p u where
  generic : Generic D c
  test : ∀ s ∈ K, Optimal D I c (∑ k ∈ univ.erase s, u k)

def Improves (D : Matrix ι (Fin n) ℤ) (I : Finset ι) (c : Form n)
    (u : τ → Fin n → ℝ) (d : Fin n → ℝ) :=
  d ∈ kernel D I ∧ 0 < c d ∧ ∀ i, CommonZero D u i → position D i d ≤ 0

namespace Tests

variable (h : Tests D I c p u K) (hm : LocalData D F γ I)
include h hm

theorem touches (hd : Improves D I c u d) (hp : Pivot D d i ∨ Pivot D (-d) i) (hs : s ∈ K) :
    Touches D u d s := by
  by_contra hn
  have he := (h.test s hs).tangent (h.sum_nonneg hm _) ((kernel D I).neg_mem hd.1)
  apply (not_le_of_gt hd.2.1)
  rw [← neg_nonneg,← map_neg]
  apply he
  intro j hj
  rw [map_neg,neg_nonneg]
  rcases h.zero_erase hm hj with hz|hz
  · exact hd.2.2 j hz
  by_contra! hg
  have hf : ∃ k : ℤ, position D j d = (k:ℝ) ∧ |position D j d| ≤ 1 := by
    rcases hp with hp|hp
    · obtain ⟨k,hk⟩ := (Reading.pos j).integral hm hd.1 hp
      exact ⟨k,hk,(hp.bound hm.rows).pos j⟩
    obtain ⟨k,hk⟩ := (Reading.pos j).integral hm ((kernel D I).neg_mem hd.1) hp
    rw [map_neg] at hk
    exact ⟨-k,by rw [Int.cast_neg,← hk,neg_neg],by simpa using (hp.bound hm.rows).pos j⟩
  obtain ⟨k,hk,hl⟩ := hf
  have hle := abs_le.mp hl
  have hpos : 0 < k := by exact_mod_cast (show 0 < (k:ℝ) by linarith)
  have h1 : k ≤ 1 := by exact_mod_cast (show (k:ℝ) ≤ 1 by linarith)
  exact hn ⟨j,hz,by rw [hk,show k = 1 by omega,Int.cast_one]⟩

theorem basis (hs : s ∈ K) :
    ∃ (B : Set ι) (w : B → Fin n → ℝ), DeletionBasis D c p u s B w := by
  obtain ⟨B,hsu,w,hw⟩ := positiveBasis h.generic (pinned D p u) {i | Exclusive D u s i}
    fun y hy hon ↦ (h.test s hs).tangent (h.sum_nonneg hm _) (h.pinned_kernel hm hy)
      fun i hi ↦ (h.zero_erase hm hi).elim (fun hz ↦ (hy i (.inr hz)).ge) (hon i)
  exact ⟨B,w,hw,h.unit hm,fun _ hi ↦ hsu hi⟩

theorem improves (hb : DeletionBasis D c p u s B w) (k : B) :
    Improves D I c u (w k) :=
  ⟨h.pinned_kernel hm (hb.fixed k),hb.positive k,fun _ hi ↦ (hb.zero k hi).le⟩

theorem all_touch (hb : DeletionBasis D c p u s B w) (k : B) (ht : t ∈ K) :
    Touches D u (w k) t :=
  h.touches hm (h.improves hm hb k) (.inl ((hb.edge k).pivot (hb.one k))) ht

theorem feasible (hd : Improves D I c u d) (hp : Pivot D d i) :
    0 ≤ realMat D *ᵥ ((∑ t, u t) - d) := by
  intro j
  change 0 ≤ position D j _
  rw [map_sub,sub_nonneg]
  by_cases hz : CommonZero D u j
  · exact (hd.2.2 j hz).trans (h.sum_nonneg hm _ j)
  unfold CommonZero at hz
  push Not at hz
  obtain ⟨t,ht⟩ := hz
  have he := (h.binary hm t j).resolve_left ht
  rw [map_sum]
  exact (abs_le.mp ((hp.bound hm.rows).pos j)).2.trans
    (he.ge.trans (single_le_sum (f := fun k ↦ position D j (u k))
      (fun k _ ↦ h.nonneg hm k j) (mem_univ t)))

end Tests

end GroupOptimization.TrimodularIP.Linkage
