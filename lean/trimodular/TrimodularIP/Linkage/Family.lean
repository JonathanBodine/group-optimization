import TrimodularIP.Linkage.Shared

/-! # The tangent tests at a sum of lifts and its single deletions -/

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

open Filter Topology

structure LiftFamily (D : Matrix ι (Fin n) ℤ) (I : Finset ι)
    (p : τ → ι) (u : τ → Fin n → ℝ) : Prop where
  inside : ∀ t, p t ∈ I
  distinct : Injective p
  lifts : ∀ t, u t ∈ Lifts D I (p t)

def Optimal (D : Matrix ι (Fin n) ℤ) (I : Finset ι) (c : Form n) (x : Fin n → ℝ) :=
  ∀ y, 0 ≤ realMat D *ᵥ y → y - x ∈ kernel D I → c x ≤ c y

theorem Optimal.tangent (h : Optimal D I c x) (hx : 0 ≤ realMat D *ᵥ x)
    (hd : d ∈ kernel D I) (hn : ∀ i, position D i x = 0 → 0 ≤ position D i d) : 0 ≤ c d := by
  have ev (i : ι) : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 ≤ position D i (x + t • d) := by
    rcases (show 0 ≤ position D i x from hx i).eq_or_lt with he|he
    · filter_upwards [self_mem_nhdsWithin] with t ht
      rw [map_add,← he,zero_add,map_smul,smul_eq_mul]
      exact mul_nonneg (show 0 < t from ht).le (hn i he.symm)
    have ht : Tendsto (fun t : ℝ ↦ position D i x + t * position D i d)
        (𝓝[>] 0) (𝓝 (position D i x)) := by
      have hc : Continuous (fun t : ℝ ↦ position D i x + t * position D i d) := by fun_prop
      exact Tendsto.mono_left (by simpa [ContinuousAt] using hc.continuousAt (x := 0))
        nhdsWithin_le_nhds
    filter_upwards [ht (Ioi_mem_nhds he)] with t ht
    rw [map_add,map_smul,smul_eq_mul]
    exact le_of_lt ht
  obtain ⟨t,ht,hpos⟩ := ((eventually_all.mpr ev).and self_mem_nhdsWithin).exists
  have hp := h (x + t • d) ht (by simpa using (kernel D I).smul_mem t hd)
  rw [map_add,map_smul,smul_eq_mul,le_add_iff_nonneg_right] at hp
  exact nonneg_of_mul_nonneg_right hp (show 0 < t from hpos)

namespace LiftFamily

variable (h : LiftFamily D I p u) (hm : LocalData D F γ I)

include h hm

theorem binary (t : τ) (i : ι) :
    position D i (u t) = 0 ∨ position D i (u t) = 1 := by
  obtain ⟨r,hr,he⟩ := h.lifts t
  rw [← he,position_apply,← realVec_mulVec]
  rcases hr.1.binary hm.rows.tu i with e|e <;> simp [e]

theorem site (hi : i ∈ I) (t : τ) :
    position D i (u t) = if i = p t then 1 else 0 := by
  obtain ⟨r,hr,he⟩ := h.lifts t
  rw [← he,position_apply,(lift_mem hm hr).2 i hi]
  simp [bit]

theorem unit : UnitRead D p u := by
  intro t l
  rw [h.site hm (h.inside t),h.distinct.eq_iff]

theorem pinned_kernel (hy : Fixed D (pinned D p u) y) : y ∈ kernel D I := by
  refine mem_kernel.mpr fun i hi ↦ hy i ?_
  by_cases he : i ∈ Set.range p
  · exact .inl he
  exact .inr fun t ↦ (h.site hm hi t).trans (ite_eq_right (fun e ↦ he ⟨t,e.symm⟩))

theorem nonneg (t : τ) (i : ι) : 0 ≤ position D i (u t) := by
  rcases h.binary hm t i with he|he <;> simp [he]

theorem sum_nonneg (S : Finset τ) : 0 ≤ realMat D *ᵥ ∑ k ∈ S, u k := by
  intro i
  change 0 ≤ position D i _
  rw [map_sum]
  exact Finset.sum_nonneg fun k _ ↦ h.nonneg hm k i

theorem zero_sum (hz : position D i (∑ t ∈ K, u t) = 0) (ht : t ∈ K) :
    position D i (u t) = 0 := by
  rw [map_sum] at hz
  exact (sum_eq_zero_iff_of_nonneg fun l _ ↦ h.nonneg hm l i).mp hz t ht

variable [Fintype τ]

theorem zero_erase (hz : position D i (∑ t ∈ univ.erase s, u t) = 0) :
    CommonZero D u i ∨ Exclusive D u s i := by
  have ho (t : τ) (ht : t ≠ s) : position D i (u t) = 0 :=
    h.zero_sum hm hz (mem_erase.mpr ⟨ht,mem_univ _⟩)
  rcases h.binary hm s i with hs|hs
  · exact .inl fun t ↦ if ht : t = s then ht.symm ▸ hs else ho t ht
  right
  intro t
  by_cases ht : s = t
  · rw [ite_eq_left ht,← ht,hs]
  exact (ho t (Ne.symm ht)).trans (ite_eq_right ht).symm

end LiftFamily

end GroupOptimization.TrimodularIP.Linkage
