import TrimodularIP.Linkage.Two

/-! # Large unit covers cannot be certified by a position -/

set_option autoImplicit false
noncomputable section

namespace GroupOptimization.TrimodularIP.Linkage

open Circuits Representatives Sites Sites.Projection Matrix Finset Function
open scoped Classical

variable {ι κ τ : Type} [Fintype ι] {n : ℕ} {D : Matrix ι (Fin n) ℤ}
  {F : Matrix κ (Fin n) ℝ} {γ r : Fin n → ℤ} {I J S T : Finset ι}
  {x y z d : Fin n → ℝ} {i j a b : ι} {P c : Form n}

variable {k l m : κ} {v e w : Fin n → ℝ} {Q : Form n}

variable [Fintype κ] {h : LocalData D F γ I} {μ : Fin n → ℝ}

def largeBound : ℕ := ⌈thinBound 702 (1/4)⌉₊

theorem position_bound (G : Global h μ) (hs : S ⊆ I)
    (hd : ∀ i ∈ S, Lower D I (position D a) i 1) : S.card ≤ largeBound := by
  obtain ⟨Y,_,hy,_,hm⟩ := G.scaled
  have hb := thin_lifts h.rows (ray_exclusion h.rows G.excludes) (total_admissible h)
    hm hy rfl hs a
  suffices (S.card:ℝ) < thinBound 702 (1/4) by
    exact Nat.cast_le.mp (this.le.trans (Nat.le_ceil _))
  norm_num only [Int.cast_ofNat] at hb
  apply hb
  intro i hi r hr he hz ht
  have hf : IsLift D I i r := by
    refine ⟨hr,?_⟩
    ext j
    rw [mem_footprint,mem_singleton]
    exact ⟨fun hh ↦ Classical.byContradiction fun hn ↦ hh.2 (hz _ hh.1 hn),
      fun hji ↦ by subst j;exact ⟨hs hi,ne_zero_of_eq_one he⟩⟩
  have hu := hd i hi _ (lift_mem h hf)
  rw [position_apply,← realVec_mulVec,realVec_apply,ht,Int.cast_zero] at hu
  linarith

def doubleStep (r : Fin n → ℤ) := (2/3:ℝ) • realVec r

omit [Fintype κ] in
theorem double_vertex (h : LocalData D F γ I) (hr : PositionRay D r)
    (hk : centered F k (realVec r) = -1) (hn : ¬ ∃ l, centered F l (realVec r) = 1)
    (he : realVec r ∈ kernel D I) :
    Positive.Vertex D F (doubleStep r) ∧ wt D I (doubleStep r) = 0 := by
  have hp (j : κ) : 0 ≤ (F *ᵥ realVec r) j := by
    by_contra! ht
    obtain ⟨z,hz⟩ := loose_integral h _ he j
    have hb := abs_le.mp (h.rows.loose_le hr j)
    have h₁ : z < 0 := by exact_mod_cast (show (z:ℝ) < 0 by linarith)
    have h₂ : -1 ≤ z := by exact_mod_cast (show -1 ≤ (z:ℝ) by linarith)
    apply hn
    refine ⟨j,?_⟩
    change -(F *ᵥ realVec r) j = 1
    rw [hz,show z = -1 by omega];norm_num
  have hk' : (F *ᵥ realVec r) k = 1 := neg_injective hk
  unfold doubleStep
  refine ⟨⟨⟨?_,?_⟩,?_⟩,by rw [map_smul,wt_eval,sum_eq_zero (mem_kernel.mp he),smul_zero]⟩
  · intro i
    rw [mulVec_smul,Pi.smul_apply,smul_eq_mul,← realVec_mulVec,realVec_apply]
    rcases hr.binary h.rows.tu i with e|e <;> norm_num [e]
  · intro j
    rw [mulVec_smul,Pi.smul_apply,smul_eq_mul]
    constructor <;> linarith [hp j,abs_le.mp (h.rows.loose_le hr j)]
  intro y hy hy'
  obtain ⟨a,ha⟩ := ray_pivot h hr hk
  have hb (j) (hj : position D j (realVec r) = 0) : position D j y = 0 := by
    have hl := (hy.1 j).1
    have hu := (hy'.1 j).1
    rw [position_apply] at hj ⊢
    rw [mulVec_add,mulVec_smul,Pi.add_apply,Pi.smul_apply,hj,smul_zero] at hl
    rw [mulVec_sub,mulVec_smul,Pi.sub_apply,Pi.smul_apply,hj,smul_zero] at hu
    linarith
  have hl := (hy.2 k).2
  have hu := (hy'.2 k).2
  rw [ha.eq hb] at hl hu ⊢
  simp only [mulVec_add,mulVec_sub,mulVec_smul,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,
    smul_eq_mul,hk'] at hl hu
  rw [show position D a y = 0 by linarith,zero_smul]

end GroupOptimization.TrimodularIP.Linkage
