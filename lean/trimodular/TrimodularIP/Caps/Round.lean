import TrimodularIP.Caps.Simultaneous
import TrimodularIP.Linkage.Dominant

/-! # Integral unit-coordinate fibers and deletion bounds for Lemma 7.2 -/

set_option autoImplicit false
noncomputable section

namespace GroupOptimization.TrimodularIP.Caps

open Circuits Representatives Sites Sites.Projection Linkage Matrix Finset Function
open scoped Classical

variable {ι κ τ : Type} [Fintype ι] {n : ℕ} {D : Matrix ι (Fin n) ℤ}
  {F : Matrix κ (Fin n) ℝ} {γ : Fin n → ℤ} {I J S T : Finset ι}
  {u : τ → Fin n → ℝ} {x y z d : Fin n → ℝ}


variable {P : Form n} {i : ι} {r : Fin n → ℤ}

/-- Simultaneously round positions while preserving the fiber and
weakly decreasing an arbitrary linear objective. -/
theorem roundFiber (h : LocalData D F γ I) (hx : x ∈ fiber D I S) (P : Form n) :
    ∃ r, realVec r ∈ fiber D I S ∧ P (realVec r) ≤ P x := by
  choose j hj using h.rows.identityRows
  let R := LinearMap.pi fun k ↦ LinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) (j k)
  have he (z : Fin n → ℝ) : R (realMat D *ᵥ z) = z := funext fun k ↦ hj k z
  obtain ⟨q,hq,hle,hf⟩ := (UnitSpace.of_columns h.rows.tu).round
    (show realMat D *ᵥ x ∈ columns D from ⟨x,rfl⟩) ((-P).comp R)
  obtain ⟨r,rfl⟩ := h.rows.rounding.lift hq
  refine ⟨r,⟨?_,?_⟩,?_⟩
  · rw [← realVec_mulVec]
    intro i
    change (0:ℝ) ≤ ((D *ᵥ r) i : ℝ)
    exact_mod_cast (Int.floor_nonneg.mpr (hx.1 i)).trans (hle i).1
  · intro i hi
    have he' := hle i
    rw [hx.2 i hi,bit] at he'
    rw [← realVec_mulVec,realVec_apply,bit]
    split <;> rename_i hm <;> simp [hm] at he' <;> exact_mod_cast le_antisymm he'.2 he'.1
  simpa only [realVec_mulVec,LinearMap.comp_apply,he,LinearMap.neg_apply,neg_le_neg_iff] using hf

/-- Peel off a primitive summand meeting a prescribed occupied site.
TU binarity ensures the residual is nonnegative in every position. -/
theorem peelFiber (h : LocalData D F γ I) (hr : realVec r ∈ fiber D I S)
    (hs : S ⊆ I) (hi : i ∈ S) :
    ∃ q, PositionRay D q ∧ i ∈ footprint D I q ∧ footprint D I q ⊆ S ∧
      realVec r - realVec q ∈ fiber D I (S \ footprint D I q) := by
  obtain ⟨m,q,w,hq,he,hv⟩ := rays_over h hr
  have ex : ∃ l, i ∈ footprint D I (q l) := by
    by_contra! hn
    have := hv i (hs hi)
    simp [hn,bit,hi] at this
  obtain ⟨l,hl⟩ := ex
  refine ⟨q l,(hq l).1,hl,(hq l).2.2,?_,?_⟩
  · rw [mulVec_sub,sub_nonneg]
    intro j
    have hn := hr.1 j
    rw [← realVec_mulVec,realVec_apply] at hn
    rw [← realVec_mulVec,← realVec_mulVec,realVec_apply,realVec_apply]
    rcases (hq l).1.binary h.rows.tu j with hz|hz
    · rw [hz,Int.cast_zero];exact hn
    have hp : 0 < (realMat D *ᵥ realVec r) j := by
      rw [← he,mulVec_sum,Finset.sum_apply]
      refine sum_pos' (fun k _ ↦ ?_) ⟨l,mem_univ _,?_⟩
      · rw [mulVec_smul,Pi.smul_apply,smul_eq_mul]
        exact mul_nonneg (hq k).2.1.le ((hq k).1.nonneg _)
      · rw [mulVec_smul,Pi.smul_apply,smul_eq_mul,← realVec_mulVec,realVec_apply,hz,Int.cast_one,mul_one]
        exact (hq l).2.1
    rw [← realVec_mulVec,realVec_apply] at hp
    have hp' : 0 < (D *ᵥ r) j := by exact_mod_cast hp
    exact_mod_cast (show (D *ᵥ q l) j ≤ (D *ᵥ r) j by omega)
  intro j hj
  rw [mulVec_sub,Pi.sub_apply,hr.2 _ hj,reading_bit h (hq l).1 hj]
  by_cases hm : j ∈ footprint D I (q l)
  · simp [bit,hm,(hq l).2.2 hm]
  simp [bit,hm]

/-- The one-site inverse column reads at least −1/3 on each centered row. -/
theorem columnLower (h : LocalData D F γ I) (hr : Circuit (columns D) (D *ᵥ r))
    (hi : i ∈ I) (he : ∀ j ∈ I, (D *ᵥ r) j = if j = i then 1 else 0) (a : κ) :
    -1/3 ≤ centered F a (realVec r) := by
  have hb : |centered F a (realVec r)| ≤ 1 := by
    change |-(F *ᵥ realVec r) a| ≤ 1
    rw [abs_neg]
    exact signed_circuit_row h.rows.identityRows h.rows.tu h.rows.rounding.minor hr a
  obtain ⟨z,hz⟩ := center_residue h a r
  rw [sum_eq_single_of_mem i hi,he i hi,ite_eq_left rfl,Int.cast_one] at hz
  · have hz' : (-2:ℤ) < z := by
      exact_mod_cast (show (-2:ℝ) < (z:ℝ) by linarith [abs_le.mp hb])
    linarith [show (-1:ℝ) ≤ (z:ℝ) by exact_mod_cast (show (-1:ℤ) ≤ z by omega)]
  intro j hj hne
  simp [he j hj,hne]

/-- On restoring one erased site, the optimum drops by at most one
for any objective whose one-site inverse columns have value ≥ −1. -/
theorem restoreSite (h : LocalData D F γ I) (hf : Free D I P) (hs : S ⊆ I)
    (hi : i ∈ S) (hx : x ∈ fiber D I S)
    (hp : ∀ r, Circuit (columns D) (D *ᵥ r) →
      (∀ j ∈ I, (D *ᵥ r) j = if j = i then 1 else 0) → -1 ≤ P (realVec r)) :
    ∃ y ∈ fiber D I (S.erase i), P y - 1 ≤ P x := by
  obtain ⟨z,hz,ho⟩ := over_exists h (a := bit (S.erase i))
    (fun j _ ↦ by simp [bit];split <;> norm_num)
  obtain ⟨y,b,hy,hn,hb,hsite,hdual,ht⟩ := fiberPrices hf hz
  have hy' (j) (hj : j ∈ I) : (realMat D *ᵥ y) j = bit (S.erase i) j := by
    have := mem_kernel.mp hy _ hj
    rw [mulVec_sub,Pi.sub_apply,sub_eq_zero] at this
    exact this.trans (ho _ hj)
  obtain ⟨r,hr,he,hzero⟩ := hsite.isolate h (hs hi)
  have hm : x - y - realVec r ∈ kernel D I := by
    apply mem_kernel.mpr
    intro j hj
    rw [mulVec_sub,Pi.sub_apply,mulVec_sub,Pi.sub_apply,hx.2 _ hj,hy' _ hj,
      ← realVec_mulVec,realVec_apply,he _ hj]
    by_cases e : j = i <;> simp [e,bit,hi]
  have heq := hdual _ hm
  rw [mulVec_sub,mulVec_sub,dotProduct_sub,dotProduct_sub,ht,hzero,map_sub,map_sub] at heq
  have hnn : 0 ≤ b ⬝ᵥ (realMat D *ᵥ x) := sum_nonneg fun j _ ↦ mul_nonneg (hb j) (hx.1 j)
  exact ⟨y,⟨hn,hy'⟩,by linarith [hp r hr he]⟩

end GroupOptimization.TrimodularIP.Caps
