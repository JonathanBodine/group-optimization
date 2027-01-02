import TrimodularIP.Positive.Family
import TrimodularIP.Positive.Fiber

/-!
# Uniformly ruling out inexpensive unit indicators
-/

noncomputable section

namespace GroupOptimization.TrimodularIP.Positive

open Circuits Matrix Sites Representatives Marked Negative Finset Function
open scoped Classical

variable {ι κ τ : Type} {n : ℕ} {D : Matrix ι (Fin n) ℤ} {F : Matrix κ (Fin n) ℝ}
  {γ : Fin n → ℤ} {v y z : Fin n → ℝ} {j : κ} {L : (Fin n → ℝ) →ₗ[ℝ] ℝ}

variable {S : Set ι} {J A : Finset ι}

variable [Fintype ι] [Fintype κ] {I : Finset ι} {q : Fin n → ℤ} {m : κ → ℤ}

variable [Fintype τ] {r : τ → Fin n → ℤ} {w : τ → ℝ} {B C : Finset τ} {f : τ → ι}

variable {p : ι} {M : ℝ}

/-- The uniform height bound specialized to a fixed mass instance. -/
def Controls (D : Matrix ι (Fin n) ℤ) (F : Matrix κ (Fin n) ℝ) (j : κ)
    (L : (Fin n → ℝ) →ₗ[ℝ] ℝ) (z : Fin n → ℝ) (M : ℝ) : Prop :=
  ∀ {v S A J} {τ : Type} [Fintype τ] {r : τ → Fin n → ℤ} {w : τ → ℝ},
    HeightData D F j v S A J L → Packing D z r w →
    (∀ i, 0 < w i → On D (S \ (A : Set ι)) (realVec (r i)) ∧ gain F j (realVec (r i)) = 1) →
    ∑ i, w i ≤ M

omit [Fintype κ] in
theorem Family.site_cap (h : Family D F γ j r B S I f) (hp : Packing D z r w)
    (hz : InQ3 D F z) (p : ι) :
    ∑ i ∈ B.filter (fun i ↦ f i = p), w i ≤ 1 := by
  rw [sum_filter]
  have hb := hp.below p
  rw [positions_displacement,Finset.sum_apply] at hb
  apply le_trans _ (hb.trans (hz.1 p).2)
  have hn (i : τ) : 0 ≤ (w i • (realMat D *ᵥ realVec (r i))) p := by
    rcases (show 0 ≤ w i from hp.nonneg i).eq_or_lt with hi|hi
    · simp [← hi]
    exact mul_nonneg hi.le ((hp.rays i hi).nonneg p)
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg (subset_univ B) (fun i _ _ ↦ hn i))
  apply sum_le_sum
  intro i hi
  split
  · next e =>
    have he := (h.unit i hi).2.2 (f i) (h.site i hi)
    rw [ite_eq_left rfl] at he
    rw [← e,Pi.smul_apply,smul_eq_mul,he,mul_one]
  · exact hn i


omit [Fintype κ] in
omit [Fintype τ] in
theorem Family.at_one (h : Family D F γ j r B S I f)
    (hi : p ∈ I) (hv : Vertex D F v) (ho : On D S v)
    (he : ∀ i ∈ I, (realMat D *ᵥ v) i = single p i) (hl : L v < 1/12) :
    HeightData D F j v S {p} (I.erase p) L := by
  have hread : (realMat D *ᵥ v) p = 1 := by rw [he p hi];simp [single]
  have hzero (i) (hi : i ∈ I.erase p) : (realMat D *ᵥ v) i = 0 := by
    rw [he i (mem_erase.mp hi).2];simp [single,(mem_erase.mp hi).1]
  have he' (x) (hx : On D S x) :
      gain F j x = sumAt D (I.erase p) x + sumAt D {p} x := by
    rw [h.data.eq x hx,sumAt,sumAt,sumAt,sum_singleton,sum_erase_add _ _ hi]
  refine ⟨⟨ho,hzero,he'⟩,hv,?_,hl,by simp,?_⟩
  · rw [he' _ ho,sumAt,sumAt,sum_eq_zero hzero,sum_singleton,hread,zero_add]
  intro d _ hd
  have ht : 0 ≤ T D F v d (.inl p) := hd _
  rw [T_eval,read_old,hread,show inward 1 = -1 by norm_num [inward]] at ht
  change 0 ≤ -1 * (realMat D *ᵥ d) p at ht
  rw [sumAt,sum_singleton]
  linarith

def ExpensiveUnits (D : Matrix ι (Fin n) ℤ) (F : Matrix κ (Fin n) ℝ)
    (S : Set ι) (I : Finset ι) (L : (Fin n → ℝ) →ₗ[ℝ] ℝ) : Prop :=
  ∀ p ∈ I, ∀ x, Fiber D F S I (single p) x → 1/12 ≤ L x

omit [Fintype κ] in
theorem Family.expensive (h : Family D F γ j r B S I f) (hp : Packing D z r w)
    (hz : InQ3 D F z) (hc : Controls D F j L z M) (hbig : M + 1 < ∑ k ∈ B, w k) :
    ExpensiveUnits D F S I L := by
  intro p hi x hx
  by_contra! hsmall
  obtain ⟨v,hv,hv'⟩ := hx.corner h.data.rows L
  have hev := hv.vertex hv.1.onFace (single_extreme p) (Subset.refl I) (fun _ hi hn ↦ (hn hi).elim)
  have hd := h.at_one hi hev hv.1.onFace hv.1.readings (hv'.trans_lt hsmall)
  let C := B.filter (fun i ↦ f i ≠ p)
  have hm := hc hd (hp.restrict (· ∈ C)) (by
    intro i hw
    have hC : i ∈ C := by by_contra e; simp [e] at hw
    obtain ⟨hiB,hne⟩ := mem_filter.mp hC
    refine ⟨?_,h.gain_one hiB⟩
    intro a ha
    refine ⟨(h.unit i hiB).2.1 ha,?_⟩
    intro he
    have e : a = p := mem_singleton.mp he
    subst a
    exact ha (((h.unit i hiB).2.2 p hi).trans (ite_eq_right (Ne.symm hne))))
  rw [← sum_filter,filter_mem_eq_inter,univ_inter] at hm
  have hs := sum_filter_add_sum_filter_not B (fun i ↦ f i = p) w
  change ∑ i ∈ B.filter (fun i ↦ f i = p), w i + ∑ i ∈ C, w i = _ at hs
  linarith [h.site_cap hp hz p]

end GroupOptimization.TrimodularIP.Positive
