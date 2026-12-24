import TrimodularIP.Positive.Trial

/-!
# The price inequality for the one-anchor tangent cone
-/

noncomputable section

namespace GroupOptimization.TrimodularIP.Positive

open Circuits Matrix Sites Representatives Marked Negative Finset Function
open scoped Classical

variable {ι κ τ : Type} {n : ℕ} {D : Matrix ι (Fin n) ℤ} {F : Matrix κ (Fin n) ℝ}
  {γ : Fin n → ℤ} {v y z : Fin n → ℝ} {j : κ} {L : (Fin n → ℝ) →ₗ[ℝ] ℝ}

variable {S : Set ι} {J A : Finset ι}

variable [Fintype ι] [Fintype κ] {I : Finset ι} {q : Fin n → ℤ} {m : κ → ℤ}

variable {P : Set ι} {u : ι ⊕ κ → ℤ} {ℓ : ι → ℝ} {δ b : ℝ} {p k l : ι}


omit [Fintype κ] in
theorem gain_step (t : ℝ) : gain F j (v + t • y) = gain F j v + t * gain F j y := by
  rw [← H_eval,map_add,map_smul,smul_eq_mul,H_eval,H_eval]

theorem Step.old_nn (h : Step D F v P y u) (hl : 0 ≤ ℓ) :
    0 ≤ oldLoss D κ v ℓ ⬝ᵥ T D F v y := by
  rw [h.eq]
  exact dotProduct_nonneg_of_nonneg (old_loss hl).1 (cast_nn h.nonneg)

theorem Trial.pair_slope (h : Trial D F γ j v 2 S I {p} J)
    (hc : Context D F γ j S I L ℓ δ) (ha : Anchors)
    (hv : (realMat D *ᵥ v) p = 1/2) (hg : gain F j v = 1/2)
    (hf : fee ℓ (supp D v) ≤ 2 * δ)
    (hd : 0 ≤ δ) (hb : 0 < b) (hb' : b < 1/12) (hδ : 12 * δ ≤ b)
    (hbad : ∀ k ∈ J, ¬ PairPoint D F S I ℓ b p k)
    (hs : Step D F v (region S I {p} J) y u) :
    2/3 * gain F j y ≤ 5/6 * sumAt D J y +
      (6/b) * (oldLoss D κ v ℓ ⬝ᵥ T D F v y) := by
  let c := oldLoss D κ v ℓ ⬝ᵥ T D F v y
  have hc₀ : 0 ≤ c := hs.old_nn hc.loss.nonneg
  have hs₀ : 0 ≤ sumAt D J y := by rw [h.count hs]; positivity
  have hh := h.display.eq y hs.onFace
  rw [show sumAt D {p} y = (realMat D *ᵥ y) p from sum_singleton _ _] at hh
  have h₁ : |(realMat D *ᵥ y) p| ≤ 3/2 := by
    have he := h.chart.bound _ hs.circuit _ hs.eq (.inl p)
    norm_num at he; exact he
  have h₂ : |(F *ᵥ y) j| ≤ 3/2 := by
    have he := h.chart.bound _ hs.circuit _ hs.eq (.inr j)
    norm_num at he; exact he
  have hb₁ : gain F j y ≤ 9/2 := by unfold gain;linarith [abs_le.mp h₂]
  have hc' : 0 ≤ 6/b * c := by positivity
  by_cases hsmall : b/2 ≤ c
  · have hcc : 3 ≤ 6/b * c := by rw [div_mul_eq_mul_div,le_div_iff₀ hb];linarith
    change _ ≤ _ + 6/b * c
    linarith
  have he : read D F v (.inr j) = read D F v (.inl p) := by
    rw [read_loose,read_old];unfold gain at hg; linarith
  obtain ⟨a,ha'⟩ := h.chart.diff y ⟨u,hs.eq.symm⟩ _ _ he
  change (F *ᵥ y) j - (realMat D *ᵥ y) p = (a:ℝ) at ha'
  have ha'' : gain F j y - 3 * (realMat D *ᵥ y) p = 3 * a := by
    unfold gain; linarith
  change _ ≤ _ + 6/b * c
  by_contra! hfail
  have ha₀ : a ≤ 0 := by
    by_contra! hn
    have : (1:ℝ) ≤ a := by exact_mod_cast (show 1 ≤ a by omega)
    linarith [abs_le.mp h₁]
  have ha₁ : (a:ℝ) ≤ 0 := by exact_mod_cast ha₀
  have hsz : sumAt D J y ≤ 3 := by linarith [abs_le.mp h₁]


  let U := ({p} : Finset ι) ∪ active D J y
  have hu : U ⊆ I := union_subset h.anchor ((filter_subset _ _).trans h.leaves)
  have hcard : (U.card:ℝ) ≤ 4 := by
    have hA : (active D J y).card ≤ 3 := by rw [h.count hs] at hsz;exact_mod_cast hsz
    have hB := card_union_le ({p} : Finset ι) (active D J y)
    rw [card_singleton] at hB
    exact_mod_cast (show U.card ≤ 4 by unfold U;omega)
  have hfee : fee ℓ (supp D v) + c + U.card * δ ≤ b := by
    linarith [mul_le_mul_of_nonneg_right hcard hd]
  obtain ⟨P,hv',hy',hw,hb'',hp⟩ := h.patch hc hs hb' hfee
  have hpt : p ∈ U := mem_union_left _ (mem_singleton_self p)
  have ht := hv'.add_smul hy' (1/3)
  have ht' := h.chart.third hs.circuit hs.eq hs.nonneg
  have hit := ha.hit hp p hpt _ ht ht'
  rw [← hp.data.eq _ ht,gain_step,mulVec_add,mulVec_smul,Pi.add_apply,Pi.smul_apply,
    smul_eq_mul] at hit
  have hpos : 0 < (active D J y).card := by
    have hpos' : 0 < sumAt D J y := by linarith
    rw [h.count hs] at hpos'
    exact_mod_cast hpos'
  obtain ⟨k,hk⟩ := card_pos.mp hpos
  have hkJ := (mem_filter.mp hk).1
  have hne : p ≠ k := by
    intro e
    exact disjoint_left.mp h.disjoint (mem_singleton.mpr e.symm) hkJ
  apply hbad k hkJ
  apply ha.pairPoint hp hw hu hpt (mem_union_right _ hk) hne _ hc.loss.nonneg hb''
  intro he'
  have hlink := he' _ ht ht'
  rw [← hp.data.eq _ ht,gain_step,mulVec_add,mulVec_smul,Pi.add_apply,Pi.smul_apply,
    smul_eq_mul,Pi.add_apply,Pi.smul_apply,smul_eq_mul,h.zero k hkJ,h.reads hs hk] at hlink
  linarith

end GroupOptimization.TrimodularIP.Positive
