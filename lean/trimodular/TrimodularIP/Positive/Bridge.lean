import TrimodularIP.Positive.Face

/-!
# Passing from the old height function to a tangent price
-/

noncomputable section

namespace GroupOptimization.TrimodularIP.Positive

open Circuits Matrix Sites Representatives Marked Negative Finset Function
open scoped Classical

variable {ι κ τ : Type} {n : ℕ} {D : Matrix ι (Fin n) ℤ} {F : Matrix κ (Fin n) ℝ}
  {γ : Fin n → ℤ} {v y z : Fin n → ℝ} {j : κ} {L : (Fin n → ℝ) →ₗ[ℝ] ℝ}

variable {S : Set ι} {J A : Finset ι}

variable [Fintype ι] [Fintype κ]

structure HeightData (D : Matrix ι (Fin n) ℤ) (F : Matrix κ (Fin n) ℝ)
    (j : κ) (v : Fin n → ℝ) (S : Set ι) (A J : Finset ι)
    (L : (Fin n → ℝ) →ₗ[ℝ] ℝ)  : Prop extends Display D F j v S A J where
  vertex : Vertex D F v
  height : gain F j v = 1
  cheap : L v < 1/12
  anchors : A.card ≤ 2
  tangent : ∀ d, On D S d → 0 ≤ T D F v d → sumAt D A d ≤ 0

theorem HeightData.estimate (h : HeightData D F j v S A J L) (hc : Chart D F γ v 3)
    {q : ι ⊕ κ → ℤ} (hq : Circuit (space D F v S) q)
    (hy : T D F v y = realVec q) :
    |sumAt D A y| ≤ 2 := by
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply (Finset.sum_le_card_nsmul _ _ 1 (fun i _ ↦ hc.one_bound (circuit_inside hq) hy (.inl i))).trans
  simpa using (show (A.card:ℝ) ≤ 2 by exact_mod_cast h.anchors)

theorem HeightData.toHeight (h : HeightData D F j v S A J L) (hm : MassData D F γ L z)
    (hc : Chart D F γ v 3) {ℓ : ι → ℝ} (hl : 0 ≤ ℓ)
    (he : ∀ x, ℓ ⬝ᵥ (realMat D *ᵥ x) = L x)
    {g : (ι ⊕ κ → ℝ) →ₗ[ℝ] ℝ} (hg : ∀ y, g (T D F v y) = gain F j y) :
    Height (space D F v S) (leafMap κ J) (oldLoss D κ v ℓ)
      (row (leaves (leafMap κ J)) - g) := by
  have eq (y) (hy : On D S y) :
      leaves (leafMap κ J) ⬝ᵥ T D F v y - g (T D F v y) = -sumAt D A y := by
    rw [h.toDisplay.leaves,hg,h.eq _ hy]; ring
  refine ⟨(leaves_form _ _).sub ((hc.form_integral hg).restrict _),?_,?_,?_,?_⟩
  · intro x hx hn
    obtain ⟨y,rfl,hy⟩ := lift_space h.base hx
    change 0 ≤ leaves (leafMap κ J) ⬝ᵥ T D F v y - g (T D F v y)
    rw [eq y hy]
    exact neg_nonneg.mpr (h.tangent y hy hn)
  · intro q hq
    obtain ⟨y,hd,hy⟩ := lift_space h.base hq.elementary.mem
    change |leaves (leafMap κ J) ⬝ᵥ realVec q - g (realVec q)| ≤ 2
    rw [← hd,eq y hy,abs_neg]
    exact h.estimate hc hq hd
  · intro q hq
    obtain ⟨y,hd,_⟩ := lift_space h.base hq.elementary.mem
    change |leaves (leafMap κ J) ⬝ᵥ realVec q - (leaves (leafMap κ J) ⬝ᵥ realVec q - g (realVec q))| ≤ 3
    rw [sub_sub_cancel,← hd,hg,gain,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<3)]
    have hb : |(F *ᵥ y) j| ≤ 1 := hc.one_bound (circuit_inside hq) hd (.inr j)
    linarith
  intro q hq hn ht hs
  obtain ⟨y,hd,_⟩ := lift_space h.base hq.elementary.mem
  apply hc.singleton_price hm h.cheap hl he (circuit_inside hq) hd hn h.height
  rw [← hg,hd]
  change leaves (leafMap κ J) ⬝ᵥ realVec q - g (realVec q) = 0 at ht
  exact (sub_eq_zero.mp ht).symm.trans hs

end GroupOptimization.TrimodularIP.Positive
