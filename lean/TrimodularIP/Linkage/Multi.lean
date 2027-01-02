import TrimodularIP.Linkage.Expose
import TrimodularIP.Linkage.Selection
import TrimodularIP.Linkage.Large

/-! # Every multisite ray contains a marked triple (Lemma 6.2) -/

set_option autoImplicit false
noncomputable section

namespace GroupOptimization.TrimodularIP.Linkage

open Circuits Representatives Sites Sites.Projection Matrix Finset Function
open scoped Classical

variable {ι κ τ : Type} [Fintype ι] {n : ℕ} {D : Matrix ι (Fin n) ℤ}
  {F : Matrix κ (Fin n) ℝ} {γ r : Fin n → ℤ} {I J S T : Finset ι}
  {x y z d : Fin n → ℝ} {i j a b : ι} {P c : Form n}

variable [Fintype κ]

theorem noMinimalLarge (h : LocalData D F γ I) (hx : Excludes D F γ)
    (hr : PositionRay D r) (hs : footprint D I r = S) (hk : 4 ≤ S.card)
    (hmin : ∀ T ⊂ S, NoMulti D I T) : False := by
  have hsub : S ⊆ I := by rw [← hs];exact filter_subset _ _
  let p := (Subtype.val : S → ι)
  obtain ⟨c,hg,hc,h₁,h₂⟩ := expose h hr (by rw [hs];omega)
  obtain ⟨u,hu⟩ := selectLifts h (p := p) (fun t ↦ hsub t.property)
    Subtype.val_injective (c := c) (fun _ hy ↦ hc _ hy.1)
  have ht : Tests D I c p u univ := by
    refine ⟨hu.1,hg,fun t _ ↦ hu.optimal h (hmin _ ⟨?_,?_⟩)⟩
    · intro i hi
      obtain ⟨k,_,rfl⟩ := mem_image.mp hi
      exact k.property
    · intro he
      obtain ⟨k,hk,hkt⟩ := mem_image.mp (he t.property)
      have hkt' : k = t := Subtype.ext hkt
      subst k
      simp at hk
  have card : (univ : Finset S).card = S.card := by simp
  have ho := ht.large h hx (by rw [card];exact hk)
  have whole : univ.image p = S := by ext; simp [p]
  have he := (hu.1.sum_mem h univ)
  rw [whole] at he
  have hle := ho _ hr.nonneg (mem_kernel.mpr fun i hi ↦ by
    rw [mulVec_sub,Pi.sub_apply,reading_bit h hr hi,hs,he.2 i hi,sub_self])
  have hb : ∑ _t : S, (1:ℝ) ≤ c (∑ t, u t) := by
    rw [map_sum]
    exact sum_le_sum fun t _ ↦ h₂ (p t) _ (hu.1.lifts t)
  rw [sum_const,card,nsmul_eq_mul,mul_one] at hb
  linarith [show 4 ≤ (S.card:ℝ) by exact_mod_cast hk]

theorem markedTriple (h : LocalData D F γ I) (hx : Excludes D F γ)
    (hr : PositionRay D r) (hk : 2 ≤ (footprint D I r).card) :
    ∃ T ⊆ footprint D I r, Marked D I T := by
  let P (k : ℕ) := ∃ q, PositionRay D q ∧ footprint D I q ⊆ footprint D I r ∧
    2 ≤ (footprint D I q).card ∧ (footprint D I q).card = k
  have ex : ∃ k, P k := ⟨_,r,hr,Subset.rfl,hk,rfl⟩
  obtain ⟨q,hq,hs,hk,he⟩ := Nat.find_spec ex
  have ht := no_two h hx q hq
  by_cases h3 : (footprint D I q).card = 3
  · exact ⟨_,hs,h3,q,hq,rfl⟩
  exfalso
  apply noMinimalLarge h hx hq rfl (by omega)
  intro T hT y hy hsub
  by_contra! hn
  have hle := Nat.find_min' ex (show P (footprint D I y).card from
    ⟨y,hy,hsub.trans (hT.1.trans hs),hn,rfl⟩)
  exact ((card_le_card hsub).trans_lt (card_lt_card hT)).not_ge (he.le.trans hle)

end GroupOptimization.TrimodularIP.Linkage
