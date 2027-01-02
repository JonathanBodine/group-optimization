import TrimodularIP.Positive.Group

/-!
# Restricting the site display to the support of a family of units
-/

noncomputable section

namespace GroupOptimization.TrimodularIP.Positive

open Circuits Matrix Sites Representatives Marked Negative Finset Function
open scoped Classical

variable {ι κ τ : Type} {n : ℕ} {D : Matrix ι (Fin n) ℤ} {F : Matrix κ (Fin n) ℝ}
  {γ : Fin n → ℤ} {v y z : Fin n → ℝ} {j : κ} {L : (Fin n → ℝ) →ₗ[ℝ] ℝ}

variable {S : Set ι} {J A : Finset ι}

variable [Fintype ι] [Fintype κ] {I : Finset ι} {q : Fin n → ℤ} {m : κ → ℤ}


omit [Fintype ι] in
theorem sumAt_restrict (hy : On D S y) :
    sumAt D (J.filter (· ∈ S)) y = sumAt D J y :=
  sum_subset (filter_subset _ _) (fun _ hi hn ↦ hy.off (fun he ↦ hn (mem_filter.mpr ⟨hi,he⟩)))

omit [Fintype ι] in
theorem sumAt_away (hy : On D (S \ (A : Set ι)) y) :
    sumAt D A y = 0 :=
  sum_eq_zero fun _ hi ↦ hy.off (fun h ↦ h.2 hi)

variable {r : τ → Fin n → ℤ} {B : Finset τ}

omit [Fintype κ] in
theorem localize (hm : MassRows D F γ) (hr : ∀ i, PositionRay D (r i))
    (he : ∀ y, On D (used D r B) y → gain F j y = sumAt D J y)
    (f : τ → J)
    (hf : ∀ i, ∀ k ∈ J, (realMat D *ᵥ realVec (r i)) k = if k = (f i).val then 1 else 0) :
    let I := J.filter (· ∈ used D r B)
    Local D F γ j (used D r B) I ∧ (∀ i ∈ B, (f i).val ∈ I) ∧
      ∀ i ∈ B, Lift D (used D r B) I (f i).val (r i) := by
  let I := J.filter (· ∈ used D r B)
  have hl (i) (hi : i ∈ B) : Lift D (used D r B) I (f i).val (r i) :=
    ⟨hr i,on_used hi,fun k hk ↦ hf i k (mem_filter.mp hk).1⟩
  refine ⟨⟨hm,?_,fun y hy ↦ (he y hy).trans (sumAt_restrict hy).symm⟩,?_,hl⟩
  · intro k hk
    obtain ⟨hk',i,hi,hne⟩ := mem_filter.mp hk
    have hki : k = (f i).val := by
      by_contra h
      exact hne ((hf i k hk').trans (ite_eq_right h))
    rw [hki]
    exact ⟨_,hl i hi⟩
  intro i hi
  exact mem_filter.mpr ⟨(f i).property,i,hi,by rw [hf i _ (f i).property,ite_eq_left rfl];norm_num⟩

theorem HeightData.group [Fintype τ] [Nonempty τ] (h : HeightData D F j v S A J L)
    (hs : SiteFacts) (hsw : ColoringSwitchMarks) (hm : MassData D F γ L z)
    (hr : ∀ i, PositionRay D (r i)) (ho : ∀ i, On D (S \ (A : Set ι)) (realVec (r i)))
    (hg : ∀ i, gain F j (realVec (r i)) = 1)
    (hl : ∀ i, L (realVec (r i)) ≤ Negative.epsilon) :
    ∃ C : Finset τ, 0 < C.card ∧
      Batching.batchSize (1 / 1728) (Fintype.card τ) ≤ C.card ∧
      ∀ q, PositionRay D q → On D (used D r C) (realVec q) →
        gain F j (realVec q) = 0 ∨ gain F j (realVec q) = 1 := by
  have he (x) (hx : On D (S \ (A : Set ι)) x) : gain F j x = sumAt D J x := by
    rw [h.eq _ (hx.mono Set.sdiff_subset),sumAt_away hx,add_zero]
  choose f hf using fun i ↦ sumAt_one hm.rows (hr i) ((he _ (ho i)).symm.trans (hg i))
  have hf' (i) (k : J) :
      (realMat D *ᵥ realVec (r i)) k.val = if k = f i then 1 else 0 := by
    rw [hf i _ k.property]
    by_cases hk : k = f i
    · simp [hk]
    simp [hk,show k.val ≠ (f i).val from mt Subtype.ext hk]
  obtain ⟨B,hB,hsz,b,hb⟩ := h.certificate hsw hm hr
    (fun i ↦ (ho i).mono Set.sdiff_subset) hl f hf'
  obtain ⟨hc,hfB,hlB⟩ := localize (B := B) hm.rows hr
    (fun x hx ↦ he x (hx.mono (used_subset ho))) f hf
  obtain ⟨C,_,hsize,hgood⟩ := hs.group hc hb (fun i ↦ (f i).val) hfB hlB
  have hBp : (0:ℝ) < B.card := by exact_mod_cast hB
  refine ⟨C,?_,?_,hgood⟩
  · exact_mod_cast (show (0:ℝ) < C.card by linarith)
  unfold Batching.batchSize at *
  linarith

end GroupOptimization.TrimodularIP.Positive
