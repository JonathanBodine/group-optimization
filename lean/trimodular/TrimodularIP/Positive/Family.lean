import TrimodularIP.Positive.HeightOne

/-!
# Extracting the site display of a packing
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


/-- Active terms of a finite indexed packing, with sites and units. -/
structure Family (D : Matrix ι (Fin n) ℤ) (F : Matrix κ (Fin n) ℝ)
    (γ : Fin n → ℤ) (j : κ) (r : τ → Fin n → ℤ)
    (B : Finset τ) (S : Set ι) (I : Finset ι) (f : τ → ι) : Prop where
  data : Local D F γ j S I
  site : ∀ k ∈ B, f k ∈ I
  unit : ∀ k ∈ B, Lift D S I (f k) (r k)
  listed : ∀ i ∈ I, ∃ k ∈ B, f k = i

omit [Fintype τ] [Fintype κ] in
theorem Family.gain_one (h : Family D F γ j r B S I f) {k : τ} (hk : k ∈ B) :
    gain F j (realVec (r k)) = 1 :=
  (h.data.eq _ (h.unit k hk).2.1).trans ((h.unit k hk).sum (h.site k hk))

omit [Fintype τ] [Fintype κ] in
theorem pure_display {a : ι → ℤ} (ha : 0 ≤ a)
    (hr : ∀ k ∈ B, PositionRay D (r k))
    (he : ∀ x, On D (used D r B) x → pay a (realMat D *ᵥ x) = gain F j x)
    (hg : ∀ k ∈ B, gain F j (realVec (r k)) = 1) :
    ∃ I : Finset ι, (I : Set ι) ⊆ used D r B ∧
      ∀ x, On D (used D r B) x → gain F j x = sumAt D I x := by
  let I := univ.filter fun i ↦ i ∈ used D r B ∧ a i ≠ 0
  have hu (i) (hi : i ∈ I) : a i = 1 := by
    obtain ⟨⟨k,hk,hne⟩,hn⟩ := (mem_filter.mp hi).2
    have hx := (hr k hk).2
    have hh := (he _ (on_used hk)).trans (hg k hk)
    rw [← realVec_mulVec,pay_cast] at hh
    have hp : a ⬝ᵥ (D *ᵥ r k) = 1 := by exact_mod_cast hh
    have hb : a i * (D *ᵥ r k) i ≤ 1 := by
      rw [← hp]
      exact single_le_sum (f := fun l ↦ a l * (D *ᵥ r k) l)
        (fun l _ ↦ mul_nonneg (ha _) (hx _)) (mem_univ i)
    rw [← realVec_mulVec,realVec_apply,Int.cast_ne_zero] at hne
    have h1 : 1 ≤ (D *ᵥ r k) i := by
      have hx' : 0 ≤ (D *ᵥ r k) i := hx i
      omega
    have h0 : 0 ≤ a i := ha i
    have hh' := mul_le_mul_of_nonneg_left h1 h0
    rw [mul_one] at hh'
    omega
  refine ⟨I,fun _ hi ↦ (mem_filter.mp hi).2.1,fun x hx ↦ ?_⟩
  rw [← he x hx,sumAt]
  change (∑ i, realVec a i * (realMat D *ᵥ x) i) = _
  rw [← sum_subset (s₁ := I) (subset_univ I) (f := fun i ↦ realVec a i * (realMat D *ᵥ x) i)
    (by
      intro i _ hi
      by_cases hs : i ∈ used D r B
      · have h0 : a i = 0 := by
          by_contra h
          exact hi (mem_filter.mpr ⟨mem_univ i,hs,h⟩)
        simp [h0]
      simp [hx.off hs])]
  exact sum_congr rfl fun i hi ↦ by simp [hu i hi]


omit [Fintype κ] in
theorem family_exists (hm : MassRows D F γ) (hp : Packing D z r w)
    (hB : B.Nonempty) (hw : ∀ k ∈ B, 0 < w k)
    (hg : ∀ k ∈ B, gain F j (realVec (r k)) = 1)
    (hs : ∀ x, OnSupportFace D (displacement r w) x → 0 ≤ gain F j x) :
    ∃ I f, Family D F γ j r B (used D r B) I f := by
  let S := used D r B
  have hr (k) (hk : k ∈ B) := hp.rays k (hw k hk)
  obtain ⟨a,ha⟩ := gain_row hm j
  have hv : UnitSpace (inside (columns D) S) := unit_inside (UnitSpace.of_columns hm.tu) S
  have hprice : Price (inside (columns D) S) (pay a) := by
    intro u hu hn
    obtain ⟨⟨x,rfl⟩,hx⟩ := mem_inside.mp hu
    change 0 ≤ realVec a ⬝ᵥ (realMat D *ᵥ x)
    rw [ha]
    refine hs _ ⟨hn,fun i hi ↦ ?_⟩
    by_contra hne
    obtain ⟨k,hk,he⟩ := hx hne
    exact he ((hp.member (hw k hk)).2 i hi)
  obtain ⟨b,hb,hbe⟩ := pay_nonneg_row hv hprice
  obtain ⟨I,hI,he⟩ := pure_display hb hr (fun x hx ↦
    (hbe _ (mem_inside.mpr ⟨⟨x,rfl⟩,hx⟩)).trans (ha x)) hg
  have hunit (k) (hk : k ∈ B) := sumAt_one hm (hr k hk)
    ((he _ (on_used hk)).symm.trans (hg k hk))
  obtain ⟨k,hk⟩ := hB
  obtain ⟨d,_⟩ := hunit k hk
  let _ : Nonempty I := ⟨d⟩
  choose! f hf using hunit
  have hl (k) (hk : k ∈ B) : Lift D S I (f k).val (r k) :=
    ⟨hr k hk,on_used hk,hf k hk⟩
  have hl' (i) (hi : i ∈ I) : ∃ k ∈ B, (f k).val = i := by
    obtain ⟨k,hk,hne⟩ := hI hi
    refine ⟨k,hk,?_⟩
    by_contra he'
    exact hne ((hf k hk i hi).trans (ite_eq_right (Ne.symm he')))
  refine ⟨I,fun k ↦ (f k).val,⟨hm,?_,he⟩,fun k _ ↦ (f k).property,hl,hl'⟩
  intro i hi
  obtain ⟨k,hk,rfl⟩ := hl' i hi
  exact ⟨_,hl k hk⟩

end GroupOptimization.TrimodularIP.Positive
