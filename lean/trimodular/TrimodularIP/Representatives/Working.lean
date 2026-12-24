import TrimodularIP.Representatives.Consistency

/-! # The working restriction and the color errors of a cheap circuit -/

set_option autoImplicit false
noncomputable section

namespace GroupOptimization.TrimodularIP.Representatives

open Matrix Finset Function Circuits Sites
open scoped Classical

variable {ι : Type} [Fintype ι] {V : Submodule ℝ (ι → ℝ)}
  {I : Finset ι} {p : ℕ} {r q : ι → ℤ}
  {c : ι → Fin p} {a b : Fin p} {L : ι → ι} {i j k : ι}
  {F : ι → ι → ℤ} {G : Fin p → ι → ℤ} {d : Fin p} {S : Set ι}
  {h : ι → ℤ} {b₀ : (ι → ℝ) →ₗ[ℝ] ℝ} {δ β : ℝ}

/-- Conditions (C1)--(C4) on a coordinate restriction S where r vanishes.
The row h is any realization of the descended character. -/
structure ColoringProblem (V : Submodule ℝ (ι → ℝ)) (I : Finset ι) (p : ℕ)
    (r h : ι → ℤ) (S : Set ι) (b₀ : (ι → ℝ) →ₗ[ℝ] ℝ) (δ β : ℝ) : Prop
    extends ColoringSetup V I p r where
  zero : ∀ q, realVec q ∈ inside (project V I) S → r ⬝ᵥ q = 0
  character : Descends V I p (gain I r) h
  working : Working (inside (project V I) S) p h
  prices : Prices (inside (project V I) S) p h b₀ δ β

namespace ColoringProblem

variable (P : ColoringProblem V I p r h S b₀ δ β)
include P

theorem same (hg : ColorForms V I r c G) (d : Fin p) (hq : realVec q ∈ project V I) :
    G d ⬝ᵥ q ≡ h ⬝ᵥ q [ZMOD p] := by
  obtain ⟨v,hv,rfl⟩ := latticeLift P.unit hq
  exact (hg.congr d v hv).trans (P.character v hv).symm

theorem working_color (hg : ColorForms V I r c G) (d : Fin p) :
    Working (inside (project V I) S) p (G d) := by
  intro i hi
  obtain ⟨v,hv,hn⟩ := P.working _ hi
  exact ⟨v,hv,fun hd ↦ hn ((P.same hg d (mem_inside.mp (mem_inside.mp hv).1).1).dvd_iff.mp hd)⟩

theorem color_prices (hg : ColorForms V I r c G) (d : Fin p) :
    Prices (inside (project V I) S) p (G d) b₀ δ β := by
  refine ⟨P.prices.nonneg,fun q hq hn he ↦ P.prices.pays _ hq hn ?_,P.prices.pos,P.prices.gap⟩
  exact fun hd ↦ he ((P.same hg d (circuit_inside hq).elementary.mem).dvd_iff.mpr hd)

theorem sum_zero (hg : ColorForms V I r c G) (hq : realVec q ∈ inside (project V I) S) :
    ∑ i, G i ⬝ᵥ q = 0 := by
  rw [hg.total P.toColoringSetup (mem_inside.mp hq).1, P.zero _ hq, mul_zero]

theorem choose_pair (hc : Valid V I c) (hg : ColorForms V I r c G)
    (hq : Cheap (inside (project V I) S) b₀ δ q) :
    ∃ a b d : Fin p, a ≠ b ∧ (p = 3 → d ≠ a ∧ d ≠ b ∧ G d ⬝ᵥ q = 0) := by
  have hs := P.sum_zero hg hq.circuit.elementary.mem
  have hh (i : Fin p) : (p : ℤ) ∣ G i ⬝ᵥ q := (P.color_prices hg i).neutral hq
  have hb (i : Fin p) := abs_le.mp (P.color_bound hc (hg i) (circuit_inside hq.circuit))
  rcases P.modulus with rfl | rfl
  · exact ⟨0,1,0,by decide,by simp⟩
  simp only [Fin.sum_univ_three] at hs
  have h0 := hh 0
  have h1 := hh 1
  have h2 := hh 2
  have b0 := hb 0
  have b1 := hb 1
  have b2 := hb 2
  norm_num at h0 h1 h2
  by_cases e : G 0 ⬝ᵥ q = 0
  · exact ⟨1,2,0,by decide,fun _ ↦ ⟨by decide,by decide,e⟩⟩
  by_cases e' : G 1 ⬝ᵥ q = 0
  · exact ⟨0,2,1,by decide,fun _ ↦ ⟨by decide,by decide,e'⟩⟩
  exact ⟨0,1,2,by decide,fun _ ↦ ⟨by decide,by decide,by omega⟩⟩

theorem corrected (hg : ColorForms V I r c G) (hab : a ≠ b)
    (hq : realVec q ∈ inside (project V I) S) (he : G b ⬝ᵥ q - G a ⬝ᵥ q = 0)
    (hd : p = 3 → d ≠ a ∧ d ≠ b ∧ G d ⬝ᵥ q = 0) :
    ∀ i, G i ⬝ᵥ q = 0 := by
  have hs := P.sum_zero hg hq
  rcases P.modulus with hp|hp
  · have hu : ({a,b} : Finset (Fin p)) = univ :=
      eq_of_subset_of_card_le (subset_univ _) (by rw [card_pair hab, card_univ, Fintype.card_fin, hp])
    rw [← hu, sum_pair hab] at hs
    intro i
    have hi : i = a ∨ i = b := by simpa using (show i ∈ ({a,b} : Finset (Fin p)) by rw [hu]; simp)
    rcases hi with rfl|rfl <;> omega
  · obtain ⟨hda,hdb,hz⟩ := hd hp
    rw [sum_three hp hab hda hdb] at hs
    have hu : ({d,a,b} : Finset (Fin p)) = univ :=
      eq_of_subset_of_card_le (subset_univ _) (by simp [hda,hdb,hab,hp])
    intro i
    have hi : i = d ∨ i = a ∨ i = b := by
      simpa using (show i ∈ ({d,a,b} : Finset (Fin p)) by rw [hu]; simp)
    rcases hi with rfl|rfl|rfl <;> omega

end ColoringProblem

theorem ExchangeControl.cancel (hv : UnitSpace V) (hw : Working V p h)
    (hc : ExchangeControl V F p h) (hpr : Prices V p h b₀ δ β) :
    ∃ σ : ι → ℤ, (∀ j, σ j = 1 ∨ σ j = -1) ∧
      ∀ q, Cheap V b₀ δ q → (p = 3 → h ⬝ᵥ q = 0) → ∑ j, σ j * (F j ⬝ᵥ q) = 0 := by
  obtain ⟨σ,hs,he⟩ := consistentSigns hv hw hc hpr
  refine ⟨σ,hs,fun q hq hz ↦ ?_⟩
  have hm := hc.neutral_bound hq.circuit (hpr.neutral hq)
  have hn : 0 ≤ markCount F q := sum_nonneg fun _ _ ↦ abs_nonneg _
  by_cases h : markCount F q = 2
  · exact he _ hq h
  by_cases h1 : markCount F q = 1
  · obtain ⟨hp,heq⟩ := hc.neutral_single hq.circuit (hpr.neutral hq) h1
    simp [hz hp] at heq
  have h0 : markCount F q = 0 := by omega
  apply sum_eq_zero
  intro j hj
  rw [abs_eq_zero.mp ((sum_eq_zero_iff_of_nonneg
    (f := fun k ↦ |F k ⬝ᵥ q|) (fun _ _ ↦ abs_nonneg _)).mp h0 j hj),mul_zero]

end GroupOptimization.TrimodularIP.Representatives
