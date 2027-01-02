import TrimodularIP.Sites.SupportRays

/-!
# Restriction to the support face, Lemma 5.2

The chart is an integer matrix with a selected integer left inverse.
The lift and its inverse transport the cone, every tight and loose
reading, the character, and the entire multiset of rays.
-/

set_option autoImplicit false
noncomputable section

namespace GroupOptimization.TrimodularIP.Sites

open Circuits Representatives Matrix Finset Function
open scoped Classical

variable {ι : Type} [Fintype ι] {V : Submodule ℝ (ι → ℝ)}

open Face

variable {κ : Type} {n : ℕ} {D : Matrix ι (Fin n) ℤ}
  {F : Matrix κ (Fin n) ℝ} {γ f H Y : Fin n → ℤ} {I J : Finset ι}
  {M η : ℝ}

/-- **Restriction to the support face (Lemma 5.2)**. Inactive rows
are discarded by passing to the subtype of the active positions. -/
theorem support_restriction (h : MassRows D F γ) {v : Fin n → ℤ}
    (hv : 0 ≤ realMat D *ᵥ realVec v)
    (hb : ∀ i, |(stacked D F *ᵥ realVec v) i| ≤ 13)
    (hex : ∀ w : Fin n → ℤ, OnSupportFace D (realVec v) (realVec w) →
      InQ3 D F (realVec w) → ¬ TargetResidue γ w) :
    let S := support (D *ᵥ v)
    ∃ (s : ℕ) (P : Matrix (Fin n) (Fin s) ℤ) (u : Fin s → S) (Y : Fin s → ℤ),
      let D' := tight D S P
      let F' := F * realMat P
      let γ' := γ ᵥ* P
      Chart D S P u ∧ P *ᵥ Y = v ∧ Y = read D u *ᵥ v ∧
      SquareMinorBound (stacked D F * realMat P) 1 ∧
      (∀ i, 1 ≤ (D' *ᵥ Y) i ∧ (D' *ᵥ Y) i ≤ 13) ∧
      (∀ i, |(F' *ᵥ realVec Y) i| ≤ 13) ∧
      (∀ w : Fin s → ℤ, InQ3 D' F' (realVec w) → ¬ TargetResidue γ' w) ∧
      (∀ r, PositionRay D' r → ¬ TargetResidue γ' r) ∧
      ((∀ r, ¬ Charged γ' r) ∨ MassRows D' F' γ') := by
  let S := support (D *ᵥ v)
  obtain ⟨s,P,u,c,hb'⟩ := build_chart h S
  let Y := read D u *ᵥ v
  have hY : P *ᵥ Y = v := c.lift v Set.Subset.rfl
  obtain ⟨h1,h2,h3⟩ := support_face h.rounding h.tu hv hb hex
  have hface (w : Fin s → ℤ) (hn : 0 ≤ realMat D *ᵥ realVec (P *ᵥ w)) :
      OnSupportFace D (realVec v) (realVec (P *ᵥ w)) := by
    refine ⟨hn,fun i hi ↦ ?_⟩
    rw [← realVec_mulVec] at hi ⊢
    have hz : (D *ᵥ v) i = 0 := by simpa using hi
    have hh : (D *ᵥ (P *ᵥ w)) i = 0 := not_ne_iff.mp (fun h ↦ c.supported_int w h hz)
    rw [realVec_apply,hh,Int.cast_zero]
  refine ⟨s,P,u,Y,c,hY,rfl,hb',?_,?_,?_,?_,?_⟩
  · intro i
    rw [tight_int,hY]
    exact (h1 i).resolve_left i.property
  · intro i
    rw [← mulVec_mulVec,← realVec_mulVec,hY]
    exact h2 _
  · intro w hw
    have hz := (c.slab F (realVec w)).mp hw
    rw [← realVec_mulVec] at hz
    rw [TargetResidue,← dotProduct_mulVec]
    exact hex _ (hface w (fun i ↦ (hz.1 i).1)) hz
  · intro r hr
    have hr' := (c.ray h hb' r).mp hr
    rw [TargetResidue,← dotProduct_mulVec]
    exact h3 _ hr' (hface r hr'.nonneg)
  · by_cases he : ∃ j, ¬ (3:ℤ) ∣ (γ ᵥ* P) j
    · exact .inr (mass c h hb' he)
    · push Not at he
      exact .inl (fun r hc ↦ hc (Finset.dvd_sum fun j _ ↦ dvd_mul_of_dvd_left (he j) (r j)))

/-- In Theorem 5.1 it suffices to prove the bound when every position
is strictly positive and there is no target point anywhere in the box. -/
theorem integral_of_active {R : ℕ}
    (active : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] {n : ℕ}
      (D : Matrix ι (Fin n) ℤ) (F : Matrix κ (Fin n) ℝ) (γ : Fin n → ℤ), MassRows D F γ →
      ∀ (Y : Fin n → ℤ), (∀ i, 1 ≤ (D *ᵥ Y) i ∧ (D *ᵥ Y) i ≤ 13) →
      (∀ i, |(F *ᵥ realVec Y) i| ≤ 13) →
      (∀ w : Fin n → ℤ, InQ3 D F (realVec w) → ¬ TargetResidue γ w) →
      (∀ r, PositionRay D r → ¬ TargetResidue γ r) →
      ∀ l : Multiset (Fin n → ℤ), (∀ r ∈ l, PositionRay D r) → l.sum = Y →
      (l.filter (Charged γ)).card ≤ R) : IntegralDecompositions := by
  refine ⟨R,?_⟩
  intro ι κ _ _ n D F γ h l hl hb hex
  obtain ⟨s,P,u,Y,c,_,he,hb',h1,h2,h3,h4,h5⟩ :=
    support_restriction h (positionRaySum_nonneg hl) hb hex
  obtain ⟨hr,hs,hc,_⟩ := c.decomposition h hb' l hl Set.Subset.rfl
  rw [← hc]
  rcases h5 with hzero | hrows
  · simp [hzero]
  exact active _ _ _ hrows Y h1 h2 h3 h4 _ hr (hs.trans he.symm)

end GroupOptimization.TrimodularIP.Sites
