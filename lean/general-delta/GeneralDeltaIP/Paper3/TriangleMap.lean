import GeneralDeltaChallenges.Paper3Triangle
import GeneralDeltaIP.TerminalResult.Core

/-! # Converting a decomposition of the space of sums into private coordinates -/

set_option autoImplicit false
noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Paper.S3

open Function Relations Terminal
open scoped Classical

/-- Two linear lists with the same relations define an embedding of
the span of the first into the second ambient space. -/
theorem embed_range {D K H : Type} [AddCommGroup D] [Module (ZMod 2) D]
    [AddCommGroup K] [Module (ZMod 2) K] [AddCommGroup H] [Module (ZMod 2) H]
    (F : D →ₗ[ZMod 2] K) (G : D →ₗ[ZMod 2] H) (h : ∀ x, F x = 0 ↔ G x = 0) :
    ∃ Φ : K →ₗ[ZMod 2] H, (∀ x, Φ (F x) = G x) ∧ Set.InjOn Φ (LinearMap.range F : Set K) := by
  have same (x y : D) : F x = F y ↔ G x = G y := by
    simpa only [map_sub, sub_eq_zero] using h (x - y)
  obtain ⟨s, hs⟩ := F.rangeRestrict.exists_rightInverse_of_surjective F.range_rangeRestrict
  obtain ⟨Φ, hΦ⟩ := (G.comp s).exists_extend
  have act (x : D) : Φ (F x) = G x := by
    change (Φ.comp F.range.subtype) (F.rangeRestrict x) = _
    rw [hΦ, LinearMap.comp_apply]
    apply (same _ _).mp
    exact congrArg Subtype.val (DFunLike.congr_fun hs (F.rangeRestrict x))
  refine ⟨Φ, act, ?_⟩
  rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩ he
  rw [act, act] at he
  exact (same x y).mpr he

variable {E J T : Type}

def keep (S : Set E) : Bits E →ₗ[ZMod 2] Bits E where
  toFun := S.indicator
  map_add' := S.indicator_add'
  map_smul' a x := by
    funext i
    by_cases h : i ∈ S <;> simp [h]

/-- Splitting the preimage of the public space over cells permits a single
copy of the ambient label space for every private coordinate. -/
theorem private_coordinates [Fintype J] [Fintype T] (X : Space E)
    (c : E → J) (u : Bits E →ₗ[ZMod 2] Bits T) (h : Pair.Cells X c u) :
    ∃ (v : Bits E →ₗ[ZMod 2] Bits T) (d : Bits E →ₗ[ZMod 2] (J → Bits E)),
      (∀ x ∈ X, v x = u x) ∧ (∀ x, v x ∈ even T) ∧
      (∀ x, d x = 0 ↔ x ∈ X) ∧
      ∀ i j, c i ≠ j → d (Pi.single i 1) j = 0 := by
  obtain ⟨r, hr⟩ := X.subtype.exists_leftInverse_of_injective (Submodule.ker_subtype X)
  let π := X.subtype.comp r
  have eq (x : Bits E) (hx : x ∈ X) : π x = x :=
    congrArg Subtype.val (DFunLike.congr_fun hr (⟨x,hx⟩ : X))
  let d := LinearMap.pi (fun j ↦ (LinearMap.id - π).comp (keep (c ⁻¹' {j})))
  have coord (x : Bits E) (j : J) :
      d x j = (c ⁻¹' {j}).indicator x - π ((c ⁻¹' {j}).indicator x) := rfl
  refine ⟨u.comp π, d, fun x hx ↦ by rw [LinearMap.comp_apply, eq x hx], ?_, ?_, ?_⟩
  · intro x
    change u (π x) ∈ even T
    have := h.2.1 (π x) (r x).property
    simpa [even, parity] using this
  · intro x
    constructor
    · intro hx
      have eqsum : ∑ j : J, (c ⁻¹' {j}).indicator x = x := by
        funext i
        simp [Finset.sum_apply, Set.indicator]
      rw [← eqsum]
      refine X.sum_mem (fun j _ ↦ ?_)
      have he := congrFun hx j
      rw [coord, Pi.zero_apply, sub_eq_zero] at he
      rw [he]
      exact (r _).property
    intro hx
    funext j
    rw [coord, eq _ (h.1 {j} x hx), sub_self]
    rfl
  · intro i j hij
    have hz : (c ⁻¹' {j}).indicator (Pi.single i (1 : ZMod 2)) = 0 := by
      funext k
      by_cases hk : k = i
      · subst k
        simp [hij]
      by_cases h : c k = j <;> simp [h, hk]
    rw [coord, hz, map_zero, sub_zero]

end GroupOptimization.GeneralDeltaIP.Paper.S3
