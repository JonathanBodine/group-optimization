import Challenges.DeltaModularIP.Shared.Slices
import GroupOptimization.DeltaModularIP.Defs
import GroupOptimization.DeltaModularIP.Shared.BoundedLoops
import GroupOptimization.DeltaModularIP.Shared.Intersection.Integral
import GroupOptimization.DeltaModularIP.Shared.LocalPrograms

noncomputable section

namespace GroupOptimization.DeltaModularIP

open Matrix Module GroupSFM.Machine
open scoped Classical

variable {E K : Type} [Field K] [Fintype E] {n r s : ℕ}

open Shared

/-- On the support of a circuit the section is a line. Its primitive row gives
a presentation of content one to which cap descent applies directly. -/
private theorem circuitEntryBound (L : RationalSpace E) (c : E → ℤ) (hc : Circuit L c)
    (i : E) : (c i).natAbs ≤ μ L := by
  by_cases hi : c i = 0
  · simp [hi]
  let S := Function.support c
  let j : S := ⟨i, hi⟩
  let A : Matrix (Fin 1) S ℤ := Matrix.of fun _ e ↦ c e
  have hA : Cap.Presents A (Binary.sectionSpace L S) := by
    constructor
    · apply linearIndependent_unique_iff.mpr
      intro h
      have hz : (c i : ℚ) = 0 := congrFun h j
      exact hi (Int.cast_eq_zero.mp hz)
    apply le_antisymm
    · apply Submodule.span_le.mpr
      rintro _ ⟨a, rfl⟩
      refine Binary.mem_sectionSpace.mpr ⟨_, hc.2.1, ?_, rfl⟩
      funext e
      have hz : c e = 0 := not_ne_iff.mp e.property
      exact Int.cast_eq_zero.mpr hz
    · intro x hx
      obtain ⟨y, hy, hz, rfl⟩ := Binary.mem_sectionSpace.mp hx
      let z : E → ℚ := fun e ↦ c e
      let a := y i / (c i : ℚ)
      have he : y - a • z = 0 := by
        by_contra hn
        have hs : Function.support (y - a • z) ⊆ S := by
          intro e h
          by_contra h'
          have hy0 : y e = 0 := congrFun hz ⟨e, h'⟩
          have hc0 : c e = 0 := not_ne_iff.mp h'
          exact h (by simp [hy0, z, hc0])
        have hi' : i ∈ Function.support (y - a • z) := by
          rw [hc.2.2.2 _ hn (L.sub_mem hy (L.smul_mem a hc.2.1)) hs]
          exact hi
        have hci : (c i : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hi
        exact hi' (by simp [z, a, div_mul_cancel₀ _ hci])
      rw [sub_eq_zero.mp he, map_smul]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩)
  have hd : Cap.content A = 1 := by
    apply Nat.eq_one_of_dvd_one
    conv_rhs => rw [← hc.2.2.1]
    apply Finset.dvd_gcd
    intro e _
    by_cases h : c e = 0
    · simp [h]
    have := Cap.content_dvd A (fun _ ↦ ⟨e, h⟩)
    rwa [Cap.magnitude, det_fin_one] at this
  have h := hA.atMost_iff.mp (Cap.rho_le_iff.mp (Cap.rho_section_le L S)) (fun _ ↦ j)
  rwa [Cap.normalized, hd, Nat.div_one, Cap.magnitude, det_fin_one] at h

/-- Lemma 2.3 (Lattice bases and duality). Every lattice basis extends to one of
the full integer lattice and its maximal minors are already normalized. Complementary
minors have equal magnitudes, μ is dual invariant and bounds circuit entries, and
binary reduction commutes with duality. The two summands of the equivalence enumerate
the complementary sets, in arbitrary orders. -/
theorem latticeBasesAndDuality (L : RationalSpace E) :
    (∀ {k : ℕ} (b : Basis (Fin k) ℤ (lattice L)),
      let Φ : Matrix E (Fin k) ℤ := Matrix.of fun i j ↦ (b j).val i
      (∃ (a : ℕ) (B : Basis (Fin k ⊕ Fin a) ℤ (lattice (⊤ : RationalSpace E))),
        ∀ i, (B (.inl i)).val = (b i).val) ∧
      content Φᵀ = 1 ∧ (∀ J, π Φ J = (Φ.submatrix J id).det) ∧
      μ L = Finset.univ.sup (magnitude Φᵀ)) ∧
    (∀ {k l : ℕ} (Φ : Matrix E (Fin k) ℤ) (Ψ : Matrix E (Fin l) ℤ),
      IntegralBasis Φ L → IntegralBasis Ψ (dual L) → ∀ e : (Fin k ⊕ Fin l) ≃ E,
      (π Ψ (e ∘ Sum.inr)).natAbs = (π Φ (e ∘ Sum.inl)).natAbs) ∧
    μ (dual L) = μ L ∧
    (∀ c, Circuit L c → ∀ i, (c i).natAbs ≤ μ L) ∧
    bin (dual L) = dual (bin L) := by
  refine ⟨?_, ?_, Cap.rho_dual L, circuitEntryBound L, Saturation.modTwo_dual L⟩
  · intro k b Φ
    obtain ⟨a, _, B, hB⟩ := Intersection.extend (le_top : L ≤ ⊤) b
    have hc : content Φᵀ = 1 := Intersection.primitive_rows b
    refine ⟨⟨a, B, hB⟩, hc, fun J ↦ ?_, ?_⟩
    · simp [π, hc]
    · have h : Cap.Presents Φᵀ L := Intersection.presents_rows b
      change Cap.rho L = Finset.univ.sup (Cap.magnitude Φᵀ)
      change Cap.content Φᵀ = 1 at hc
      rw [h.rho_eq, hc, Nat.div_one]
  · intro k l Φ Ψ hΦ hΨ e
    rw [natAbs_π, natAbs_π]
    exact (Cap.Presents.normalized_complementary (A := Φᵀ) (B := Ψᵀ)
      (L := L) hΦ hΨ e).symm

end GroupOptimization.DeltaModularIP
end
