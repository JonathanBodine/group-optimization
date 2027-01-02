import GroupOptimization.DeltaModularIP.PreliminariesAndMainProofs.LatticeBasesAndDuality
import GroupOptimization.DeltaModularIP.StableSetsAndBoxOptimization.BoxOptimization.LeastModulusForAffinePricingHelpers.Choice
import GroupOptimization.DeltaModularIP.StableSetsAndBoxOptimization.BoxOptimization.TuSectionForRowSpacesHelpers

noncomputable section

namespace GroupOptimization.DeltaModularIP.StableBox

open Matrix Module GroupSFM.Machine ResiduePatterns
open Polyhedra (intVec ratVec)
open Circuits (realMat)
open scoped Classical Pointwise

variable {n m t k g ν : ℕ} {E G : Type}

open Shared.splittingFromLongestPartitions_aux_Proof
open private largeWidthForcesMarkedPacking_aux_Proof.largeWidthForcesMarkedPacking_aux_max
  splittingFromLongestPartitions_aux_bound splittingAndRounding_aux_kernel
  from GroupOptimization.DeltaModularIP.StableSetsAndBoxOptimization.Common

open ProgramBounds (Fast Solves)
open leastModulusForAffinePricing_aux_data

/-- Specialize the uniform bound of Proposition 18.5 to a fixed number of rows
for the polynomial-time reductions that use only the total charge. -/
theorem leastModulusForAffinePricing_aux_fixedRows :
    ∃ (program : Program) (c e : ℕ), ∀ k₀ : ℕ, ∃ d : ℕ, ∀ {n : ℕ} (F : Matrix (Fin k₀) (Fin n) ℤ)
      (t : Fin k₀ → ℤ) (p ℓ u : Fin n → ℤ) (X : Set (Fin n → ℤ)) (M : ℕ),
      ℓ ≤ u → X ⊆ Set.Icc ℓ u → 1 ≤ M → ExactMixtures X F t (refinedProfit p ℓ u) M →
      let levels := (F.mulVec '' X).ncard
      let input := start (sliceInput F t p ℓ u)
      ∀ countOptimizations : Bool,
        let call := fun query cost reply ↦
          pricingOracle X F t countOptimizations query cost reply ∧
            ∀ (j : ℕ) (v : Value), query = .pair (.bit true) (.pair (.idx j) v) → j ≤ M
        withOracle call program input fun cost out ↦
          ∃ (m : ℕ) (price answer : Value), out = .pair price answer ∧
            m ≤ M ∧ PriceReply X F t p ℓ u m price ∧ MaxReply (exactSlice X F t) p answer ∧
            cost.calls ≤ (if countOptimizations then levels + m else m) ∧
            (∀ ops, PricingOperations call program input ops out →
              ops ≤ (n + levels + m + k₀ + 2)^(k₀ + c)) ∧
            cost.time ≤ (n + levels + m + 2)^d ∧
            cost.bits ≤ (n + k₀ + input.width + m.size + 2)^e := by
  obtain ⟨program,c,d,e,run⟩ := leastModulusForAffinePricing_aux_uniform
  refine ⟨program,c,e,fun k₀ ↦ ?_⟩
  have small : Time (fun a : ℕ ↦ a) (fun a ↦ ((a + k₀ + 2)^(k₀+1)+2)^d) :=
    ((((Small.base.add (.const k₀)).add (.const 2)).pow (k₀+1)).add (.const 2)).pow d
  obtain ⟨D,hD⟩ := small.bound
  refine ⟨D,?_⟩
  intro n F t p ℓ u X M order box hM mix levels input count call
  apply run k₀ F t p ℓ u X M order box hM mix count
  rintro cost out ⟨m,price,answer,eq,le,cert,best,calls,ops,_,time,bits⟩
  exact ⟨m,price,answer,eq,le,cert,best,calls,ops,time.trans (hD (n+levels+m)),bits⟩

namespace splittingInTheoremC_aux_data

open Shared Shared.Gain Finset
open tuSectionForRowSpaces_aux_data fewZeroPins_aux_Proof

variable {r D : ℕ}

/-- Every enumeration of a lattice row basis presents the rational space, and
its maximal minors already have content one. -/
private theorem splittingInTheoremC_aux_rows {I : Type} (A : Matrix I (Fin n) ℤ)
    (L : RationalSpace (Fin n)) (hA : LatticeBasis Aᵀ L) (e : Fin m ≃ I) :
    Cap.Presents (A.submatrix e id) L ∧
      μ L = Finset.univ.sup (magnitude (A.submatrix e id)) := by
  let b : Basis I ℤ (lattice L) := (Basis.span hA.1).map (LinearEquiv.ofEq _ _ hA.2)
  let c := b.reindex e.symm
  have hc : Intersection.rows (L := L) c = A.submatrix e id := by
    ext i j
    change (c i).val j = _
    simp only [c, Basis.reindex_apply, Equiv.symm_symm, b, Basis.map_apply]
    exact congrFun (Basis.coe_span_apply hA.1 (e i)) j
  rw [← hc]
  exact ⟨Intersection.presents_rows c, ((latticeBasesAndDuality L).1 c).2.2.2⟩

/-- A lattice basis of the perpendicular gives equations for the original
space. This also applies to the combined row set indexed by a disjoint sum. -/
theorem splittingInTheoremC_aux_minors {I : Type} [Fintype I]
    (A : Matrix I (Fin n) ℤ) (L : RationalSpace (Fin n)) (hA : LatticeBasis Aᵀ (dual L))
    (hL : μ L ≤ D) : kernel A = L ∧ DeltaModular A D := by
  let e := (Fintype.equivFin I).symm
  have hp := (splittingInTheoremC_aux_rows A _ hA e).1
  have hr : row A = dual L := by
    have he : Set.range ((overQ A).row ∘ e) = Set.range (overQ A).row :=
      e.surjective.range_comp _
    have hp' : Submodule.span ℚ (Set.range ((overQ A).row ∘ e)) = dual L := hp.2
    rw [he] at hp'
    exact hp'
  constructor
  · have he : kernel (A.submatrix e id) = L := by
      change LinearMap.ker ((A.submatrix e id).map (Int.castRingHom ℚ)).mulVecLin = L
      rw [← Cap.dual_rowSpace, hp.2, dual_eq, Binary.dual_dual]
    rw [← he]
    ext x
    simp only [kernel, LinearMap.mem_ker, mulVecLin_apply, funext_iff]
    exact ⟨fun hx i ↦ hx (e i), fun hx i ↦ by obtain ⟨j, rfl⟩ := e.surjective i; exact hx j⟩
  · intro r hrank rows cols
    have hcard : r = Fintype.card I := by
      rw [hrank, Matrix.rank_eq_finrank_span_row]
      change finrank ℚ (row A) = _
      rw [hr, hp.dim]
    by_cases hinj : Function.Injective rows
    · let f := Equiv.ofBijective rows
        ((Fintype.bijective_iff_injective_and_card rows).mpr
          ⟨hinj, by rw [Fintype.card_fin, hcard]⟩)
      have bound := (splittingInTheoremC_aux_rows A _ hA f).2
      rw [(latticeBasesAndDuality L).2.2.1] at bound
      have le := (Finset.le_sup (f := magnitude (A.submatrix f id))
        (Finset.mem_univ cols)).trans (bound.symm.le.trans hL)
      exact le
    obtain ⟨i,j,hij,ne⟩ := Function.not_injective_iff.mp hinj
    rw [det_zero_of_row_eq ne (by ext t; simp [hij])]
    exact Nat.zero_le _

end splittingInTheoremC_aux_data
end GroupOptimization.DeltaModularIP.StableBox
end
