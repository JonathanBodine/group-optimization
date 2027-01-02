import GroupOptimization.DeltaModularIP.StableSetsAndBoxOptimization.FractionalPacking.Definitions
import GroupOptimization.DeltaModularIP.StableSetsAndBoxOptimization.FractionalPacking.IntegerPointsInWidePolytopesHelpers
import GroupOptimization.DeltaModularIP.StableSetsAndBoxOptimization.FractionalPacking.InterpolationFromSplittingHelpers

noncomputable section

namespace GroupOptimization.DeltaModularIP.StableBox

open Matrix Module GroupSFM.Machine ResiduePatterns
open Polyhedra (intVec ratVec)
open Circuits (realMat)
open scoped Classical Pointwise

variable {n m t k g ν : ℕ} {E G : Type}

open private largeWidthForcesMarkedPacking_aux_max
  from GroupOptimization.DeltaModularIP.StableSetsAndBoxOptimization.Common

open Shared.splittingFromLongestPartitions_aux_Proof
open private splittingFromLongestPartitions_aux_primitive splittingFromLongestPartitions_aux_parts
  splittingFromLongestPartitions_aux_bound splittingAndRounding_aux_kernel
  from GroupOptimization.DeltaModularIP.StableSetsAndBoxOptimization.Common

open Shared.interpolationInWideResidueClass_aux_Proof in
private theorem interpolationInWideResidueClass_aux_set [AddCommGroup G]
    (T : Matrix (Fin m) (Fin n) ℤ) (F : Matrix (Fin k) (Fin n) ℤ)
    (γ : (Fin n → ℤ) →+ G) (l u : Fin n → ℤ) (b : Fin m → ℤ) (r : G) :
    F.mulVec '' labelledBox T b γ r l u =
      attainable T F (fun i ↦ γ (Pi.single i 1)) l u b r := by
  ext z
  simp only [Set.mem_image, labelledBox, Set.mem_ofPred_eq, attainable, Set.mem_Icc,
    interpolationFromSplitting_aux_label, and_assoc]

open Shared.interpolationInWideResidueClass_aux_Proof in
private theorem interpolationInWideResidueClass_aux_cushion (P : Set (Fin k → ℝ)) (η : ℝ) :
    η • (P - P) = cushion P η := by
  ext v
  constructor
  · rintro ⟨_, ⟨x, hx, y, hy, rfl⟩, rfl⟩
    exact ⟨x, hx, y, hy, rfl⟩
  · rintro ⟨x, hx, y, hy, rfl⟩
    exact ⟨_, ⟨x, hx, y, hy, rfl⟩, rfl⟩

open Shared.interpolationInWideResidueClass_aux_Proof in
/-- Lemma 17.7 (Interpolation in a wide residue class). When the residue hull P
is wide, the full level hull lies in its indicated enlargement. Every congruent
level with the prescribed neighborhood inside the full hull is attained. -/
theorem interpolationInWideResidueClass {n m k : ℕ} {G : Type} [AddCommGroup G] [Fintype G]
    (T : Matrix (Fin m) (Fin n) ℤ) (F : Matrix (Fin k) (Fin n) ℤ)
    (B : ℕ) (hB : SplittingBound (kerZ T) F B) (γ : (Fin n → ℤ) →+ G)
    (lower upper : Fin n → ℤ) (b : Fin m → ℤ) (t : Fin k → ℤ) (r : G)
    (l : ℕ) (hl : 1 ≤ l) :
    let S := 2 * (k + 1) * scaledBound G B
    let S' := l * S + S + 1
    let η := ((S : ℝ) + 1) / (l * (S : ℝ))
    let FX := F.mulVec '' labelledBox T b γ r lower upper
    let 𝒦 := levelHull FX
    let P := levelHull (FX ∩ residue t S)
    WidthAtLeast P ((S : ℝ) * S' * (4^k - 1) / 3) →
      𝒦 ⊆ P + η • (P - P) ∧
      ∀ z ∈ residue t S, {intVec ℝ z} + η • (P - P) ⊆ 𝒦 → z ∈ FX := by
  rintro S J η A K P ⟨hne, hw⟩
  have ne : (intVec ℝ '' (A ∩ residue t S)).Nonempty := by
    by_contra! hem
    simp [P, levelHull, hem] at hne
  obtain ⟨_, ⟨v, ⟨hv, hv'⟩, rfl⟩⟩ := id ne
  obtain ⟨x, hx, he⟩ := hv
  have lo : lower ≤ upper := hx.1.trans hx.2.1
  by_cases trivial : B = 0 ∨ k = 0
  · have const : ∀ w ∈ A, w = v := by
      rintro _ ⟨y, hy, rfl⟩
      rw [← he]
      rcases trivial with h | h
      · by_contra hn
        have hg : F *ᵥ (y - x) ≠ 0 := by rwa [mulVec_sub, sub_ne_zero]
        obtain ⟨p, q, j, z, w, _, total, hz⟩ := interpolationFromSplitting_aux_splits hB (y-x)
          (by rw [mulVec_sub, hy.2.2.1, hx.2.2.1, sub_self]) hg
        have he0 : j = 0 := by
          by_contra! hj
          have := (hz ⟨0, Nat.pos_of_ne_zero hj⟩).2.2.1
          omega
        subst j
        exact hg (by rw [← total]; simp)
      · subst k
        exact Subsingleton.elim _ _
    have heq : A = {v} := Set.eq_singleton_iff_unique_mem.mpr ⟨⟨x,hx,he⟩, const⟩
    have hi : A ∩ residue t S = {v} := by rw [heq, Set.singleton_inter_of_mem hv']
    have pk : P = {intVec ℝ v} := by simp [P, levelHull, hi]
    have kk : K = {intVec ℝ v} := by simp [K, levelHull, heq]
    have zero : (0 : Fin k → ℝ) ∈ η • (P - P) :=
      ⟨_, ⟨_, pk.symm ▸ Set.mem_singleton _, _, pk.symm ▸ Set.mem_singleton _, rfl⟩, by simp⟩
    refine ⟨fun y hy ↦ ⟨y, pk.symm ▸ kk ▸ hy, 0, zero, add_zero _⟩, ?_⟩
    intro z _ hz
    have eq : intVec ℝ z ∈ K := hz ⟨_, Set.mem_singleton _, 0, zero, add_zero _⟩
    rw [kk, Set.mem_singleton_iff] at eq
    rw [heq, Set.mem_singleton_iff]
    exact funext fun i ↦ Int.cast_injective (α := ℝ) (congrFun eq i)
  push Not at trivial
  let γ' := fun i ↦ γ (Pi.single i 1)
  have eq : A = attainable T F γ' lower upper b r :=
    interpolationInWideResidueClass_aux_set T F γ lower upper b r
  have gr : residue t S = grid t S := by simp [residue, grid]
  have fin : (intVec ℝ '' (A ∩ residue t S)).Finite := by
    have box : (Set.Icc lower upper).Finite := Set.finite_Icc _ _
    exact (((box.subset (show labelledBox T b γ r lower upper ⊆ Set.Icc lower upper
      from fun y hy ↦ ⟨hy.1, hy.2.1⟩)).image F.mulVec).inter_of_left _).image _
  have wide := integerPointsInWidePolytopes_aux_wide fin ne hw
  rw [eq, gr] at ne wide
  have ww : Shared.Gain.Wide (intVec ℝ '' (attainable T F γ' lower upper b r ∩ grid t S))
      (S * (J : ℝ) * Shared.integerPointsInWidePolytopes_aux_Proof.flatConstant k) := by
    unfold Shared.integerPointsInWidePolytopes_aux_Proof.flatConstant
    rw [← mul_div_assoc]
    exact wide
  obtain ⟨cover, lift⟩ := interpolationInWideResidueClass_aux_residueAttainment T F γ'
    (Nat.pos_of_ne_zero trivial.2) le_rfl (Nat.pos_of_ne_zero trivial.1)
    (interpolationFromSplitting_aux_splits hB) lower upper b t r l lo hl ne ww
  change levelHull A ⊆ levelHull (A ∩ residue t S) + η •
    (levelHull (A ∩ residue t S) - levelHull (A ∩ residue t S)) ∧
    ∀ z ∈ residue t S, {intVec ℝ z} + η • (levelHull (A ∩ residue t S) -
      levelHull (A ∩ residue t S)) ⊆ levelHull A → z ∈ A
  rw [eq, gr, interpolationInWideResidueClass_aux_cushion]
  constructor
  · intro w hw
    obtain ⟨y, hy, v, hv, h⟩ := cover w hw
    exact ⟨y, hy, v, hv, h.symm⟩
  · exact fun z hz hi ↦ lift z hz (fun v hv ↦ hi ⟨_, Set.mem_singleton _, v, hv, rfl⟩)

end GroupOptimization.DeltaModularIP.StableBox
end
