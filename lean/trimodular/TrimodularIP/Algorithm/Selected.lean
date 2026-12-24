import TrimodularIP.Algorithm.Thirds
import TrimodularIP.Algorithm.BitSearch
import TrimodularIP.Representatives.Integral

/-!
# Lemma 3.3(b) · Selecting rows from the support of a representative

A tight index includes its original row label. Signs are reversed on
upper tight rows when transporting the modular dependence to Q. Neither
the row labels nor the identity rows have to be unique as vectors.
-/

noncomputable section

namespace GroupOptimization.TrimodularIP.UnitBox

open Matrix Circuits Representatives Function Finset
open scoped Classical

variable {ι : Type} {n : ℕ} {X : UnitBox ι n} {v u : Fin n → ℝ}
  {B : Matrix (Fin n) (Fin n) ℤ} {D : Matrix (X.Tight v) (Fin n) ℤ}
  {p : ℤ} {w H : Fin n → ℤ} {a : X.Tight v → ℤ}

def orientedCoeff (a : X.Tight v → ℤ) (i : X.Tight v) : ℤ :=
  if X.slack v i.val = 0 then a i else -(a i)

def liftCoeff (a : X.Tight v → ℤ) : ι → ℤ :=
  extend (fun i : X.Tight v ↦ i.val) (orientedCoeff a) 0

theorem liftCoeff_tight (a : X.Tight v → ℤ) (i : X.Tight v) :
    liftCoeff a i.val = orientedCoeff a i :=
  Subtype.val_injective.extend_apply _ _ i

theorem liftCoeff_other (a : X.Tight v → ℤ) {i : ι}
    (hi : i ∉ Set.range (fun j : X.Tight v ↦ j.val)) :
    liftCoeff a i = 0 := Function.extend_apply' _ _ i hi

theorem Tight.row_zero (i : X.Tight v) (x : Fin n → ℝ) :
    (realMat (X.tightMatrix v) *ᵥ x) i = 0 ↔ (realMat X.Q *ᵥ x) i.val = 0 := by
  change realMat (X.tightMatrix v) i ⬝ᵥ x = 0 ↔ _
  rw [X.tight_sign]
  split
  · rfl
  · rw [neg_dotProduct,neg_eq_zero]
    rfl

variable [Fintype ι]

def selected (a : X.Tight v → ℤ) : Finset ι :=
  (univ.filter (fun i ↦ a i ≠ 0)).image (fun i ↦ i.val)

theorem selected_indices (a : X.Tight v → ℤ) :
    (selected a : Set ι) = Set.range (fun i : support a ↦ i.val.val) := by
  ext j
  simp [selected,Set.mem_range,mem_support]

theorem selected_independent (h : X.Coordinates v B D w p)
    (hs : IndependentPositions (columns D) (support a)) :
    LinearIndepOn ℝ (realMat X.Q).row (selected a : Set ι) := by
  have hinj : Injective (fun i : support a ↦ i.val.val) :=
    Subtype.val_injective.comp Subtype.val_injective
  rw [selected_indices,linearIndepOn_range_iff hinj,Fintype.linearIndependent_iff]
  intro c hc i
  obtain ⟨z,⟨y,hy⟩,hne,hz⟩ := hs.isolate i.property
  let t := (realMat B)⁻¹ *ᵥ y
  have ht : realMat (X.tightMatrix v) *ᵥ t = z := by
    unfold t
    rw [mulVec_mulVec,← h.positions]
    exact hy
  have hi : (realMat X.Q *ᵥ t) i.val.val ≠ 0 := by
    rw [Ne,← Tight.row_zero i.val,ht]
    exact hne
  have hj (j : support a) (hji : j ≠ i) : (realMat X.Q *ᵥ t) j.val.val = 0 := by
    rw [← Tight.row_zero j.val,ht]
    exact hz _ j.property (fun h ↦ hji (Subtype.ext h))
  have hsum := congrArg (fun r ↦ r ⬝ᵥ t) hc
  change (∑ j : support a, c j • realMat X.Q j.val.val) ⬝ᵥ t = (0 : Fin n → ℝ) ⬝ᵥ t at hsum
  rw [sum_dotProduct,zero_dotProduct,sum_eq_single_of_mem i (mem_univ i) ?_,
    smul_dotProduct,smul_eq_mul] at hsum
  · exact (mul_eq_zero.mp hsum).resolve_right hi
  intro j _ hji
  rw [smul_dotProduct,smul_eq_mul]
  exact mul_eq_zero_of_right _ (hj j hji)

theorem liftCoeff_eval (a : X.Tight v → ℤ) (x : Fin n → ℤ) :
    liftCoeff a ⬝ᵥ (X.Q *ᵥ x) = a ⬝ᵥ (X.tightMatrix v *ᵥ x) := by
  symm
  refine Fintype.sum_of_injective (fun i : X.Tight v ↦ i.val) Subtype.val_injective
    (fun i ↦ a i * (X.tightMatrix v *ᵥ x) i) (fun i ↦ liftCoeff a i * (X.Q *ᵥ x) i) ?_ ?_
  · intro i hi
    rw [liftCoeff_other _ hi,zero_mul]
  intro i
  rw [liftCoeff_tight]
  change a i * (X.tightMatrix v i ⬝ᵥ x) = orientedCoeff a i * (X.Q i.val ⬝ᵥ x)
  by_cases h : X.slack v i.val = 0
  · have he : X.tightMatrix v i = X.Q i.val := by ext; simp [tightMatrix,h]
    simp [he,orientedCoeff,h]
  have he : X.tightMatrix v i = -X.Q i.val := by ext; simp [tightMatrix,h]
  simp [he,orientedCoeff,h,neg_dotProduct]

theorem selected_dependence (h : X.Coordinates v B D w p) (ht : ChartTest B v w p H)
    (ha : ∀ y : Fin n → ℤ, a ⬝ᵥ (D *ᵥ y) ≡ H ⬝ᵥ y [ZMOD p]) :
    X.Dependence (selected a) p (liftCoeff a) := by
  constructor
  · intro i hi
    by_cases he : i ∈ Set.range (fun j : X.Tight v ↦ j.val)
    · obtain ⟨j,rfl⟩ := he
      have hz : a j = 0 := by
        by_contra hn
        exact hi (mem_image.mpr ⟨j,mem_filter.mpr ⟨mem_univ _,hn⟩,rfl⟩)
      rw [liftCoeff_tight]
      simp [orientedCoeff,hz]
    exact liftCoeff_other _ he
  · by_contra! hd
    apply ht.nonzero
    apply (ha w).dvd_iff.mp
    apply dvd_sum
    intro i _
    refine dvd_mul_of_dvd_left ?_ _
    have he := hd i.val
    rw [liftCoeff_tight,orientedCoeff] at he
    split at he
    · exact he
    · exact dvd_neg.mp he
  · intro x
    have hn : B.det ≠ 0 := abs_pos.mp (h.det.trans_gt h.denom.1)
    have eq : D *ᵥ (B *ᵥ x) = X.tightMatrix v *ᵥ x := by
      apply realVec_injective
      rw [realVec_mulVec,realVec_mulVec,realVec_mulVec,h.positions,mulVec_mulVec,
        nonsing_inv_mul_cancel_right _ _ (det_isUnit hn)]
    rw [liftCoeff_eval,← eq]
    exact (ha _).dvd_iff.mpr (ht.kills x)

end GroupOptimization.TrimodularIP.UnitBox
