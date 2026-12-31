import GeneralDeltaChallenges.SignedFactor
import GeneralDeltaIP.ReadingBox.Results

/-! # Integralizing the fundamental relations of a signed reading

Taking numerators preserves zero and commutes with negation. These two
properties suffice to preserve every homogeneous signed reading. Apply
this operation to a rational kernel vector whose only nonpivot entry
is a one, then read off integral coordinates in the pivot columns.
-/

namespace GroupOptimization.GeneralDeltaIP.Gain.Reading

open Matrix Finset
open Stable.Clause (Literal)
open Stable.Box (act atLit)

variable {k n : ℕ} {U : Matrix (Fin k) (Fin n) ℤ} {s : Fin k → Fin n}

private theorem rational_unit (i : Literal (Fin n)) (x : Fin n → ℚ) :
    ∑ j, (unit i j : ℚ) * x j = atLit x i := by
  rw [sum_eq_single_of_mem i.1 (mem_univ _)]
  · cases b : i.2 <;> simp [unit,atLit,act,b]
  exact fun j _ ne ↦ by simp [unit,ne]

private theorem num_zero {v : Fin n → ℤ} (h : Simple v) (x : Fin n → ℚ)
    (hx : ∑ j, (v j : ℚ) * x j = 0) : v ⬝ᵥ (Rat.num ∘ x) = 0 := by
  have lit (i : Literal (Fin n)) : atLit (Rat.num ∘ x) i = (atLit x i).num := by
    cases b : i.2 <;> simp [atLit,act,b]
  rcases h with rfl | ⟨i,rfl⟩ | ⟨i,j,_,rfl⟩
  · exact zero_dotProduct _
  · rw [rational_unit] at hx
    simp [unit_dot,lit,hx]
  simp only [Pi.add_apply,Int.cast_add,add_mul,sum_add_distrib,rational_unit] at hx
  rw [add_dotProduct,unit_dot,unit_dot,lit,lit,eq_neg_of_add_eq_zero_left hx]
  simp

private def scatter {K : Type} [CommRing K] (s : Fin k → Fin n) (v : Fin k → K) : Fin n → K :=
  ∑ i, Pi.single (s i) (v i)

private theorem mul_scatter {K : Type} [CommRing K] (A : Matrix (Fin k) (Fin n) K)
    (s : Fin k → Fin n) (v : Fin k → K) : A *ᵥ scatter s v = A.submatrix id s *ᵥ v := by
  rw [scatter,mulVec_sum]
  simp_rw [mulVec_single]
  funext i
  rw [Finset.sum_apply]
  rfl

private theorem off {K : Type} [CommRing K] (v : Fin k → K) {j : Fin n}
    (hj : j ∉ Set.range s) : scatter s v j = 0 := by
  rw [scatter, Finset.sum_apply]
  exact sum_eq_zero fun i _ ↦ Pi.single_eq_of_ne (fun e ↦ hj ⟨i,e.symm⟩) _

private theorem column (simple : ∀ i, Simple (U i)) (det : (U.submatrix id s).det ≠ 0)
    (j : Fin n) : ∃ v : Fin k → ℤ, U.submatrix id s *ᵥ v = U.col j := by
  by_cases hj : j ∈ Set.range s
  · obtain ⟨i,rfl⟩ := hj
    refine ⟨Pi.single i 1,?_⟩
    rw [mulVec_single]
    funext a
    simp
  have inj : Function.Injective s := by
    intro a b eq
    by_contra ne
    exact det (det_zero_of_column_eq ne (fun r ↦ by simp [eq]))
  let A := U.map (Int.castRingHom ℚ)
  let B := A.submatrix id s
  have unitDet : IsUnit B.det := by
    have eq : ((U.submatrix id s).det : ℚ) = B.det := by rw [Int.cast_det]; rfl
    rw [← eq,isUnit_iff_ne_zero]
    exact Int.cast_ne_zero.mpr det
  let v := B⁻¹ *ᵥ A.col j
  let x := Pi.single j (1 : ℚ) - scatter s v
  have ker : A *ᵥ x = 0 := by
    unfold x
    rw [mulVec_sub,mulVec_single,mul_scatter]
    change _ - B *ᵥ B⁻¹ *ᵥ A.col j = 0
    rw [mulVec_mulVec,mul_nonsing_inv _ unitDet,one_mulVec]
    simp
  have integer : U *ᵥ (Rat.num ∘ x) = 0 :=
    funext fun r ↦ num_zero (simple r) x (congrFun ker r)
  let t := Pi.single j (1 : ℤ) - Rat.num ∘ x
  have copy : scatter s (t ∘ s) = t := by
    funext a
    by_cases ha : a ∈ Set.range s
    · obtain ⟨i,rfl⟩ := ha
      rw [scatter,Finset.sum_apply,sum_eq_single_of_mem i (mem_univ _)]
      · simp
      exact fun b _ ne ↦ Pi.single_eq_of_ne (fun he ↦ ne (inj he.symm)) _
    rw [off _ ha]
    by_cases eq : a = j <;> simp [t,x,off _ ha,eq,off _ hj]
  refine ⟨t ∘ s,?_⟩
  rw [← mul_scatter,copy]
  simp [t,mulVec_sub,integer,mulVec_single]

theorem signedFactor : SignedFactor := by
  intro k n U simple s det
  choose v hv using column simple det
  exact ⟨Matrix.of fun i j ↦ v j i,Matrix.ext fun i j ↦ (congrFun (hv j) i).symm⟩

end GroupOptimization.GeneralDeltaIP.Gain.Reading
