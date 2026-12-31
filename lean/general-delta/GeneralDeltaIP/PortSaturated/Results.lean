import GeneralDeltaChallenges.PortCoefficients
import GeneralDeltaIP.Saturation.Basis

/-! # Integral lifts of port coefficients and reduction modulo two -/

namespace GroupOptimization.GeneralDeltaIP.PortMap

open Matrix PortMinor Saturation

variable {I Y : Type} {E : I → Type} {p : I → ℕ} {D : Boards E p}
    {K : Type} [CommRing K]

theorem installCast (K : Type) [CommRing K] (D : Boards E p) (w : Ports I Y → ℤ) :
    (fun j ↦ (install ℤ D w j : K)) = install K D (fun i ↦ (w i : K)) := by
  ext (j|j) <;> simp [install]

variable [∀ i, Fintype (E i)]

theorem pullCast (K : Type) [CommRing K] (D : Boards E p) (z : Labels E Y → ℤ) :
    (fun i ↦ (pull ℤ D z i : K)) = pull K D (fun j ↦ (z j : K)) := by
  ext (⟨i,j⟩|y)
  · fin_cases j <;> simp [pull,blockWord,dotProduct]
  rfl

private theorem readDot (D : Boards E p) (w : Ports I Y → K) (i : I) (x : E i → ℤ) :
    blockWord K (install K D w) i ⬝ᵥ (fun j ↦ (x j : K)) =
      w (.inl (i,0)) * (((D i).a ⬝ᵥ x : ℤ) : K) +
      w (.inl (i,1)) * (((D i).b ⬝ᵥ x : ℤ) : K) := by
  simp [blockWord,install,dotProduct,add_mul,mul_assoc,Finset.sum_add_distrib,Finset.mul_sum]

/-- Reading an installed admissible word restores both independent
coefficients and the prescribed sum at the third port. -/
theorem restore (valid : ∀ i, (D i).Valid) {w : Ports I Y → K} (hw : admissible K D w) :
    pull K D (install K D w) = w := by
  funext j
  rcases j with ⟨i,j⟩ | y
  · have left : blockWord K (install K D w) i ⬝ᵥ (fun k ↦ ((D i).x k : K)) =
        w (.inl (i,0)) := by
      rw [readDot,(valid i).apart.1]
      rcases (valid i).left with ⟨zero,_⟩ | one
      · simp [(hw i).2.1 zero]
      simp [one]
    have right : blockWord K (install K D w) i ⬝ᵥ (fun k ↦ ((D i).y k : K)) =
        w (.inl (i,1)) := by
      rw [readDot,(valid i).apart.2]
      rcases (valid i).right with ⟨zero,_⟩ | one
      · simp [(hw i).2.2 zero]
      simp [one]
    fin_cases j <;> simp [pull,left,right,(hw i).1]
  rfl

theorem saturatedOf (rt : RoundTrip) : Saturated := by
  intro I Y _ _ E _ p D valid L fit
  obtain ⟨ok,rebuild_eq⟩ := rt valid L fit
  apply le_antisymm
  · intro v hv
    obtain ⟨w,hw,rfl⟩ := mem_modTwo.mp hv
    have installed : (fun j ↦ (install ℤ D w j : ℚ)) ∈ L := by
      rw [installCast,← rebuild_eq]
      exact Submodule.mem_sup_right ⟨_,hw,rfl⟩
    have read : pull ℤ D (install ℤ D w) = w := by
      have eq := restore valid (ok _ hw)
      rw [← installCast,← pullCast] at eq
      exact funext fun i ↦ Int.cast_injective (α := ℚ) (congrFun eq i)
    refine ⟨_,mem_modTwo.mpr ⟨install ℤ D w,installed,rfl⟩,?_⟩
    rw [← pullCast,read]
  rintro _ ⟨z,hz,rfl⟩
  obtain ⟨x,hx,rfl⟩ := mem_modTwo.mp hz
  exact mem_modTwo.mpr ⟨pull ℤ D x,⟨_,hx,(pullCast ℚ D x).symm⟩,pullCast (ZMod 2) D x⟩

end GroupOptimization.GeneralDeltaIP.PortMap
