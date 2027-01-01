import GeneralDeltaChallenges.AstraDiskCoordinates
import GeneralDeltaIP.RepairCoeffs.Results

/-! # A free potential system determines the right-hand matrix uniquely -/

set_option autoImplicit false
noncomputable section
namespace GroupOptimization.GeneralDeltaIP.Astra.Disk

open Set Matrix Binary Relations Block PairRepair Interpolation CyclicTest
open scoped Classical

variable {E M L : Type} [Fintype E] [Fintype M]
  {Q : Relations.Rel E M} {R : Matrix L E (ZMod 2)} {N : Matrix L M (ZMod 2)}
  {Y : Bits E →ₗ[ZMod 2] Bits M}

omit [Fintype E] in
lemma matrix_ext {A B : Matrix L M (ZMod 2)} (h : ∀ u, A *ᵥ u = B *ᵥ u) : A = B := by
  ext i j
  simpa using congrFun (h (Pi.single j 1)) i

omit [Fintype E] [Fintype M] in
lemma splitValue (x : Bits (E ⊕ M)) :
    Sum.elim (phys E M x) (marks E M x) = x := by
  funext i
  cases i <;> rfl

lemma uniquePresentation (free : freeInput Q) (ker : physicalKernel Q R) :
    ∃! N, presents Q R N := by
  let f := (marks E M).comp Q.subtype
  have top : LinearMap.range f = ⊤ := by
    rw [LinearMap.range_comp,Submodule.range_subtype]
    exact free
  obtain ⟨s,hs⟩ := f.exists_rightInverse_of_surjective top
  let g := (phys E M).comp (Q.subtype.comp s)
  have pick (a : Bits M) : Sum.elim (g a) a ∈ Q := by
    have h : marks E M (s a).val = a := DFunLike.congr_fun hs a
    have eq := splitValue (s a).val
    rw [h] at eq
    exact eq.symm ▸ (s a).property
  let N := LinearMap.toMatrix' (R.mulVecLin.comp g)
  refine ⟨N,?_,?_⟩
  · intro w a
    have eq : Sum.elim (w - g a) (0 : Bits M) =
        Sum.elim w a - Sum.elim (g a) a := by
      funext i
      cases i <;> simp
    have test := ker (w - g a)
    rw [eq,Submodule.sub_mem_iff_left _ (pick a),mulVec_sub,sub_eq_zero] at test
    unfold N
    rw [LinearMap.toMatrix'_mulVec]
    exact test
  · intro M h
    apply matrix_ext
    intro a
    unfold N
    rw [LinearMap.toMatrix'_mulVec]
    exact ((h _ a).mp (pick a)).symm

lemma presents.zero (h : presents Q R N) (shift : translation Q) : N *ᵥ 1 = 0 := by
  simpa using ((h _ _).mp shift).symm

end GroupOptimization.GeneralDeltaIP.Astra.Disk
