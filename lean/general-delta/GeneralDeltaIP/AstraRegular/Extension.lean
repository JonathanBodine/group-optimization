import GeneralDeltaChallenges.AstraRegularLink
import GeneralDeltaIP.Packing.Results

/-! # The bilinear extension criterion -/

set_option autoImplicit false
noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Astra.Regular

open Matrix Function Binary Relations Triangular
open scoped Classical

variable {E : Type} [Fintype E] {r s : ℕ} {A : Matrix (Fin r) E ℤ}
  {B : Matrix (Fin s) E ℤ} {U : Space E}

namespace Form

omit [Fintype E] in
theorem sameReduction (A D : Matrix (Fin r) E ℤ) :
    (A + (2 : ℤ) • D).map (Int.castRingHom (ZMod 2)) = A.map (Int.castRingHom (ZMod 2)) := by
  ext i j
  simp [show (2 : ZMod 2) = 0 by decide]

theorem shift (D : Matrix (Fin r) E ℤ)
    {x : Bits E} (hx : x ∈ dual (Binary.rowSpace A)) (t : Bits (Fin r)) :
    pairing (A + (2 : ℤ) • D) x t =
      pairing A x t + t ⬝ᵥ (D.map (Int.castRingHom (ZMod 2)) *ᵥ x) := by
  have hx' : x ∈ dual (Binary.rowSpace (A + (2 : ℤ) • D)) := by
    rw [Binary.rowSpace,sameReduction]
    exact hx
  have eq : halfCycle (A + (2 : ℤ) • D) x = halfCycle A x + D *ᵥ digits x := by
    have same : (2 : ℤ) • halfCycle (A + (2 : ℤ) • D) x =
        (2 : ℤ) • (halfCycle A x + D *ᵥ digits x) := by
      rw [twice_halfCycle hx',smul_add,twice_halfCycle hx,add_mulVec,smul_mulVec]
    exact funext fun i ↦ mul_left_cancel₀ (by decide : (2 : ℤ) ≠ 0) (congrFun same i)
  rw [pairing,eq,pairing,← dotProduct_add]
  congr 1
  ext i
  simp [mulVec,dotProduct]

omit [Fintype E] in
theorem comparison (a : Lifts A U) (b : Lifts B U) :
    ∃ (P : Matrix (Fin r) (Fin s) ℤ) (D : Matrix (Fin r) E ℤ),
      A = P * B + (2 : ℤ) • D := by
  have rows (i) : (A.map (Int.castRingHom (ZMod 2))).row i ∈ Binary.rowSpace B := by
    rw [b.2,← a.2]
    exact Submodule.subset_span ⟨i,rfl⟩
  choose c hc using fun i ↦ mem_rowSpace_iff.mp (rows i)
  let P := Matrix.of fun i ↦ digits (c i)
  have he : P.map (Int.castRingHom (ZMod 2)) = Matrix.of c := by
    ext i j
    exact cast_digits _ _
  have eq : (P*B).map (Int.castRingHom (ZMod 2)) = A.map (Int.castRingHom (ZMod 2)) := by
    rw [Matrix.map_mul,he]
    ext i j
    exact congrFun (hc i) j
  have dvd (i j) : (2 : ℤ) ∣ A i j - (P*B) i j := by
    have h : ((A i j - (P*B) i j : ℤ) : ZMod 2) = 0 := by
      rw [Int.cast_sub,sub_eq_zero]
      exact congrFun (congrFun eq.symm i) j
    simpa using (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp h
  choose d hd using dvd
  exact ⟨P,Matrix.of d,by ext i j; simp [← hd]⟩

theorem comparePair (P : Matrix (Fin r) (Fin s) ℤ) (D : Matrix (Fin r) E ℤ)
    {x : Bits E} (hx : x ∈ dual (Binary.rowSpace B)) (t : Bits (Fin r)) :
    cocycle (P * B + (2 : ℤ) • D) t = cocycle B (t ᵥ* P.map (Int.castRingHom (ZMod 2))) ∧
    pairing (P * B + (2 : ℤ) • D) x t =
      pairing B x (t ᵥ* P.map (Int.castRingHom (ZMod 2))) + t ⬝ᵥ (D.map (Int.castRingHom (ZMod 2)) *ᵥ x) := by
  have hx' : x ∈ dual (Binary.rowSpace (P*B)) := by
    rw [cycle_iff,Matrix.map_mul,← mulVec_mulVec,cycle_iff.mp hx,mulVec_zero]
  have eq : halfCycle (P*B) x = P *ᵥ halfCycle B x := by
    have same : (2 : ℤ) • halfCycle (P*B) x = (2 : ℤ) • P *ᵥ halfCycle B x := by
      rw [twice_halfCycle hx',← mulVec_smul,twice_halfCycle hx,mulVec_mulVec]
    exact funext fun i ↦ mul_left_cancel₀ (by decide : (2 : ℤ) ≠ 0) (congrFun same i)
  constructor
  · rw [cocycle,cocycle,sameReduction,Matrix.map_mul,vecMul_vecMul]
  rw [shift D hx',pairing,pairing,eq,← dotProduct_mulVec]
  congr 2
  ext i
  simp [mulVec,dotProduct]

theorem represent (b : dual U →ₗ[(ZMod 2)] (Bits (Fin r) →ₗ[(ZMod 2)] (ZMod 2))) :
    ∃ D : Matrix (Fin r) E ℤ, ∀ x : dual U, ∀ t, b x t = t ⬝ᵥ (D.map (Int.castRingHom (ZMod 2)) *ᵥ x.val) := by
  obtain ⟨b',eq⟩ := b.exists_extend
  let g : Bits E →ₗ[(ZMod 2)] Bits (Fin r) :=
    LinearMap.pi fun i ↦ (LinearMap.applyₗ (Pi.single i 1 : Bits (Fin r))).comp b'
  let M := LinearMap.toMatrix' g
  let D := Matrix.of fun i ↦ digits (M i)
  have he : D.map (Int.castRingHom (ZMod 2)) = M := by ext i j; exact cast_digits _ _
  refine ⟨D,fun x t ↦ ?_⟩
  rw [he,LinearMap.toMatrix'_mulVec]
  have sum : t = ∑ i, t i • (Pi.single i 1 : Bits (Fin r)) := by
    ext j
    simp [Finset.sum_apply,Pi.single_apply]
  have eval : b' x.val = b x := DFunLike.congr_fun eq x
  rw [← eval]
  conv => lhs; rw [sum]
  rw [map_sum]
  exact Finset.sum_congr rfl fun i _ ↦ map_smul _ _ _

end Form

theorem Link.extension : Link.Extension := by
  intro E _ r A U a
  constructor
  · intro reg
    obtain ⟨_,B,b,zero⟩ := exists_optimal U
    rw [tau_eq_zero_iff.mpr reg,maxLength_eq_zero_iff] at zero
    obtain ⟨P,D,rfl⟩ := Form.comparison a b
    refine ⟨(dotProductBilin (ZMod 2) (ZMod 2)).comp ((D.map (Int.castRingHom (ZMod 2))).mulVecLin.comp (dual U).subtype),?_⟩
    intro x t hd
    have hx : x.val ∈ dual (Binary.rowSpace B) := by rw [b.2]; exact x.property
    obtain ⟨e,h⟩ := Form.comparePair P D hx t
    rw [e] at hd
    rw [h,zero _ hx _ hd,zero_add,dotProduct_comm]
    rfl
  rintro ⟨b,h⟩
  obtain ⟨D,form⟩ := Form.represent b
  have a' : Triangular.Lifts (A + (2 : ℤ) • D) U := by
    rw [Triangular.Lifts,Binary.rowSpace,Form.sameReduction]
    exact a
  apply a'.regular_of_zero
  rw [maxLength_eq_zero_iff,a'.2]
  intro x hx t hd
  rw [Triangular.cocycle,Form.sameReduction] at hd
  rw [Form.shift D (show x ∈ dual (Binary.rowSpace A) by rw [a.2]; exact hx),
    h ⟨x,hx⟩ t hd,form]
  exact (by decide : ∀ a : ZMod 2, a+a=0) _

end GroupOptimization.GeneralDeltaIP.Astra.Regular
