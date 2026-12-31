import GeneralDeltaIP.Triangular.Length
import GeneralDeltaIP.Binary.Projection

/-!
# Cycles on a restricted coordinate space

Pin a set of labels to zero and pull the remaining coordinates back along
a map. On cycles, extend the pullback transpose by corrections supported
on the pinned labels. A right inverse on the span of the pinned columns
makes this choice linear and independent of the individual cycle.
-/

set_option autoImplicit false

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Triangular

open Matrix Submodule Binary

variable {ι κ : Type} {r : ℕ} {A : Matrix (Fin r) ι ℤ}
  {V : Submodule (ZMod 2) (κ → ZMod 2)} {C : Set ι} {f : κ → ι}

/-- A parameter whose cocycle vanishes on the pinned labels. -/
def Pinned (A : Matrix (Fin r) ι ℤ) (C : Set ι) (t : Fin r → ZMod 2) : Prop :=
  ∀ e ∈ C, cocycle A t e = 0

/-- Project to the indicated coordinates after imposing the zero constraints. -/
def Restriction (A : Matrix (Fin r) ι ℤ) (C : Set ι) (f : κ → ι)
    (V : Submodule (ZMod 2) (κ → ZMod 2)) : Prop :=
  ∀ y, y ∈ V ↔ ∃ t, Pinned A C t ∧ cocycle A t ∘ f = y

/-- Integer matrix of the coordinate map. -/
def select (f : κ → ι) : Matrix ι κ ℤ := by
  classical
  exact Matrix.of fun i j => if f j = i then 1 else 0

variable [Fintype ι]

theorem vecMul_select (x : ι → ZMod 2) (f : κ → ι) :
    x ᵥ* (select f).map (Int.castRingHom (ZMod 2)) = x ∘ f := by
  classical
  funext j
  simp [vecMul, dotProduct, select]

variable [Fintype κ]

private theorem Restriction.mem_range [Fintype C] (h : Restriction A C f V)
    {x : κ → ZMod 2} (hx : x ∈ dual V) :
    let R := A.map (Int.castRingHom (ZMod 2))
    let D := R * (select (Subtype.val : C → ι)).map (Int.castRingHom (ZMod 2))
    let J := R * (select f).map (Int.castRingHom (ZMod 2))
    J *ᵥ x ∈ LinearMap.range D.mulVecLin := by
  intro R D J
  rw [← dual_dual (LinearMap.range _)]
  apply mem_dual.mpr
  intro t ht
  have hp : Pinned A C t := by
    have hz : t ᵥ* D = 0 := by
      funext i
      rw [range_mulVecLin] at ht
      rw [vecMul, dotProduct_comm]
      exact mem_dual.mp ht _ (subset_span ⟨i, rfl⟩)
    unfold D at hz
    rw [← vecMul_vecMul, vecMul_select] at hz
    exact fun e he => congrFun hz ⟨e, he⟩
  unfold J
  rw [dotProduct_mulVec, ← vecMul_vecMul, vecMul_select]
  exact mem_dual.mp hx _ ((h _).mpr ⟨t, hp, rfl⟩)

/-- A correction supported only in the pinned coordinates. -/
theorem Restriction.correction [Fintype C] (h : Restriction A C f V) :
    ∃ K : Matrix C κ ℤ, ∀ x ∈ dual V,
      ((select f - select (Subtype.val : C → ι) * K).map (Int.castRingHom (ZMod 2))) *ᵥ x ∈
        dual (Binary.rowSpace A) := by
  classical
  let R := A.map (Int.castRingHom (ZMod 2))
  let D := R * (select (Subtype.val : C → ι)).map (Int.castRingHom (ZMod 2))
  let J := R * (select f).map (Int.castRingHom (ZMod 2))
  obtain ⟨p, hp⟩ := D.mulVecLin.rangeRestrict.exists_rightInverse_of_surjective
    D.mulVecLin.range_rangeRestrict
  obtain ⟨q, hq⟩ := p.exists_extend
  let N := LinearMap.toMatrix' (q.comp J.mulVecLin)
  let K := Matrix.of fun i => digits (N i)
  have hk : K.map (Int.castRingHom (ZMod 2)) = N := by
    ext i j
    exact cast_digits _ _
  refine ⟨K, ?_⟩
  intro x hx
  let y : LinearMap.range D.mulVecLin := ⟨J *ᵥ x, h.mem_range hx⟩
  have he : N *ᵥ x = p y := by
    unfold N
    rw [LinearMap.toMatrix'_mulVec]
    exact DFunLike.congr_fun hq y
  rw [cycle_iff, Matrix.map_sub, Matrix.map_mul, hk, sub_mulVec, mulVec_sub,
    ← mulVec_mulVec, he, mulVec_mulVec, mulVec_mulVec, sub_eq_zero]
  exact congrArg Subtype.val (DFunLike.congr_fun hp y).symm
  exact map_sub _

/-- Integral columns implementing the extension of cycles, with a prescribed
support pattern and the transpose action on cocycles. -/
structure CycleMap (A : Matrix (Fin r) ι ℤ) (C : Set ι) (f : κ → ι)
    (V : Submodule (ZMod 2) (κ → ZMod 2)) (H : Matrix ι κ ℤ) : Prop where
  support : ∀ e ∉ C, ∀ j, f j ≠ e → H e j = 0
  read : ∀ t, Pinned A C t →
    cocycle A t ᵥ* H.map (Int.castRingHom (ZMod 2)) = cocycle A t ∘ f
  cycle : ∀ x ∈ dual V, H.map (Int.castRingHom (ZMod 2)) *ᵥ x ∈ dual (Binary.rowSpace A)

theorem Restriction.exists_cycleMap (h : Restriction A C f V) :
    ∃ H, CycleMap A C f V H := by
  classical
  obtain ⟨K, hK⟩ := h.correction
  refine ⟨_, ?_, ?_, hK⟩
  · intro e he j hj
    have hz (i : C) : (i.val : ι) ≠ e := fun hi => he (hi ▸ i.property)
    simp [select, Matrix.mul_apply, hj, hz]
  · intro t ht
    have hz : cocycle A t ∘ (Subtype.val : C → ι) = 0 := funext fun i => ht _ i.property
    rw [Matrix.map_sub, Matrix.map_mul, vecMul_sub, ← vecMul_vecMul,
      vecMul_select, vecMul_select, hz, zero_vecMul, sub_zero]
    exact map_sub _

end GroupOptimization.GeneralDeltaIP.Triangular
