import GeneralDeltaIP.AstraRegular.Residue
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

namespace GroupOptimization.GeneralDeltaIP.Astra.Regular.Link

open Matrix Submodule Binary Module

variable {p : ℕ} [Fact p.Prime] {ι κ : Type} {r : ℕ} {A : Matrix (Fin r) ι ℤ}
  {V : Submodule (ZMod p) (κ → ZMod p)} {C : Set ι} {f : κ → ι}

/-- A parameter whose cocycle vanishes on the pinned labels. -/
def Pinned (A : Matrix (Fin r) ι ℤ) (C : Set ι) (t : Fin r → ZMod p) : Prop :=
  ∀ e ∈ C, cocycle A t e = 0

/-- Project to the indicated coordinates after imposing the zero constraints. -/
def Restriction (A : Matrix (Fin r) ι ℤ) (C : Set ι) (f : κ → ι)
    (V : Submodule (ZMod p) (κ → ZMod p)) : Prop :=
  ∀ y, y ∈ V ↔ ∃ t, Pinned A C t ∧ cocycle A t ∘ f = y

/-- Integer matrix of the coordinate map. -/
def select (f : κ → ι) : Matrix ι κ ℤ := by
  classical
  exact Matrix.of fun i j => if f j = i then 1 else 0

variable [Fintype ι]

theorem vecMul_select (x : ι → ZMod p) (f : κ → ι) :
    x ᵥ* (select f).map (Int.castRingHom (ZMod p)) = x ∘ f := by
  classical
  funext j
  simp [vecMul, dotProduct, select]

variable [Fintype κ]

private theorem Restriction.mem_range [Fintype C] (h : Restriction A C f V)
    {x : κ → ZMod p} (hx : x ∈ dual V) :
    let R := A.map (Int.castRingHom (ZMod p))
    let D := R * (select (Subtype.val : C → ι)).map (Int.castRingHom (ZMod p))
    let J := R * (select f).map (Int.castRingHom (ZMod p))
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
      ((select f - select (Subtype.val : C → ι) * K).map (Int.castRingHom (ZMod p))) *ᵥ x ∈
        dual (space p A) := by
  classical
  let R := A.map (Int.castRingHom (ZMod p))
  let D := R * (select (Subtype.val : C → ι)).map (Int.castRingHom (ZMod p))
  let J := R * (select f).map (Int.castRingHom (ZMod p))
  obtain ⟨pin, hp⟩ := D.mulVecLin.rangeRestrict.exists_rightInverse_of_surjective
    D.mulVecLin.range_rangeRestrict
  obtain ⟨q, hq⟩ := pin.exists_extend
  let N := LinearMap.toMatrix' (q.comp J.mulVecLin)
  let K := Matrix.of fun i => digits (N i)
  have hk : K.map (Int.castRingHom (ZMod p)) = N := by
    ext i j
    exact cast_digits _ _
  refine ⟨K, ?_⟩
  intro x hx
  let y : LinearMap.range D.mulVecLin := ⟨J *ᵥ x, h.mem_range hx⟩
  have he : N *ᵥ x = pin y := by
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
    (V : Submodule (ZMod p) (κ → ZMod p)) (H : Matrix ι κ ℤ) : Prop where
  support : ∀ e ∉ C, ∀ j, f j ≠ e → H e j = 0
  read : ∀ t, Pinned A C t →
    cocycle A t ᵥ* H.map (Int.castRingHom (ZMod p)) = cocycle A t ∘ f
  cycle : ∀ x ∈ dual V, H.map (Int.castRingHom (ZMod p)) *ᵥ x ∈ dual (space p A)

theorem Restriction.exists_cycleMap (h : Restriction A C f V)
    (off : ∀ j, f j ∉ C) :
    ∃ H, CycleMap A C f V H ∧ ∀ j, H (f j) j = 1 := by
  classical
  obtain ⟨K, hK⟩ := h.correction
  refine ⟨_, ⟨?_, ?_, hK⟩, ?_⟩
  · intro e he j hj
    have hz (i : C) : (i.val : ι) ≠ e := fun hi => he (hi ▸ i.property)
    simp [select, Matrix.mul_apply, hj, hz]
  · intro t ht
    have hz : cocycle A t ∘ (Subtype.val : C → ι) = 0 := funext fun i => ht _ i.property
    rw [Matrix.map_sub, Matrix.map_mul, vecMul_sub, ← vecMul_vecMul,
      vecMul_select, vecMul_select, hz, zero_vecMul, sub_zero]
    exact map_sub _

  · intro j
    have hz (i : C) : (i.val : ι) ≠ f j := fun hi => off j (hi ▸ i.property)
    simp [select, Matrix.mul_apply, hz]

theorem exists_lift (U : Submodule (ZMod p) (ι → ZMod p)) :
    ∃ (r : ℕ) (A : Matrix (Fin r) ι ℤ), Lifts A U := by
  let b := finBasis (ZMod p) U
  let A := Matrix.of fun i => digits (b i).val
  have he : (A.map (Int.castRingHom (ZMod p))).row = U.subtype ∘ b := by
    funext i e
    exact cast_digits (b i).val e
  refine ⟨_, A, ?_, ?_⟩
  · rw [he]
    exact b.linearIndependent.map' _ (LinearMap.ker_eq_bot.mpr U.subtype_injective)
  · rw [space, he, Set.range_comp, ← map_span, Basis.span_eq, map_subtype_top]

variable {s : ℕ} {H : Matrix ι κ ℤ} {P : Matrix (Fin s) (Fin r) ℤ}

theorem CycleMap.exists_parameters (h : CycleMap A C f V H) (hv : Restriction A C f V) :
    ∃ (s : ℕ) (P : Matrix (Fin s) (Fin r) ℤ), Lifts (P * A * H) V ∧
      ∀ t : Fin s → ZMod p, Pinned A C (t ᵥ* P.map (Int.castRingHom (ZMod p))) := by
  obtain ⟨s, B, hB⟩ := exists_lift V
  let M := B.map (Int.castRingHom (ZMod p))
  have hm (i : Fin s) : M.row i ∈ V := by
    rw [← hB.2]
    exact subset_span ⟨i, rfl⟩
  choose par hp he using fun i => (hv _).mp (hm i)
  let P := Matrix.of fun i => digits (par i)
  have hP : P.map (Int.castRingHom (ZMod p)) = Matrix.of par := by
    ext i j
    exact cast_digits _ _
  have hM : (P * A * H).map (Int.castRingHom (ZMod p)) = M := by
    rw [Matrix.map_mul, Matrix.map_mul, hP]
    ext i j
    exact congrFun ((h.read _ (hp i)).trans (he i)) j
  refine ⟨s, P, ?_, ?_⟩
  · rw [Lifts, space, hM]
    exact hB
  · intro t
    rw [hP]
    intro e hC
    rw [cocycle, vecMul_vecMul]
    have hz : ((Matrix.of par) * A.map (Int.castRingHom (ZMod p))).col e = 0 :=
      funext fun i => hp i _ hC
    exact (congrArg (dotProduct t) hz).trans (dotProduct_zero _)

private theorem CycleMap.vanish (h : CycleMap A C f V H) {x : κ → ZMod p}
    {t : Fin r → ZMod p} (hp : Pinned A C t) (hd : Apart x (cocycle A t ∘ f)) :
    ∀ e, cocycle A t e ≠ 0 → (H *ᵥ digits x) e = 0 := by
  intro e he
  apply Finset.sum_eq_zero
  intro j _
  by_cases hje : f j = e
  · have hx : x j = 0 := by
      by_contra hn
      exact he (hje ▸ (show cocycle A t (f j) = 0 from hd j hn))
    simp [digits, hx]
  · simp [h.support e (fun hC => he (hp e hC)) j hje]

omit [Fintype ι] in
private theorem cast_product (H : Matrix ι κ ℤ) (x : κ → ZMod p) (e : ι) :
    (((H *ᵥ digits x) e : ℤ) : ZMod p) =
      (H.map (Int.castRingHom (ZMod p)) *ᵥ x) e := by
  simp [mulVec, dotProduct]

theorem CycleMap.transfer (h : CycleMap A C f V H) (hl : Lifts (P * A * H) V)
    {x : κ → ZMod p} (hx : x ∈ dual V) {t : Fin s → ZMod p}
    (hp : Pinned A C (t ᵥ* P.map (Int.castRingHom (ZMod p))))
    (hd : Apart x (cocycle (P * A * H) t)) :
    let u := t ᵥ* P.map (Int.castRingHom (ZMod p))
    let y := H.map (Int.castRingHom (ZMod p)) *ᵥ x
    Apart y (cocycle A u) ∧ pairing A y u = pairing (P * A * H) x t := by
  intro u y
  have hr : cocycle (P * A * H) t = cocycle A u ∘ f := by
    rw [cocycle, Matrix.map_mul, Matrix.map_mul, ← vecMul_vecMul, ← vecMul_vecMul]
    exact h.read u hp
  rw [hr] at hd
  have hv := h.vanish hp hd
  have hd' : Apart y (cocycle A u) := by
    intro e he
    by_contra hn
    exact he ((cast_product H x e).symm.trans (by rw [hv e hn, Int.cast_zero]))
  refine ⟨hd', ?_⟩
  have hy : y ∈ dual (space p A) := h.cycle x hx
  have he (i : Fin r) : (p : ℤ) ∣ (A *ᵥ H *ᵥ digits x) i := by
    have he' : (((A *ᵥ H *ᵥ digits x) i : ℤ) : ZMod p) = 0 := by
      have hcast : (Int.castRingHom (ZMod p)) ∘ (H *ᵥ digits x) = y :=
        funext (cast_product H x)
      change (Int.castRingHom (ZMod p)) _ = 0
      rw [RingHom.map_mulVec, hcast]
      exact congrFun (cycle_iff.mp hy) i
    simpa using (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp he'
  choose w hw using he
  have hw' : (p : ℤ) • w = A *ᵥ H *ᵥ digits x := (funext hw).symm
  have hc : x ∈ dual (space p (P * A * H)) := by rw [hl.2]; exact hx
  have hhalf : quotient (P * A * H) x = P *ᵥ w := by
    have h2 : (p : ℤ) • quotient (P * A * H) x = (p : ℤ) • P *ᵥ w := by
      rw [multiple hc, ← mulVec_smul, hw', mulVec_mulVec, mulVec_mulVec]
    exact funext fun i => mul_left_cancel₀ (by exact_mod_cast (Fact.out : p.Prime).ne_zero : (p : ℤ) ≠ 0) (congrFun h2 i)
  rw [pairing_eq_of_twice hy hd' (cast_product H x) hv hw', pairing, hhalf]
  unfold u
  rw [← dotProduct_mulVec]
  congr 1
  ext i
  simp [mulVec, dotProduct]

end GroupOptimization.GeneralDeltaIP.Astra.Regular.Link
