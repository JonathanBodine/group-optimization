import GeneralDeltaChallenges.Triangular
import GeneralDeltaIP.Binary.Duality

/-! # Cycles, row parameters and the binary pairing -/

set_option autoImplicit false

namespace GroupOptimization.GeneralDeltaIP.Triangular

open Matrix Submodule

variable {ι : Type} {r : ℕ} {A : Matrix (Fin r) ι ℤ}
  {x y : ι → ZMod 2} {t : Fin r → ZMod 2}

@[simp] theorem digits_zero : digits (0 : ι → ZMod 2) = 0 := by
  funext e
  simp [digits]

@[simp] theorem cast_digits (x : ι → ZMod 2) (e : ι) :
    (digits x e : ZMod 2) = x e := by simp [digits]

theorem mem_rowSpace_iff :
    y ∈ Binary.rowSpace A ↔ ∃ t, cocycle A t = y := by
  simp only [Binary.rowSpace, mem_span_range_iff_exists_fun, cocycle, vecMul_eq_sum]
  rfl

theorem cocycle_mem (A : Matrix (Fin r) ι ℤ) (t : Fin r → ZMod 2) :
    cocycle A t ∈ Binary.rowSpace A :=
  mem_rowSpace_iff.mpr ⟨t, rfl⟩

theorem Lifts.cocycle_injective {U : Submodule (ZMod 2) (ι → ZMod 2)} (h : Lifts A U) :
    Function.Injective (cocycle A) := by
  intro s t he
  have hz : (s - t) ᵥ* A.map (Int.castRingHom (ZMod 2)) = 0 := by
    rw [sub_vecMul, sub_eq_zero]
    exact he
  rw [vecMul_eq_sum] at hz
  exact sub_eq_zero.mp (funext (Fintype.linearIndependent_iff.mp h.1 (s - t) hz))

variable [Fintype ι]

theorem cycle_iff :
    x ∈ Binary.dual (Binary.rowSpace A) ↔ A.map (Int.castRingHom (ZMod 2)) *ᵥ x = 0 := by
  constructor
  · intro h
    exact funext fun i => Binary.mem_dual.mp h _ (subset_span ⟨i, rfl⟩)
  · intro h
    apply Binary.mem_dual.mpr
    intro y hy
    obtain ⟨t, rfl⟩ := mem_rowSpace_iff.mp hy
    rw [cocycle, ← dotProduct_mulVec, h, dotProduct_zero]

theorem twice_halfCycle (hx : x ∈ Binary.dual (Binary.rowSpace A)) :
    (2 : ℤ) • halfCycle A x = A *ᵥ digits x := by
  funext i
  apply Int.mul_ediv_cancel'
  have hi : (((A *ᵥ digits x) i : ℤ) : ZMod 2) = 0 := by
    simpa [mulVec, dotProduct] using congrFun (cycle_iff.mp hx) i
  simpa using (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp hi

theorem pairing_add_right (A : Matrix (Fin r) ι ℤ) (x : ι → ZMod 2)
    (s t : Fin r → ZMod 2) :
    pairing A x (s + t) = pairing A x s + pairing A x t := by
  simp only [pairing, add_dotProduct]

theorem pairing_eq_lift (A : Matrix (Fin r) ι ℤ) (x : ι → ZMod 2)
    {u : Fin r → ℤ} (hu : ∀ i, (u i : ZMod 2) = t i) :
    pairing A x t = ((u ⬝ᵥ halfCycle A x : ℤ) : ZMod 2) := by
  simp [pairing, dotProduct, hu]

/-- Any integral cycle representative can be used if it is supported where
the cocycle vanishes. In particular this includes lifts supported on the
cycle itself, as well as sums of lifts in a disjoint rectangle. -/
theorem pairing_eq_of_twice (hx : x ∈ Binary.dual (Binary.rowSpace A))
    (hd : Apart x (cocycle A t)) {u : ι → ℤ} (hu : ∀ e, (u e : ZMod 2) = x e)
    (hs : ∀ e, cocycle A t e ≠ 0 → u e = 0) {w : Fin r → ℤ}
    (hw : (2 : ℤ) • w = A *ᵥ u) :
    pairing A x t = t ⬝ᵥ (fun i => (w i : ZMod 2)) := by
  have he (e : ι) : (2 : ℤ) ∣ u e - digits x e := by
    have hz : ((u e - digits x e : ℤ) : ZMod 2) = 0 := by simp [hu]
    simpa using (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp hz
  choose z hz using he
  have hz' : u - digits x = (2 : ℤ) • z := funext hz
  have eq : w - halfCycle A x = A *ᵥ z := by
    have h2 : (2 : ℤ) • (w - halfCycle A x) = (2 : ℤ) • A *ᵥ z := by
      rw [smul_sub, hw, twice_halfCycle hx, ← mulVec_sub, hz', mulVec_smul]
    exact funext fun i => mul_left_cancel₀ (by decide : (2 : ℤ) ≠ 0) (congrFun h2 i)
  have hm : (fun i => (w i : ZMod 2)) - (fun i => (halfCycle A x i : ZMod 2)) =
      A.map (Int.castRingHom (ZMod 2)) *ᵥ (fun e => (z e : ZMod 2)) := by
    funext i
    simpa [mulVec, dotProduct] using congrArg (Int.cast : ℤ → ZMod 2) (congrFun eq i)
  symm
  rw [pairing, ← sub_eq_zero, ← dotProduct_sub, hm, dotProduct_mulVec]
  change cocycle A t ⬝ᵥ _ = 0
  apply Finset.sum_eq_zero
  intro e _
  by_cases hy : cocycle A t e = 0
  · simp [hy]
  · have hx0 := not_ne_iff.mp (fun he => hy (hd e he))
    have hze := hz e
    rw [hs e hy, digits, hx0] at hze
    simp at hze
    simp [hze]

theorem pairing_add_left (hx : x ∈ Binary.dual (Binary.rowSpace A))
    (hy : y ∈ Binary.dual (Binary.rowSpace A))
    (hdx : Apart x (cocycle A t)) (hdy : Apart y (cocycle A t)) :
    pairing A (x + y) t = pairing A x t + pairing A y t := by
  have hs (e : ι) (he : cocycle A t e ≠ 0) : x e = 0 ∧ y e = 0 :=
    ⟨not_ne_iff.mp (fun h => he (hdx e h)), not_ne_iff.mp (fun h => he (hdy e h))⟩
  have hd : Apart (x + y) (cocycle A t) := by
    intro e he
    by_contra hc
    exact he (by simp [(hs e hc).1, (hs e hc).2])
  rw [pairing_eq_of_twice (u := digits x + digits y) (w := halfCycle A x + halfCycle A y)
      (Submodule.add_mem _ hx hy) hd (by intro e; simp)
      (by intro e he; simp [digits, (hs e he).1, (hs e he).2])
      (by rw [smul_add, twice_halfCycle hx, twice_halfCycle hy, mulVec_add])]
  simp [pairing, dotProduct, mul_add, Finset.sum_add_distrib]

/-- The original integral formula, allowing arbitrary lifts of the parameter
and arbitrary support-preserving lifts of the cycle. -/
theorem pairing_eq_div_two (hx : x ∈ Binary.dual (Binary.rowSpace A))
    (hd : Apart x (cocycle A t)) {u : ι → ℤ} {b : Fin r → ℤ}
    (hu : ∀ e, (u e : ZMod 2) = x e) (hs : ∀ e, x e = 0 → u e = 0)
    (hb : ∀ i, (b i : ZMod 2) = t i) :
    pairing A x t = (((b ⬝ᵥ A *ᵥ u) / 2 : ℤ) : ZMod 2) := by
  have he (i : Fin r) : (2 : ℤ) ∣ (A *ᵥ u) i := by
    have hi : (((A *ᵥ u) i : ℤ) : ZMod 2) = 0 := by
      simpa [mulVec, dotProduct, hu] using congrFun (cycle_iff.mp hx) i
    simpa using (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp hi
  choose w hw using he
  have hw' : (2 : ℤ) • w = A *ᵥ u := (funext hw).symm
  rw [pairing_eq_of_twice hx hd hu
      (fun e h => hs e (not_ne_iff.mp (fun he => h (hd e he)))) hw',
    ← hw', dotProduct_smul, smul_eq_mul, Int.mul_ediv_cancel_left _ (by decide)]
  simp [dotProduct, hb]

end GroupOptimization.GeneralDeltaIP.Triangular
