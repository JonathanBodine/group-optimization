import GeneralDeltaIP.Triangular.Parameters

/-! # Transporting triangular lists from a coordinate minor -/

set_option autoImplicit false

namespace GroupOptimization.GeneralDeltaIP.Triangular

open Matrix Binary

variable {ι κ : Type} [Fintype ι] [Fintype κ] {r s k : ℕ}
  {A : Matrix (Fin r) ι ℤ} {H : Matrix ι κ ℤ} {P : Matrix (Fin s) (Fin r) ℤ}
  {V : Submodule (ZMod 2) (κ → ZMod 2)} {C : Set ι} {f : κ → ι}

private theorem CycleMap.vanish (h : CycleMap A C f V H) {x : κ → ZMod 2}
    {t : Fin r → ZMod 2} (hp : Pinned A C t) (hd : Apart x (cocycle A t ∘ f)) :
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
private theorem cast_product (H : Matrix ι κ ℤ) (x : κ → ZMod 2) (e : ι) :
    (((H *ᵥ digits x) e : ℤ) : ZMod 2) =
      (H.map (Int.castRingHom (ZMod 2)) *ᵥ x) e := by
  simp [mulVec, dotProduct]

theorem CycleMap.transfer (h : CycleMap A C f V H) (hl : Lifts (P * A * H) V)
    {x : κ → ZMod 2} (hx : x ∈ dual V) {t : Fin s → ZMod 2}
    (hp : Pinned A C (t ᵥ* P.map (Int.castRingHom (ZMod 2))))
    (hd : Apart x (cocycle (P * A * H) t)) :
    let u := t ᵥ* P.map (Int.castRingHom (ZMod 2))
    let y := H.map (Int.castRingHom (ZMod 2)) *ᵥ x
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
  have hy : y ∈ dual (Binary.rowSpace A) := h.cycle x hx
  have he (i : Fin r) : (2 : ℤ) ∣ (A *ᵥ H *ᵥ digits x) i := by
    have he' : (((A *ᵥ H *ᵥ digits x) i : ℤ) : ZMod 2) = 0 := by
      have hcast : (Int.castRingHom (ZMod 2)) ∘ (H *ᵥ digits x) = y :=
        funext (cast_product H x)
      change (Int.castRingHom (ZMod 2)) _ = 0
      rw [RingHom.map_mulVec, hcast]
      exact congrFun (cycle_iff.mp hy) i
    simpa using (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp he'
  choose w hw using he
  have hw' : (2 : ℤ) • w = A *ᵥ H *ᵥ digits x := (funext hw).symm
  have hc : x ∈ dual (Binary.rowSpace (P * A * H)) := by rw [hl.2]; exact hx
  have hhalf : halfCycle (P * A * H) x = P *ᵥ w := by
    have h2 : (2 : ℤ) • halfCycle (P * A * H) x = (2 : ℤ) • P *ᵥ w := by
      rw [twice_halfCycle hc, ← mulVec_smul, hw', mulVec_mulVec, mulVec_mulVec]
    exact funext fun i => mul_left_cancel₀ (by decide : (2 : ℤ) ≠ 0) (congrFun h2 i)
  rw [pairing_eq_of_twice hy hd' (cast_product H x) hv hw', pairing, hhalf]
  unfold u
  rw [← dotProduct_mulVec]
  congr 1
  ext i
  simp [mulVec, dotProduct]

/-- Lift a longest list from a suitable basis of the minor. Its length is
at least the minimum for the minor. Every cycle is supported in the pinned
or retained labels, and every parameter satisfies the given linear test. -/
theorem Restriction.lift_list (h : Restriction A C f V) {q : Fin r → ZMod 2}
    (hv : Vanishing A C f V q) :
    ∃ (k : ℕ) (x : Fin k → ι → ZMod 2) (t : Fin k → Fin r → ZMod 2),
      tau V ≤ k ∧ IsList A x t ∧
      (∀ i e, e ∉ C → e ∉ Set.range f → x i e = 0) ∧
      (∀ i, Pinned A C (t i) ∧ t i ⬝ᵥ q = 0) := by
  obtain ⟨H, hH⟩ := h.exists_cycleMap
  obtain ⟨s, P, hl, hp⟩ := hH.exists_parameters hv
  obtain ⟨x, t, hlist⟩ := exists_longest (P * A * H)
  let X := fun i => H.map (Int.castRingHom (ZMod 2)) *ᵥ x i
  let T := fun i => t i ᵥ* P.map (Int.castRingHom (ZMod 2))
  have hx (i) : x i ∈ dual V := by rw [← hl.2]; exact hlist.cycle i
  have ht (i j) (hij : i ≤ j) :
      Apart (X i) (cocycle A (T j)) ∧ pairing A (X i) (T j) = pairing (P * A * H) (x i) (t j) :=
    hH.transfer hl (hx i) (hp (t j)).1 (hlist.apart i j hij)
  refine ⟨_, X, T, hl.tau_le, ?_, ?_, fun i => hp (t i)⟩
  · refine ⟨fun i => hH.cycle _ (hx i), fun i j hij => (ht i j hij).1, ?_, ?_⟩
    · intro i
      rw [(ht i i le_rfl).2]
      exact hlist.diagonal i
    · intro i j hij
      rw [(ht i j hij.le).2]
      exact hlist.upper i j hij
  · intro i e he hn
    apply Finset.sum_eq_zero
    intro j _
    simp [hH.support e he j (fun hj => hn ⟨j, hj⟩)]

end GroupOptimization.GeneralDeltaIP.Triangular
