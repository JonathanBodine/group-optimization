import GeneralDeltaIP.Triangular.Restriction

/-!
# Choosing parameter lifts with a vanishing test

A minor basis can be lifted row by row. When the active pair is available,
lift each row in the kernel of its cycle test. Every linear combination
then lies in the same kernel. This builds the correction of 2adcffdd0703a29d
directly into the choice of lifted parameters.
-/

set_option autoImplicit false

namespace GroupOptimization.GeneralDeltaIP.Triangular

open Matrix Submodule Binary

variable {ι κ : Type} {r : ℕ} {A : Matrix (Fin r) ι ℤ} {H : Matrix ι κ ℤ}
  {V : Submodule (ZMod 2) (κ → ZMod 2)} {C : Set ι} {f : κ → ι}

/-- Each minor cocycle admits a lift annihilated by the test `q`. -/
def Vanishing (A : Matrix (Fin r) ι ℤ) (C : Set ι) (f : κ → ι)
    (V : Submodule (ZMod 2) (κ → ZMod 2)) (q : Fin r → ZMod 2) : Prop :=
  ∀ y ∈ V, ∃ t, Pinned A C t ∧ cocycle A t ∘ f = y ∧ t ⬝ᵥ q = 0

theorem Restriction.vanishing_zero (h : Restriction A C f V) :
    Vanishing A C f V 0 := by
  intro y hy
  obtain ⟨t, ht, he⟩ := (h y).mp hy
  exact ⟨t, ht, he, dotProduct_zero _⟩

theorem Restriction.vanishing_of_active (h : Restriction A C f V)
    {t₀ q : Fin r → ZMod 2} (hp : Pinned A C t₀) (hz : cocycle A t₀ ∘ f = 0)
    (ha : t₀ ⬝ᵥ q ≠ 0) : Vanishing A C f V q := by
  intro y hy
  obtain ⟨t, ht, he⟩ := (h y).mp hy
  by_cases hq : t ⬝ᵥ q = 0
  · exact ⟨t, ht, he, hq⟩
  have heq : t ⬝ᵥ q = t₀ ⬝ᵥ q :=
    (by decide : ∀ a b : ZMod 2, a ≠ 0 → b ≠ 0 → a = b) _ _ hq ha
  have hc : cocycle A (t - t₀) = cocycle A t - cocycle A t₀ := sub_vecMul _ _ _
  refine ⟨t - t₀, ?_, ?_, by rw [sub_dotProduct, heq, sub_self]⟩
  · intro e hC
    rw [hc, Pi.sub_apply, ht e hC, hp e hC, sub_self]
  · funext j
    rw [hc, Function.comp_apply, Pi.sub_apply]
    have hz' : cocycle A t₀ (f j) = 0 := congrFun hz j
    rw [hz', sub_zero]
    exact congrFun he j

variable [Fintype ι] [Fintype κ]

/-- Choose an integral matrix of lifted parameters. Each parameter upstairs
is pinned and annihilates the same test. -/
theorem CycleMap.exists_parameters (h : CycleMap A C f V H) {q : Fin r → ZMod 2}
    (hv : Vanishing A C f V q) :
    ∃ (s : ℕ) (P : Matrix (Fin s) (Fin r) ℤ), Lifts (P * A * H) V ∧
      ∀ t : Fin s → ZMod 2, Pinned A C (t ᵥ* P.map (Int.castRingHom (ZMod 2))) ∧
        (t ᵥ* P.map (Int.castRingHom (ZMod 2))) ⬝ᵥ q = 0 := by
  obtain ⟨s, B, hB⟩ := exists_lift V
  let M := B.map (Int.castRingHom (ZMod 2))
  have hm (i : Fin s) : M.row i ∈ V := by
    rw [← hB.2]
    exact subset_span ⟨i, rfl⟩
  choose p hp he hq using fun i => hv _ (hm i)
  let P := Matrix.of fun i => digits (p i)
  have hP : P.map (Int.castRingHom (ZMod 2)) = Matrix.of p := by
    ext i j
    exact cast_digits _ _
  have hM : (P * A * H).map (Int.castRingHom (ZMod 2)) = M := by
    rw [Matrix.map_mul, Matrix.map_mul, hP]
    ext i j
    exact congrFun ((h.read _ (hp i)).trans (he i)) j
  refine ⟨s, P, ?_, ?_⟩
  · rw [Lifts, Binary.rowSpace, hM]
    exact hB
  · intro t
    rw [hP]
    constructor
    · intro e hC
      rw [cocycle, vecMul_vecMul]
      have hz : ((Matrix.of p) * A.map (Int.castRingHom (ZMod 2))).col e = 0 :=
        funext fun i => hp i _ hC
      exact (congrArg (dotProduct t) hz).trans (dotProduct_zero _)
    · have hz : Matrix.of p *ᵥ q = 0 := funext hq
      rw [← dotProduct_mulVec, hz, dotProduct_zero]

end GroupOptimization.GeneralDeltaIP.Triangular
