import GeneralDeltaIP.AstraWalks.Series

/-! # Identifying the constant field and specializing invariant functions -/

noncomputable section
namespace GroupOptimization.GeneralDeltaIP.AstraWalks.Rational
open MvPolynomial Finset
open scoped Classical

variable {I K : Type} [Field K] {M : Set I}
variable {d : Diff I K} {p q : Poly I K} {f : Rat I K}

def killed (d : Diff I K) (i : I) : IntermediateField K (Rat I K) where
  carrier := {f | d i f = 0}
  zero_mem' := map_zero _
  one_mem' := Derivation.map_one_eq_zero _
  add_mem' := by
    intro x y a b
    change d i (x+y) = 0
    rw [map_add,show d i x = 0 from a,show d i y = 0 from b,add_zero]
  mul_mem' := by
    intro x y a b
    change d i (x*y) = 0
    rw [Derivation.leibniz,show d i x = 0 from a,show d i y = 0 from b]
    simp
  algebraMap_mem' := by intro a; change d i (algebraMap K _ a) = 0; simp
  inv_mem' := by
    intro x a
    change d i x⁻¹ = 0
    by_cases h : x = 0
    · simp [h]
    have e := congrArg (d i) (mul_inv_cancel₀ h)
    rw [Derivation.leibniz] at e
    simpa [show d i x = 0 from a,h] using e

theorem independent_of_other (hd : Partial d) (h : f ∈ other K M) (i) (m : i ∈ M) :
    d i f = 0 := by
  have l : other K M ≤ killed d i := by
    refine IntermediateField.adjoin_le_iff.mpr ?_
    rintro _ ⟨j,n,rfl⟩
    change d i (liftP (X j)) = 0
    rw [hd,pderiv_X_of_ne (show j ≠ i from fun e ↦ n (e ▸ m)),map_zero]
  exact l h

variable [CharZero K]

theorem specializes (hd : Partial d) (h : ∀ i ∈ M, d i f = 0) :
    ∃ u : f ∈ localRing K M,
      ((MvPowerSeries.constantCoeff (series K M ⟨f,u⟩) : other K M) : Rat I K) = f := by
  obtain ⟨p,q,n,e,v⟩ := reduce hd h
  have x := fixed (p := p) (M := M) (fun i m ↦ (v i m).1)
  have y := fixed (p := q) (M := M) (fun i m ↦ (v i m).2)
  have a : valid M f p q := by
    refine ⟨?_,e⟩
    intro z
    exact nz n (by rw [← y,z]; rfl)
  let u : f ∈ localRing K M := ⟨p,q,a⟩
  refine ⟨u,mul_right_cancel₀ (nz n) ?_⟩
  have k := congrArg (MvPowerSeries.constantCoeff) (law (x := ⟨f,u⟩) a)
  rw [map_mul,coeff0,coeff0] at k
  rw [e,← y,← x]
  exact congrArg Subtype.val k

theorem independent (hd : Partial d) :
    (∀ i ∈ M, d i f = 0) ↔ f ∈ other K M := by
  refine ⟨fun h ↦ ?_,independent_of_other hd⟩
  obtain ⟨u,e⟩ := specializes hd h
  rw [← e]
  exact Subtype.property _

theorem base (hd : Partial d) (h : ∀ i, d i f = 0) : ∃ c : K, algebraMap K (Rat I K) c = f := by
  have a := (independent (M := Set.univ) hd).mp fun i _ ↦ h i
  have l : other K (Set.univ : Set I) ≤ ⊥ := by
    refine IntermediateField.adjoin_le_iff.mpr ?_
    simp
  exact IntermediateField.mem_bot.mp (l a)

end GroupOptimization.GeneralDeltaIP.AstraWalks.Rational
