import TrimodularIP.Representatives.Box

/-!
# The LP reduction from the representation theorem to a signed split

Section 4.1 uses the two lower-bound multipliers to align a representative
with the positive and negative supports of the primal optimum.
-/

set_option autoImplicit false
noncomputable section

namespace GroupOptimization.TrimodularIP.Representatives

open Matrix Finset

variable {K ι : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K] [Fintype ι]

open scoped Classical in
/-- The cost of the exterior coordinates, omitting both primal supports. -/
def exteriorCost (b x y z : ι → K) : K :=
  ∑ i, if y i = 0 ∧ z i = 0 then b i * x i else 0

/-- The signed support conditions of Proposition 4.1, excluding the
circuit bound and the exterior budget. -/
structure SignedSplit (V : Submodule K (ι → K)) (h x y z a b : ι → K) : Prop where
  y_mem : y ∈ V
  z_mem : z ∈ V
  y_nonneg : 0 ≤ y
  z_nonneg : 0 ≤ z
  le : y + z ≤ x
  b_nonneg : 0 ≤ b
  dominates : ∀ i, |a i| ≤ b i
  represents : ∀ v ∈ V, a ⬝ᵥ v = h ⬝ᵥ v
  pos : ∀ i, y i ≠ 0 → a i = b i
  neg : ∀ i, z i ≠ 0 → a i = -b i

private def primalRows (V : Submodule K (ι → K)) :
    V × V →ₗ[K] (ι ⊕ ι ⊕ ι → K) :=
  let Y := V.subtype.comp (LinearMap.fst K V V)
  let Z := V.subtype.comp (LinearMap.snd K V V)
  LinearMap.pi fun j ↦ j.elim
    (fun i ↦ (LinearMap.proj i).comp (Y + Z))
    (fun j' ↦ j'.elim (fun i ↦ -((LinearMap.proj i).comp Y))
      (fun i ↦ -((LinearMap.proj i).comp Z)))

private def primalObj (V : Submodule K (ι → K)) (h c : ι → K) :
    V × V →ₗ[K] K :=
  let Y := V.subtype.comp (LinearMap.fst K V V)
  let Z := V.subtype.comp (LinearMap.snd K V V)
  (row h).comp (Y - Z) - (30 : K) • (row c).comp (Y + Z)

/-- The same LP gives the signed decomposition even when the price of
the original point is zero. No division by its cost is needed. -/
theorem signedSplitLP (V : Submodule K (ι → K)) (h c x : ι → K)
    (hx : x ∈ V) (hx' : 0 ≤ x) (hc : 0 ≤ c) :
    ∃ (y z a b : ι → K), SignedSplit V h x y z a b ∧
      (∀ q ∈ V, 0 ≤ q → 30 * (c ⬝ᵥ q) ≤ b ⬝ᵥ q) ∧
      exteriorCost b x y z ≤ 30 * (c ⬝ᵥ x) := by
  classical
  let d := Sum.elim x (Sum.elim (0 : ι → K) (0 : ι → K))
  have ok (v : V × V) (hv : primalRows V v ≤ d) :
      0 ≤ v.1.val ∧ 0 ≤ v.2.val ∧ v.1.val + v.2.val ≤ x :=
    ⟨fun i ↦ neg_nonpos.mp (hv (.inr (.inl i))),
     fun i ↦ neg_nonpos.mp (hv (.inr (.inr i))),
     fun i ↦ hv (.inl i)⟩
  have h0 : primalRows V 0 ≤ d := by
    rw [map_zero]
    rintro (i | i | i)
    · exact hx' i
    · exact le_rfl
    · exact le_rfl
  have bounded (v : V × V) (hv : primalRows V v ≤ d) : primalObj V h c v ≤ cost h x := by
    obtain ⟨hy, hz, hs⟩ := ok v hv
    change h ⬝ᵥ (v.1.val - v.2.val) - 30 * (c ⬝ᵥ (v.1.val + v.2.val)) ≤ _
    have hnonneg : 0 ≤ c ⬝ᵥ (v.1.val + v.2.val) :=
      sum_nonneg fun i _ ↦ mul_nonneg (hc i) (add_nonneg (hy i) (hz i))
    refine (sub_le_self _ (mul_nonneg (by norm_num) hnonneg)).trans (le_cost h ?_ ?_)
    · intro i
      change -x i ≤ v.1.val i - v.2.val i
      have hsum : v.1.val i + v.2.val i ≤ x i := hs i
      have hpos : 0 ≤ v.1.val i := hy i
      linarith
    · intro i
      change v.1.val i - v.2.val i ≤ x i
      have hsum : v.1.val i + v.2.val i ≤ x i := hs i
      have hpos : 0 ≤ v.2.val i := hz i
      linarith
  obtain ⟨v, w, hv, hw, hdual, _, hslack⟩ :=
    finiteLPDuality (primalRows V) d (primalObj V h c) ⟨0, h0⟩ ⟨cost h x, bounded⟩
  let y := v.1.val
  let z := v.2.val
  let l := fun i ↦ w (.inl i)
  let α := fun i ↦ w (.inr (.inl i))
  let β := fun i ↦ w (.inr (.inr i))
  let a := (2:K)⁻¹ • (β - α)
  let b := (2:K)⁻¹ • (α + β)
  have ha (i : ι) : a i = (β i - α i) / 2 := by
    simp [a, div_eq_inv_mul]
  have hb (i : ι) : b i = (α i + β i) / 2 := by
    simp [b, div_eq_inv_mul, mul_add]
  have hα : 0 ≤ α := fun i ↦ hw (.inr (.inl i))
  have hβ : 0 ≤ β := fun i ↦ hw (.inr (.inr i))
  have hl : 0 ≤ l := fun i ↦ hw (.inl i)
  have hb' : 0 ≤ b := by
    intro i
    rw [hb]
    exact div_nonneg (add_nonneg (hα i) (hβ i)) (by norm_num)
  have form (u : V × V) :
      l ⬝ᵥ (u.1.val + u.2.val) - α ⬝ᵥ u.1.val - β ⬝ᵥ u.2.val =
        h ⬝ᵥ (u.1.val - u.2.val) - 30 * (c ⬝ᵥ (u.1.val + u.2.val)) := by
    have hh := hdual u
    rw [dotProduct, Fintype.sum_sum_type, Fintype.sum_sum_type] at hh
    change l ⬝ᵥ (u.1.val + u.2.val) + (α ⬝ᵥ (-u.1.val) + β ⬝ᵥ (-u.2.val)) = _ at hh
    rw [dotProduct_neg, dotProduct_neg] at hh
    rw [sub_eq_add_neg, sub_eq_add_neg, add_assoc]
    exact hh
  have equations (q : ι → K) (hq : q ∈ V) :
      a ⬝ᵥ q = h ⬝ᵥ q ∧ b ⬝ᵥ q = 30 * (c ⬝ᵥ q) + l ⬝ᵥ q := by
    have h₁ : l ⬝ᵥ q - α ⬝ᵥ q = h ⬝ᵥ q - 30 * (c ⬝ᵥ q) := by
      simpa using form (⟨q, hq⟩, 0)
    have h₂ : l ⬝ᵥ q - β ⬝ᵥ q = -(h ⬝ᵥ q) - 30 * (c ⬝ᵥ q) := by
      simpa [dotProduct_neg] using form (0, ⟨q, hq⟩)
    simp only [a, b, smul_dotProduct, smul_eq_mul, sub_dotProduct, add_dotProduct]
    constructor <;> linarith
  obtain ⟨hy, hz, hs⟩ := ok v hv
  refine ⟨y, z, a, b, ⟨v.1.property, v.2.property, hy, hz, hs, hb', ?_,
    fun q hq ↦ (equations q hq).1, ?_, ?_⟩, ?_, ?_⟩
  · intro i
    rw [ha, hb, abs_le]
    have p : 0 ≤ α i := hα i
    have q : 0 ≤ β i := hβ i
    constructor <;> linarith
  · intro i hi
    have he : α i * (0 - -y i) = 0 := hslack (.inr (.inl i))
    have h0' : α i = 0 := (mul_eq_zero.mp he).resolve_right (by simpa using hi)
    rw [ha, hb, h0', sub_zero, zero_add]
  · intro i hi
    have he : β i * (0 - -z i) = 0 := hslack (.inr (.inr i))
    have h0' : β i = 0 := (mul_eq_zero.mp he).resolve_right (by simpa using hi)
    rw [ha, hb, h0', add_zero, zero_sub, neg_div]
  · intro q hq hn
    rw [(equations q hq).2]
    exact le_add_of_nonneg_right (sum_nonneg fun i _ ↦ mul_nonneg (hl i) (hn i))
  · let t := x - (y + z)
    have ht : t ∈ V := V.sub_mem hx (V.add_mem v.1.property v.2.property)
    have hz' : l ⬝ᵥ t = 0 := sum_eq_zero fun i _ ↦ hslack (.inl i)
    have htx : t ≤ x := fun i ↦ sub_le_self _ (add_nonneg (hy i) (hz i))
    calc
      exteriorCost b x y z ≤ b ⬝ᵥ t := by
        unfold exteriorCost
        refine sum_le_sum fun i _ ↦ ?_
        by_cases hi : y i = 0 ∧ z i = 0
        · simp [hi, t]
        · rw [ite_eq_right hi]
          exact mul_nonneg (hb' i) (sub_nonneg.mpr (hs i))
      _ = 30 * (c ⬝ᵥ t) := by rw [(equations t ht).2, hz', add_zero]
      _ ≤ 30 * (c ⬝ᵥ x) :=
        mul_le_mul_of_nonneg_left (dotProduct_le_dotProduct_of_nonneg_left htx hc) (by norm_num)

end GroupOptimization.TrimodularIP.Representatives
