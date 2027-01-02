import TrimodularIP.Negative.Theorem
import TrimodularIP.Sites.Orthogonal
import TrimodularIP.Sites.Dual

/-!
# Corollary 10.2. Rounding prices at a new vertex

The position space can already have coordinates fixed to zero. A test
displacement need only be nonnegative on the old zero rows. In particular
it need not be tangent at the new vertex.
-/

noncomputable section

namespace GroupOptimization.TrimodularIP.Positive

open Circuits Matrix Sites Representatives Marked Negative Finset Function
open scoped Classical


variable {ι τ : Type} [Fintype ι] {V : Submodule ℝ (ι → ℝ)}
  {O : Set ι} {β v : ι → ℝ} {f : (ι → ℝ) →ₗ[ℝ] ℝ}

/-- Integral on the tight lattice of the current linear subspace. -/
def LatticeForm (V : Submodule ℝ (ι → ℝ)) (f : (ι → ℝ) →ₗ[ℝ] ℝ) : Prop :=
  ∀ q : ι → ℤ, realVec q ∈ V → ∃ z : ℤ, f (realVec q) = z

theorem row_of_form (f : (ι → ℝ) →ₗ[ℝ] ℝ) : ∃ a, ∀ x, a ⬝ᵥ x = f x := by
  let a := fun i ↦ f (Pi.single i 1)
  have he : row a = f := by
    apply (Pi.basisFun ℝ ι).ext
    intro i
    rw [Pi.basisFun_apply]
    exact dotProduct_single_one a _
  exact ⟨a,fun x ↦ LinearMap.congr_fun he x⟩

/-- Sign-constrained rounding weighted only on the negative coordinates.
Old price coefficients vanish off O, so all deleted positions lie in O. -/
theorem deletion (hv : UnitSpace V) (hf : LatticeForm V f)
    (hb : 0 ≤ β) (ho : support β ⊆ O) (hn : ∀ i ∈ O, 0 ≤ v i)
    (h : Price V (f + row β)) :
    ∃ S : Finset ι, (S : Set ι) ⊆ O ∧
      (∀ y ∈ V, 0 ≤ y → (∀ i ∈ S, y i = 0) → 0 ≤ f y) ∧
      (∑ i ∈ S, v i) ≤ β ⬝ᵥ v := by
  obtain ⟨a,ha,he⟩ := nonneg_dual _ h
  let r := a - β
  have hr (x) (hx : x ∈ V) : r ⬝ᵥ x = f x := by
    rw [sub_dotProduct,he _ hx,LinearMap.add_apply]
    exact add_sub_cancel_right _ _
  have hi : IntegralOn V r := fun q hq ↦ by rw [hr _ hq]; exact hf _ hq
  obtain ⟨k,_,hk,_⟩ := integralSignedMinimum hv hi (x := 0) le_rfl
  let N := univ.filter fun i ↦ r i < 0
  have hN (i) (hi : i ∈ N) : i ∈ O := by
    apply ho
    have hneg : a i - β i < 0 := (mem_filter.mp hi).2
    have hpos : 0 ≤ a i := ha i
    exact show β i ≠ 0 by linarith
  let cost : (ι → ℝ) →ₗ[ℝ] ℝ := ∑ i ∈ N, v i • LinearMap.proj i
  obtain ⟨b,hb',hbox,hcost⟩ := round_row hv.dual (b := k) (y := r)
    (fun x hx ↦ (hk x hx).symm) cost
  let S := univ.filter fun i ↦ b i < 0
  have hneg (i) (hi : i ∈ S) : i ∈ N := by
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    by_contra! h'
    exact (not_lt.mpr ((Int.floor_nonneg.mpr h').trans (hbox i).1)) (mem_filter.mp hi).2
  refine ⟨S,fun i hi ↦ hN i (hneg i hi),?_,?_⟩
  · intro y hy hp hz
    rw [← hr _ hy, ← hk _ hy, ← hb' _ hy]
    apply sum_nonneg
    intro i _
    by_cases hbi : b i < 0
    · rw [hz i (mem_filter.mpr ⟨mem_univ _,hbi⟩),mul_zero]
    exact mul_nonneg (by rw [realVec_apply]; exact_mod_cast le_of_not_gt hbi) (hp i)
  · have heval (x) : cost x = ∑ i ∈ N, v i * x i := by
      simp [cost,LinearMap.sum_apply]
    rw [heval,heval] at hcost
    have haux : (∑ i ∈ S, v i) ≤ -(∑ i ∈ N, v i * realVec b i) := by
      rw [← Finset.sum_neg_distrib]
      have hS : S = N.filter (fun i ↦ b i < 0) := by
        ext i
        constructor
        · exact fun hi ↦ mem_filter.mpr ⟨hneg i hi,(mem_filter.mp hi).2⟩
        exact fun hi ↦ mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hi).2⟩
      rw [hS,sum_filter]
      apply sum_le_sum
      intro i hi
      have hvi := hn i (hN i hi)
      have hr' : r i < 0 := (mem_filter.mp hi).2
      have hb0 := (hbox i).2.trans (Int.ceil_nonpos.mpr hr'.le)
      rw [← mul_neg,realVec_apply]
      split
      · exact le_mul_of_one_le_right hvi (by exact_mod_cast (show 1 ≤ -b i by omega))
      exact mul_nonneg hvi (by exact_mod_cast (show 0 ≤ -b i by omega))
    apply haux.trans
    apply le_trans (neg_le_neg hcost)
    rw [← sum_neg_distrib]
    apply le_trans _ (sum_le_sum_of_subset_of_nonneg (f := fun i ↦ β i * v i)
      (subset_univ N) ?_)
    · apply sum_le_sum
      intro i hi
      rw [← mul_neg,mul_comm (β i)]
      apply mul_le_mul_of_nonneg_left _ (hn i (hN i hi))
      change -(a i - β i) ≤ β i
      linarith [show 0 ≤ a i from ha i]
    intro i _ _
    by_cases hi : β i = 0
    · simp [hi]
    exact mul_nonneg (hb i) (hn i (ho hi))

/-- Nonnegative rows supported on the old zero coordinates. -/
def Old (O : Set ι) (a : ι → ℝ) : Prop := 0 ≤ a ∧ support a ⊆ O

omit [Fintype ι] in
theorem Old.add {a b : ι → ℝ} (ha : Old O a) (hb : Old O b) : Old O (a+b) := by
  refine ⟨add_nonneg ha.1 hb.1,fun i hi ↦ ?_⟩
  by_contra hn
  have h1 : a i = 0 := by by_contra h; exact hn (ha.2 h)
  have h2 : b i = 0 := by by_contra h; exact hn (hb.2 h)
  exact hi (by simp [h1,h2])

omit [Fintype ι] in
theorem Old.scale {a : ι → ℝ} (ha : Old O a) {t : ℝ} (ht : 0 ≤ t) : Old O (t • a) :=
  ⟨smul_nonneg ht ha.1,fun i hi ↦ ha.2 (show a i ≠ 0 from fun h ↦ hi (by simp [h]))⟩

theorem Old.price {a : ι → ℝ} (ha : Old O a) (x : ι → ℝ) (hn : ∀ i ∈ O, 0 ≤ x i) :
    0 ≤ a ⬝ᵥ x := by
  apply sum_nonneg
  intro i _
  by_cases hi : a i = 0
  · simp [hi]
  exact mul_nonneg (ha.1 i) (hn i (ha.2 hi))

/-- A listed term survives exactly when all deleted positions vanish. -/
def survives (S : Finset ι) (x : ι → ℝ) : Prop := ∀ i ∈ S, x i = 0

variable [Fintype τ] {w : τ → ℝ} {r : τ → ι → ℝ}

omit [Fintype ι] in
theorem retain (hw : 0 ≤ w)
    (hr : ∀ j, 0 < w j → ∀ i ∈ O, r j i = 0 ∨ 1 ≤ r j i)
    {S : Finset ι} (hs : (S : Set ι) ⊆ O) :
    ∑ j, w j ≤ (∑ j, if survives S (r j) then w j else 0) +
      ∑ i ∈ S, (∑ j, w j • r j) i := by
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  rw [sum_comm (s := S),← sum_add_distrib]
  apply sum_le_sum
  intro j _
  rcases (show 0 ≤ w j from hw j).eq_or_lt with hz|hz
  · simp [← hz]
  have hn (i) (hi : i ∈ S) : 0 ≤ w j * r j i :=
    mul_nonneg hz.le (by rcases hr j hz i (hs hi) with h|h <;> linarith)
  split
  · exact le_add_of_nonneg_right (sum_nonneg hn)
  next ht =>
    unfold survives at ht
    push Not at ht
    obtain ⟨i,hi,hne⟩ := ht
    rw [zero_add]
    exact (le_mul_of_one_le_right hz.le ((hr j hz i (hs hi)).resolve_left hne)).trans
      (single_le_sum hn hi)

/-- Corollary 10.2 (lem:tangent), finite quantitative version. The
loss budget B may be smaller than two in a local application. -/
theorem tangent (hv : UnitSpace V) (hf : LatticeForm V f)
    {s ℓ : ι → ℝ} (hs : Old O s) (hl : Old O ℓ) {C ε B : ℝ}
    (hC : 0 ≤ C) (hε : ε ≤ 1)
    (h : ∀ x ∈ V, 0 ≤ x → -(1-ε) * (s ⬝ᵥ x) ≤ f x + C * (ℓ ⬝ᵥ x))
    (hw : 0 ≤ w) (hr : ∀ j, 0 < w j → ∀ i ∈ O, r j i = 0 ∨ 1 ≤ r j i)
    (hsr : ∀ j, 0 < w j → s ⬝ᵥ r j = 1)
    (hcost : ∑ j, w j * (ℓ ⬝ᵥ r j) ≤ B) :
    ∃ S : Finset ι, (S : Set ι) ⊆ O ∧
      (∀ y ∈ V, 0 ≤ y → survives S y → 0 ≤ f y) ∧
      ε * (∑ j, w j) - C * B ≤ ∑ j, if survives S (r j) then w j else 0 := by
  let v := ∑ j, w j • r j
  have hn (i) (hi : i ∈ O) : 0 ≤ v i := by
    simp only [v,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
    apply sum_nonneg
    intro j _
    rcases (show 0 ≤ w j from hw j).eq_or_lt with hz|hz
    · simp [← hz]
    exact mul_nonneg hz.le (by rcases hr j hz i hi with h|h <;> linarith)
  let β := (1-ε) • s + C • ℓ
  have hb : Old O β := (hs.scale (sub_nonneg.mpr hε)).add (hl.scale hC)
  have he (y) : β ⬝ᵥ y = (1-ε) * (s ⬝ᵥ y) + C * (ℓ ⬝ᵥ y) := by
    rw [add_dotProduct,smul_dotProduct,smul_dotProduct]; rfl
  have hprice : Price V (f + row β) := by
    intro y hy hp
    change 0 ≤ f y + β ⬝ᵥ y
    rw [he]
    linarith [h y hy hp]
  obtain ⟨S,hS,hf',hdel⟩ := deletion hv hf hb.1 hb.2 hn hprice
  refine ⟨S,hS,hf',?_⟩
  have hret : ∑ j, w j ≤ (∑ j, if survives S (r j) then w j else 0) + ∑ i ∈ S, v i :=
    retain hw hr hS
  have hsum : s ⬝ᵥ v = ∑ j, w j := by
    rw [dotProduct_sum]
    apply sum_congr rfl
    intro j _
    rw [dotProduct_smul,smul_eq_mul]
    rcases (show 0 ≤ w j from hw j).eq_or_lt with hz|hz
    · simp [← hz]
    rw [hsr j hz,mul_one]
  have hbudget : ℓ ⬝ᵥ v ≤ B := by
    simpa only [v,dotProduct_sum,dotProduct_smul,smul_eq_mul] using hcost
  rw [he, hsum] at hdel
  linarith [mul_le_mul_of_nonneg_left hbudget hC]

end GroupOptimization.TrimodularIP.Positive
