import TrimodularIP.Representatives.Components
import TrimodularIP.Representatives.Cancellation
import TrimodularIP.Representatives.Switch

/-! # Cheap blocks and balance, Lemma 4.6, Step 1

We allow a price nonnegative on the positive cone. A positive circuit in
the union is bounded by the sum of the blocks. Positive generation then
gives neutrality on the full lattice without doubling the price.
-/

set_option autoImplicit false
noncomputable section

namespace GroupOptimization.TrimodularIP.Representatives

open Matrix Finset Function Circuits Sites
open scoped Classical

variable {ι κ : Type} [Fintype ι] [Fintype κ] {V : Submodule ℝ (ι → ℝ)}
  {F : κ → ι → ℤ} {a b d : κ} {i j : ι} {h q r : ι → ℤ} {p : ℕ}
  {B D : Set ι} {A : Finset (ι → ℤ)} {c : (ι → ℝ) →ₗ[ℝ] ℝ} {δ β : ℝ}

/-- Each nonzero component of the ordinary restriction is working. -/
def Working (V : Submodule ℝ (ι → ℝ)) (p : ℕ) (h : ι → ℤ) : Prop :=
  ∀ i, (∃ x ∈ V, x i ≠ 0) →
    ∃ v : ι → ℤ, realVec v ∈ inside V (piece V i) ∧ ¬ (p : ℤ) ∣ h ⬝ᵥ v

structure Prices (V : Submodule ℝ (ι → ℝ)) (p : ℕ) (h : ι → ℤ)
    (c : (ι → ℝ) →ₗ[ℝ] ℝ) (δ β : ℝ) : Prop where
  nonneg : ∀ x ∈ V, 0 ≤ x → 0 ≤ c x
  pays : ∀ q, Circuit V q → 0 ≤ q → ¬(p : ℤ) ∣ h ⬝ᵥ q → β ≤ c (realVec q)
  pos : 0 < δ
  gap : δ * 216 ≤ β

structure Cheap (V : Submodule ℝ (ι → ℝ)) (c : (ι → ℝ) →ₗ[ℝ] ℝ)
    (δ : ℝ) (q : ι → ℤ) : Prop where
  circuit : Circuit V q
  nonneg : 0 ≤ q
  low : c (realVec q) < δ

def blocks (A : Finset (ι → ℤ)) : Set ι := {i | ∃ q ∈ A, q i ≠ 0}

omit [Fintype ι] in
theorem block_subset (hq : q ∈ A) : support q ⊆ blocks A := fun _ hi ↦ ⟨q, hq, hi⟩

omit [Fintype ι] in
theorem blocks_mono {A' : Finset (ι → ℤ)} (ha : A ⊆ A') : blocks A ⊆ blocks A' := by
  rintro _ ⟨q, hq, hi⟩
  exact ⟨q, ha hq, hi⟩

theorem blocks_union (A A' : Finset (ι → ℤ)) :
    blocks (A ∪ A') = blocks A ∪ blocks A' := by
  ext i
  simp only [blocks, Set.mem_ofPred_eq, mem_union, Set.mem_union]
  grind

theorem Balanced.mono (hb : Balanced V p h B) (hd : D ⊆ B) : Balanced V p h D :=
  fun _ hv hs ↦ hb _ hv (hs.trans hd)

theorem Prices.neutral (hc : Prices V p h c δ β) (hq : Cheap V c δ q) :
    (p : ℤ) ∣ h ⬝ᵥ q := by
  by_contra he
  linarith [hc.pos, hc.gap, hc.pays q hq.circuit hq.nonneg he, hq.low]

theorem Prices.balanced (hc : Prices V p h c δ β) (hV : UnitSpace V)
    (ha : ∀ q ∈ A, Cheap V c δ q) (hcard : A.card ≤ 108) :
    Balanced V p h (blocks A) := by
  let x := ∑ q ∈ A, realVec q
  have hx : x ∈ V := V.sum_mem fun q hq ↦ (ha _ hq).circuit.elementary.mem
  have hn (q) (hq : q ∈ A) : 0 ≤ realVec q := fun i ↦ by simpa using (ha _ hq).nonneg i
  have hx' : 0 ≤ x := sum_nonneg hn
  have hi (i) (hi : i ∈ blocks A) : 1 ≤ x i := by
    obtain ⟨q, hq, hne⟩ := hi
    have hpos := (ha _ hq).nonneg i
    change 0 ≤ q i at hpos
    have hq' : 1 ≤ realVec q i := by rw [realVec_apply]; exact_mod_cast (show 1 ≤ q i by omega)
    unfold x
    simp only [Finset.sum_apply]
    exact hq'.trans (single_le_sum (f := fun v ↦ realVec v i) (fun v hv ↦ hn v hv i) hq)
  have hs : blocks A = support x := by
    ext i
    constructor
    · intro h
      exact ne_of_gt (lt_of_lt_of_le zero_lt_one (hi i h))
    · intro h'
      by_contra he
      apply h'
      unfold x
      simp only [Finset.sum_apply]
      exact sum_eq_zero fun q hq ↦ by
        simp [show q i = 0 by by_contra hne; exact he ⟨q, hq, hne⟩]
  have hprice : c x < β := by
    unfold x
    rw [map_sum]
    have he : ∑ q ∈ A, c (realVec q) ≤ ∑ _q ∈ A, δ :=
      sum_le_sum fun q hq ↦ (ha q hq).low.le
    rw [sum_const, nsmul_eq_mul] at he
    have hh : (A.card : ℝ) ≤ 108 := by exact_mod_cast hcard
    nlinarith [hc.gap, hc.pos]
  rw [hs]
  intro v hv hsub
  apply fromSupportedPositive hV hx hx' hv hsub (G := Representatives.neutral p h)
  intro q hq hpos hsup
  change (p : ℤ) ∣ h ⬝ᵥ q
  by_contra hch
  have paid := hc.pays _ hq hpos hch
  have hle : realVec q ≤ x := by
    intro i
    by_cases h : q i = 0
    · simpa [h] using hx' i
    have hu : realVec q i ≤ 1 := by rw [realVec_apply]; exact_mod_cast (abs_le.mp (hV.unit q hq i)).2
    exact hu.trans (hi i (hs.symm ▸ hsup h))
  have he := hc.nonneg _ (V.sub_mem hx hq.elementary.mem) (sub_nonneg.mpr hle)
  rw [map_sub] at he
  linarith [hc.pos, hc.gap]

end GroupOptimization.TrimodularIP.Representatives
