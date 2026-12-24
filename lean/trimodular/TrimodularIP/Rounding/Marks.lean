import TrimodularIP.Representatives.Coordinates

/-!
# Marked coordinates and their support faces (Section 8)

A finite indexing set κ distinguishes marks even when several of them
read the same coordinate. The ambient vector space retains its original
coordinate set when some marks are fixed to zero.
-/

set_option autoImplicit false
noncomputable section

namespace GroupOptimization.TrimodularIP.Marked

open Circuits Sites Representatives Finset Function
open scoped Classical

variable {ι κ : Type} [Fintype κ] {V : Submodule ℝ (ι → ℝ)} {X : κ → ι}
  {q : ι → ℤ} {J : Set κ}

/-- Identities of the nonzero marks, allowing repeated coordinates. -/
def indices (X : κ → ι) (q : ι → ℤ) : Finset κ := univ.filter fun i ↦ q (X i) ≠ 0

@[simp] theorem mem_indices {i : κ} : i ∈ indices X q ↔ q (X i) ≠ 0 := by
  simp [indices]

/-- A price is nonnegative on the nonnegative cone of V. -/
def Price (V : Submodule ℝ (ι → ℝ)) (c : (ι → ℝ) →ₗ[ℝ] ℝ) : Prop :=
  ∀ x ∈ V, 0 ≤ x → 0 ≤ c x

theorem Price.restrict {c : (ι → ℝ) →ₗ[ℝ] ℝ} (hc : Price V c) (S : Set ι) :
    Price (inside V S) c := fun x hx ↦ hc x (mem_inside.mp hx).1

theorem Price.scale {c : (ι → ℝ) →ₗ[ℝ] ℝ} (hc : Price V c) {t : ℝ} (ht : 0 ≤ t) :
    Price V (t • c) := fun x hx hn ↦ mul_nonneg ht (hc x hx hn)

/-- Keep a coordinate if every mark reading it belongs to J. -/
def allowed (X : κ → ι) (J : Set κ) : Set ι := {e | ∀ i, X i = e → i ∈ J}

theorem allowed_iff :
    support q ⊆ allowed X J ↔ (indices X q : Set κ) ⊆ J := by
  constructor
  · exact fun h i hi ↦ h (mem_indices.mp hi) i rfl
  · intro h e he i hie
    exact h (mem_indices.mpr (by rw [hie]; exact he))

variable [Fintype ι]

/-- The absolute bound applies to all signed circuits. -/
def Bounded (V : Submodule ℝ (ι → ℝ)) (X : κ → ι) : Prop :=
  ∀ q, Circuit V q → |∑ i, q (X i)| ≤ 3

theorem Bounded.restrict (h : Bounded V X) (S : Set ι) : Bounded (inside V S) X :=
  fun q hq ↦ h q (circuit_inside hq)

theorem binary (hv : UnitSpace V) (hq : Circuit V q) (hp : 0 ≤ q) (i : ι) :
    q i = 0 ∨ q i = 1 := by
  have h : 0 ≤ q i := hp i
  have := (abs_le.mp (hv.unit q hq i)).2
  omega

theorem sum_eq_card (hv : UnitSpace V) (hq : Circuit V q) (hp : 0 ≤ q) (X : κ → ι) :
    ∑ i, q (X i) = ((indices X q).card : ℤ) := by
  rw [← sum_subset (subset_univ (indices X q))
    (fun i _ hi ↦ not_ne_iff.mp (mt mem_indices.mpr hi))]
  have h (i) (hi : i ∈ indices X q) : q (X i) = 1 :=
    (binary hv hq hp _).resolve_left (mem_indices.mp hi)
  rw [sum_congr rfl h]
  simp

theorem Bounded.card_le (h : Bounded V X) (hv : UnitSpace V) (hq : Circuit V q) (hp : 0 ≤ q) :
    (indices X q).card ≤ 3 := by
  have hh := (abs_le.mp (h q hq)).2
  rw [sum_eq_card hv hq hp] at hh
  exact_mod_cast hh

theorem circuit_allowed :
    Circuit (inside V (allowed X J)) q ↔ Circuit V q ∧ (indices X q : Set κ) ⊆ J := by
  constructor
  · intro hq
    refine ⟨circuit_inside hq, allowed_iff.mp ?_⟩
    simpa using (mem_inside.mp hq.elementary.mem).2
  · exact fun h ↦ circuit_restrict h.1 (allowed_iff.mpr h.2)

/-- Two distinct marks seen as the exact mark support of a circuit
satisfying an additional predicate P, such as a price threshold. -/
def pairGraph (V : Submodule ℝ (ι → ℝ)) (X : κ → ι) (P : (ι → ℤ) → Prop) :
    SimpleGraph κ where
  Adj i j := i ≠ j ∧ ∃ q, Circuit V q ∧ 0 ≤ q ∧ indices X q = {i,j} ∧ P q
  symm := by
    constructor
    rintro i j ⟨hne, q, hq, hp, h, hP⟩
    exact ⟨hne.symm, q, hq, hp, h.trans (pair_comm _ _), hP⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- The price threshold in the rainbow coloring lemma. -/
def delta : ℝ := 1 / 10^7

/-- The conclusion requires every color to occur on each relevant
circuit. The circuit has exactly p marks, so these occur once each. -/
def Rainbow (V : Submodule ℝ (ι → ℝ)) (X : κ → ι)
    (c : (ι → ℝ) →ₗ[ℝ] ℝ) (p : ℕ) : Prop :=
  ∃ color : κ → Fin p, ∀ q, Circuit V q → 0 ≤ q →
    (indices X q).card = p → c (realVec q) < delta →
    ∀ j, ∃ i ∈ indices X q, color i = j

/-- Lemma 8.4, quantified over all spaces, markings, prices and moduli. -/
def RainbowLemma : Prop :=
  ∀ {ι κ : Type} [Fintype ι] [Fintype κ] {V : Submodule ℝ (ι → ℝ)}
    {X : κ → ι} {c : (ι → ℝ) →ₗ[ℝ] ℝ} {p : ℕ},
    UnitSpace V → Bounded V X → Price V c → (p = 2 ∨ p = 3) →
    (∀ q, Circuit V q → 0 ≤ q → ¬ p ∣ (indices X q).card → 1 ≤ c (realVec q)) →
    Rainbow V X c p

end GroupOptimization.TrimodularIP.Marked
