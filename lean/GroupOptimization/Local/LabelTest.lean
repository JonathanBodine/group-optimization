module

public import GroupOptimization.Local.Augmentation
public import GroupOptimization.Local.Indicators
public import GroupOptimization.Local.Modular

/-!
# A filtered polynomial test for a zero default label

Paper I, Proposition 4.1 and the degree claim preceding Proposition C.3.
Multiply the basis element for the observed label by Q in the kth power
of the augmentation ideal. The coefficient at zero has degree at most
d (N − k), where the ideal has (N+1)st power zero. Each local observation
consumes d degrees only in the summand where it contributes one more
factor from the ideal.
-/

@[expose] public section

noncomputable section

namespace GroupOptimization.Positive.Local.Prime

open Finset
open scoped Classical

variable {V G ι : Type*} [DecidableEq V] [AddCommGroup G]
variable {p d k N : ℕ} {D : Finset (Finset V)} {H : Filtration p G N}

/-- The residual degree bound after multiplication by an element of I^k. -/
def Budget (H : Filtration p G N) (D : Finset (Finset V)) (d : ℕ) (b : Finset V → G) : Prop :=
  ∀ ⦃k : ℕ⦄ ⦃Q : Algebra p G⦄, Q ∈ H.I^k →
    Low D (d * (N-k)) fun X ↦ atZero (Q * basis p (b X))

namespace Budget

variable {b b' : Finset V → G}

theorem const (a : G) : Budget H D d (fun _ ↦ a) :=
  fun _ _ _ ↦ Low.const _

theorem congr (hb : Budget H D d b) (he : ∀ X ∈ D, b X = b' X) : Budget H D d b' :=
  fun _ _ hq ↦ (hb hq).congr fun X hx ↦ by rw [he X hx]

variable [Fact p.Prime]

theorem add (hb : Budget H D d b) (hg : Reads D d b') :
    Budget H D d (fun X ↦ b X + b' X) := by
  intro k Q hq
  let q (z : G) := Q * (basis p z - 1)
  have hI (z : G) : q z ∈ H.I^(k+1) := by
    rw [pow_succ]
    exact Ideal.mul_mem_mul hq (H.diff _)
  let f (z : G) (X : Finset V) := atZero (q z * basis p (b X))
  have he (X : Finset V) :
      atZero (Q * basis p (b X)) + f (b' X) X = atZero (Q * basis p (b X + b' X)) := by
    unfold f q
    rw [← map_add, basis_add]
    congr 1
    ring
  have hw : Low D (d * (N-k)) (fun X ↦ f (b' X) X) := by
    by_cases hk : N ≤ k
    · refine (Low.const 0).congr fun X _ ↦ ?_
      simp only [f, H.vanish (by omega : N < k + 1) (hI (b' X)), zero_mul, map_zero]
    have hdeg : d * (N-k) = d + d * (N-(k+1)) := by
      rw [show N-k = 1 + (N-(k+1)) by omega, mul_add, mul_one]
    rw [hdeg]
    exact hg.switch (f := f) fun z ↦ hb (hI z)
  exact ((hb hq).add hw).congr fun X _ ↦ he X

theorem add_sum (hb : Budget H D d b) {s : Finset ι} {g : ι → Finset V → G}
    (hg : ∀ j ∈ s, Reads D d (g j)) :
    Budget H D d (fun X ↦ b X + ∑ j ∈ s, g j X) := by
  induction s using Finset.induction_on with
  | empty => simpa using hb
  | @insert j s hj ih =>
    refine ((ih fun i hi ↦ hg i (mem_insert_of_mem hi)).add
      (hg j (mem_insert_self _ _))).congr fun X _ ↦ ?_
    rw [sum_insert hj, add_assoc, add_comm _ (g j X)]

/-- A modular offset and all vertex labels fit the same degree budget. -/
theorem modular (hD : UnionInterClosed D) (h0 : ∅ ∈ D) (hd : 1 ≤ d) (hb : Modular D b) :
    Budget H D d b := by
  obtain ⟨g, _, hh⟩ := hb.represent hD h0 (fun _ _ ↦ empty_subset _)
  let f := fun v (X : Finset V) ↦ if v ∈ X then g v else 0
  have h := (const (H := H) (D := D) (b ∅)).add_sum (s := D.biUnion id) (g := f)
    fun v _ ↦ Reads.vertex _ _ _ hd
  refine h.congr fun X hx ↦ ?_
  have he : (D.biUnion id).filter (· ∈ X) = X := by
    ext v
    exact ⟨fun h ↦ (mem_filter.mp h).2, fun hv ↦ mem_filter.mpr
      ⟨mem_biUnion.mpr ⟨X, hx, hv⟩, hv⟩⟩
  unfold f
  rw [← sum_filter, he, ← hh X hx, add_sub_cancel]

end Budget

variable [Fact p.Prime]

theorem Budget.transversal {b : Finset V → G} {F : Finset V → ℝ}
    (hb : Budget H D d b) (hD : UnionInterClosed D) (h0 : ∅ ∈ D) (hs : RewardSupermodular D F)
    (hz : b ∅ = 0) (hp : ∀ X ∈ D, 0 < F X → b X ≠ 0) :
    ∃ A : Finset V, A.card ≤ d * N ∧ ∀ X ∈ D, 0 < F X → (X ∩ A).Nonempty := by
  have h := hb (k := 0) (Q := 1) (by simp)
  rw [Nat.sub_zero] at h
  apply h.transversal hD h0 hs
  · rw [hz, one_mul, atZero_basis, ite_eq_left rfl]
    exact one_ne_zero
  intro X hx hF
  rw [one_mul, atZero_basis, ite_eq_right (hp X hx hF)]

end GroupOptimization.Positive.Local.Prime
