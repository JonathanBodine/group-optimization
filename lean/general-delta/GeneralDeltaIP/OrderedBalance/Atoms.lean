import GeneralDeltaChallenges.SignedPairs

/-! # Evaluating signed pairs in a two-sheet order

Choose each vertex sign so that its later state has value one.
A dart increasing in the order on both sheets then has nonpositive
signed value. Any positive value can be charged to a deleted endpoint.
-/

namespace GroupOptimization.GeneralDeltaIP.Flow

open Finset Matrix
open scoped Classical

theorem sgn_abs (b : Bool) : |sgn b| = 1 := by cases b <;> decide

theorem dot_atom {V : Type} [Fintype V] (η : V → ℤ) (x : State V) :
    η ⬝ᵥ atom x = η x.1 * sgn x.2 := by
  simp [dotProduct, atom, mul_ite]

variable {I V : Type}

private def later (τ : State V → ℕ) (v : V) : ℤ :=
  if τ (v, false) < τ (v, true) then 1 else -1

private theorem unit_later (τ : State V → ℕ) : Signs (later τ) := by
  intro v
  unfold later
  split <;> decide

variable [Fintype V]

private theorem order_value {τ : State V → ℕ} (inj : Function.Injective τ) (x : State V) :
    later τ ⬝ᵥ atom x = if τ (mate x) < τ x then 1 else -1 := by
  obtain ⟨v, b⟩ := x
  have ne : τ (v, false) ≠ τ (v, true) := inj.ne (by simp)
  rw [dot_atom]
  cases b <;> simp [later, sgn, mate]
  split_ifs <;> omega

omit [Fintype V] in
private theorem incident (e : Dart V) {X : Finset V} (hit : e.tail.1 ∈ X ∨ e.head.1 ∈ X) :
    1 ≤ ∑ v ∈ X, |e.val v| := by
  have le (v) (hv : v ∈ X) : |e.val v| ≤ ∑ w ∈ X, |e.val w| :=
    single_le_sum (f := fun w ↦ |e.val w|) (fun _ _ ↦ abs_nonneg _) hv
  rcases hit with h | h
  · simpa [Dart.val, atom, e.diff, sgn_abs] using le _ h
  simpa [Dart.val, atom, Ne.symm e.diff, sgn_abs] using le _ h

theorem Ordered.charge {f : I → Dart V} {X : Finset V} (ord : Ordered f X) :
    ∃ η : V → ℤ, Signs η ∧ ∀ i, |η ⬝ᵥ Values f i| + η ⬝ᵥ Values f i ≤
      4 * ∑ v ∈ X, |Values f i v| := by
  obtain ⟨τ, inj, edge⟩ := ord
  refine ⟨later τ, unit_later τ, fun i ↦ ?_⟩
  let e := f i
  change |later τ ⬝ᵥ e.val| + later τ ⬝ᵥ e.val ≤ 4 * ∑ v ∈ X, |e.val v|
  have eq : later τ ⬝ᵥ e.val = (if τ (mate e.tail) < τ e.tail then 1 else -1) -
      (if τ (mate e.head) < τ e.head then 1 else -1) := by
    rw [Dart.val, dotProduct_sub, order_value inj, order_value inj]
  by_cases hit : e.tail.1 ∈ X ∨ e.head.1 ∈ X
  · have cost := incident e hit
    rw [eq]
    split_ifs <;> norm_num <;> omega
  obtain ⟨ht, hh⟩ := not_or.mp hit
  have up : τ e.tail < τ e.head := edge i _ _ (.inl ⟨rfl, rfl⟩) ht hh
  have down : τ (mate e.head) < τ (mate e.tail) := edge i _ _ (.inr ⟨rfl, rfl⟩) hh ht
  have nonpos : later τ ⬝ᵥ e.val ≤ 0 := by rw [eq]; split_ifs <;> omega
  rw [abs_of_nonpos nonpos, neg_add_cancel]
  exact mul_nonneg (by decide) (sum_nonneg (fun _ _ ↦ abs_nonneg _))

end GroupOptimization.GeneralDeltaIP.Flow
