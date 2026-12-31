import GeneralDeltaChallenges.Bias
import GeneralDeltaIP.MarkCount.Results

/-! # Total bias along one edge

For two nonnegative prices count the endpoints separately, so simultaneous
marks contribute twice. With a negative price, the guard keeps that
endpoint active whenever its neighbor is active. Simultaneous marks then
cancel, and only charged offsets can give a positive contribution.
-/

namespace GroupOptimization.GeneralDeltaIP.Stable

open Finset
open scoped Classical

private theorem count_offsets {g N : ℕ} (P : ℕ → Prop) (w : ℕ → ℚ)
    (count : ((range g).filter P).card ≤ 32*N)
    (bound : ∀ t, w t ≤ if P t then 1 else 0) :
    ∑ t ∈ range g, w t ≤ (32 : ℚ) * N := by
  refine (sum_le_sum (s := range g) (fun t _ ↦ bound t)).trans ?_
  rw [sum_boole]
  exact_mod_cast count

variable {V : Type} {G : Graph V} {U A : Finset V} {a : V → ℤ} {g : ℕ}

private theorem single (R : Roads G A a g) (C : Finset V) (few : C.card ≤ 4)
    (x : V) (pos : 0 ≤ a x) :
    ∑ t ∈ range g, R.bias C t x ≤ (32 : ℚ) * (a x).toNat := by
  let events (z : V) := (range g).filter fun t ↦ stripe g (R.dist z x) (a x) t
  have cost (z) (_ : z ∈ C) : (events z).card ≤ 8 * (a x).toNat := by
    have h := stripeCount g (R.dist z x) (R.dist z x) (a x) 0 (by omega) (by omega) (by omega)
    rw [add_zero] at h
    apply le_trans _ h
    apply card_le_card
    intro t ht
    obtain ⟨mem, hit⟩ := mem_filter.mp ht
    exact mem_filter.mpr ⟨mem, Or.inl ⟨pos, hit, Or.inl le_rfl⟩⟩
  apply count_offsets (fun t ↦ R.marked C t x) (fun t ↦ R.bias C t x)
  · have cover : (range g).filter (fun t ↦ R.marked C t x) ⊆ C.biUnion events := by
      intro t ht
      obtain ⟨mem, z, hz, hit⟩ := mem_filter.mp ht
      exact mem_biUnion.mpr ⟨z, hz, mem_filter.mpr ⟨mem, hit⟩⟩
    exact (card_le_card cover).trans ((card_biUnion_le_card_mul C events _ cost).trans
      ((Nat.mul_le_mul_right _ few).trans_eq (Nat.mul_assoc 4 8 _).symm))
  intro t
  by_cases active : x ∈ A <;> by_cases hit : R.marked C t x <;>
    simp [Roads.bias, active, hit, not_lt.mpr pos]

private theorem opposite (R : Roads G A a g) (C : Finset V) (sub : C ⊆ A)
    (few : C.card ≤ 4) (inside : A ⊆ U) (nn : Nonneg G U a) (guard : Guarded G U A a)
    {x y : V} (hy : y ∈ U) (e : G.adj x y) (pos : 0 ≤ a x) (neg : a y < 0) :
    (∑ t ∈ range g, (R.bias C t x + R.bias C t y)) ≤ (32 : ℚ) * length a x y := by
  by_cases active : x ∈ A
  · have other := guard y hy x active (G.sym e) neg
    have localNN : Nonneg G A a := fun _ u _ v ↦ nn (inside u) (inside v)
    apply count_offsets (R.costs C x y) _ (markCount R C sub few localNN x active y other e)
    intro t
    by_cases hx : R.marked C t x <;> by_cases ht : R.marked C t y <;>
      simp [Roads.bias, Roads.costs, charge, active, other, hx, ht, pos, neg, not_le.mpr neg,
        not_lt.mpr pos]
  apply le_trans (b := (0 : ℚ)) _ (by positivity)
  apply sum_nonpos
  intro t _
  by_cases hit : y ∈ A ∧ R.marked C t y <;> simp [Roads.bias, active, hit, neg]

theorem biasBound [Fintype V] (R : Roads G A a g) (C : Finset V) (sub : C ⊆ A)
    (few : C.card ≤ 4) (inside : A ⊆ U) (nn : Nonneg G U a) (guard : Guarded G U A a)
    (x : V) (hx : x ∈ U) (y : V) (hy : y ∈ U) (e : G.adj x y) :
    (∑ t ∈ range g, (R.bias C t x + R.bias C t y)) ≤ (32 : ℚ) * length a x y := by
  have nonneg := nn hx hy e
  by_cases px : 0 ≤ a x
  · by_cases py : 0 ≤ a y
    · have len : length a x y = (a x).toNat + (a y).toNat := by unfold length; omega
      rw [sum_add_distrib, len, Nat.cast_add, mul_add]
      exact add_le_add (single R C few x px) (single R C few y py)
    exact opposite R C sub few inside nn guard hy e px (not_le.mp py)
  have h := opposite R C sub few inside nn guard hx (G.sym e) (by omega) (not_le.mp px)
  simpa only [sum_add_distrib, length, add_comm] using h

end GroupOptimization.GeneralDeltaIP.Stable
