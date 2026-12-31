import GeneralDeltaIP.LocalTransversal.Menu

/-! # Hitting every member admitting a nonzero total value

Apply the abstract menu form of Paper I, Theorem 6.1 once per sign.
Every choice of nonzero total value has positive signed reward for
one sign, and the joint maximum is at least that reward.
-/

namespace GroupOptimization.GeneralDeltaIP.Packing

open Finset GroupOptimization.Positive

namespace LocalTransversal

variable {G I V : Type} [AddCommGroup G] [Fintype I] [DecidableEq V] [Fintype V] [Fintype G]

private theorem bound_mono {m q : ℕ} (le : m ≤ q) :
    Local.bound m 3 1 ≤ Local.bound q 3 1 := by
  unfold Local.bound Local.threshold Local.depth
  exact Nat.mul_le_mul (by omega) (by omega)

theorem Data.signed (D : Data G I V) {q : ℕ} (le : Fintype.card G ≤ q) (r : ℝ) :
    ∃ P : Finset V, P.card ≤ Local.bound q 3 1 ∧ ∀ X ∈ D.L, ∀ a : I → G × ℤ,
      (∀ i, a i ∈ D.A i X) → 0 < r * ((∑ i, (a i).2 : ℤ) : ℝ) → (X ∩ P).Nonempty := by
  obtain ⟨P, size, hit⟩ := Local.localTransversal V G I 3 {0} D.L univ (D.total r)
    (D.menu r) D.ring.closed D.empty (D.total_super r) (D.total_empty r)
    (D.menu_valid r) (D.menu_zero r) (mem_singleton_self _) (D.menu_safe r)
  rw [card_singleton] at size
  refine ⟨P, size.trans (bound_mono le), ?_⟩
  intro X hx a ha pos
  apply hit X hx
  rw [Int.cast_sum, mul_sum] at pos
  exact pos.trans_le (sum_le_sum fun i _ ↦ (D.best_spec r i hx).2 (a i) (ha i))

end LocalTransversal

theorem localTransversal : LocalTransversal := by
  intro q
  refine ⟨2 * Local.bound q 3 1, ?_⟩
  intro G I V _ _ _ _ _ le L ring empty scope size A ne depends uncross a₀ mem fixed zero
  let D : LocalTransversal.Data G I V :=
    ⟨L, ring, empty, scope, size, A, ne, depends, uncross, a₀, mem, fixed, zero⟩
  obtain ⟨P, hp, pos⟩ := D.signed le 1
  obtain ⟨Q, hq, neg⟩ := D.signed le (-1)
  refine ⟨P ∪ Q, ?_, ?_⟩
  · rw [two_mul]
    exact (card_union_le _ _).trans (Nat.add_le_add hp hq)
  intro X hx a ha nz
  rcases lt_or_gt_of_ne nz with lt|gt
  · obtain ⟨v, hv⟩ := neg X hx a ha (by rw [neg_one_mul, neg_pos]; exact_mod_cast lt)
    obtain ⟨vx, vq⟩ := mem_inter.mp hv
    exact ⟨v, mem_inter.mpr ⟨vx, mem_union_right _ vq⟩⟩
  obtain ⟨v, hv⟩ := pos X hx a ha (by rw [one_mul]; exact_mod_cast gt)
  obtain ⟨vx, vp⟩ := mem_inter.mp hv
  exact ⟨v, mem_inter.mpr ⟨vx, mem_union_left _ vp⟩⟩

end GroupOptimization.GeneralDeltaIP.Packing
