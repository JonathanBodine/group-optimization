import GeneralDeltaIP.GraphicTables.Network

/-!
# Combining the arcs in one lane

Injectivity on both sides makes every partial sum of the transfers
ternary. This permits repeated addition under the local table rule.
-/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Packing.Lanes.Realization

open Finset Assembly StarRefinement GraphPorts
open scoped Classical

variable {G I A : Type} [AddCommGroup G] {a k v : ℕ}
  {P : Tables I a G} {D : Graph v a} {N : Network P k A} {S : Finset A}

private theorem once {f : A → Fin 3} (inj : Set.InjOn f S) (j : Fin 3) :
    0 ≤ (∑ e ∈ S, if j = f e then (1 : ℤ) else 0) ∧
      (∑ e ∈ S, if j = f e then (1 : ℤ) else 0) ≤ 1 := by
  have size : (S.filter (fun e ↦ j = f e)).card ≤ 1 := by
    apply card_le_one.mpr
    intro e he d hd
    obtain ⟨se, eq⟩ := mem_filter.mp he
    obtain ⟨sd, eq'⟩ := mem_filter.mp hd
    exact inj se sd (eq.symm.trans eq')
  rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
  exact ⟨Nat.cast_nonneg _, by exact_mod_cast size⟩

theorem tiny_sum {src dst : A → Fin 3} (left : Set.InjOn src S) (right : Set.InjOn dst S) :
    Tiny (∑ e ∈ S, root (src e) (dst e)) := by
  intro j
  rw [Finset.sum_apply]
  simp only [root, sum_sub_distrib]
  have := once left j
  have := once right j
  rw [abs_le]
  omega

theorem allow_sum {T : TransferTable G} {src dst : A → Fin 3} {tag : A → Tag G}
    (left : Set.InjOn src S) (right : Set.InjOn dst S)
    (allow : ∀ e ∈ S, T.allow (root (src e) (dst e)) (tag e)) :
    T.allow (∑ e ∈ S, root (src e) (dst e)) (∑ e ∈ S, tag e) := by
  induction S using Finset.induction_on with
  | empty => simpa using T.zero
  | @insert e S he ih =>
    have sub : S ⊆ insert e S := subset_insert _ _
    have rest := ih (left.mono sub) (right.mono sub) (fun d hd ↦ allow d (sub hd))
    have tiny := tiny_sum left right
    rw [sum_insert he] at tiny
    rw [sum_insert he, sum_insert he]
    exact T.add _ _ _ _ (allow e (mem_insert_self _ _)) rest tiny

theorem per_lane (h : (channels N D).Valid S) (i : I) (l : Option (Fin (k+1))) (L : Finset A)
    (rows : ∀ e ∈ L, e ∈ S ∧ N.slot e = i ∧ N.lane e = l) :
    (P.entry i).allow (∑ e ∈ L, root (N.src e) (N.dst e)) (∑ e ∈ L, N.tag e) := by
  apply allow_sum
  · intro e he d hd eq
    obtain ⟨se, ie, le⟩ := rows e he
    obtain ⟨sd, id, ld⟩ := rows d hd
    exact h.1 se sd (by simp [channels, ie, le, id, ld, eq])
  · intro e he d hd eq
    obtain ⟨se, ie, le⟩ := rows e he
    obtain ⟨sd, id, ld⟩ := rows d hd
    exact h.2.1 se sd (by simp [channels, ie, le, id, ld, eq])
  intro e he
  rw [← (rows e he).2.1]
  exact N.allow e

end GroupOptimization.GeneralDeltaIP.Packing.Lanes.Realization
