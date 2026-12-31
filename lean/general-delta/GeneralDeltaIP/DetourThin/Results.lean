import GeneralDeltaChallenges.DetourRows

/-! # Bounding row support by the number of distinct observations -/

namespace GroupOptimization.GeneralDeltaIP.Detour

open Finset Function Switch
open scoped Classical

/-- Switch positive sites on and negative sites off in a fixed order.
Each successive change strictly increases the observation. -/
private theorem many_values {E V : Type} [Fintype V] {a z : E → V}
    {n : ℕ} (x : Fin n → V) (row : V → ℚ) (live : ∀ j, row (x j) ≠ 0)
    (move : Movable a z x (fun _ ↦ ())) :
    ∃ t : Fin (n+1) → V → Option Unit, (∀ k, Star a z (t k)) ∧
      StrictMono (fun k ↦ row ⬝ᵥ signal (t k)) := by
  obtain ⟨base,choose⟩ := move
  let b (k : Fin (n+1)) (j : Fin n) :=
    if j.val < k.val then decide (0 < row (x j)) else decide (row (x j) < 0)
  choose t star fixed pick using fun k ↦ choose (b k)
  have value (k j) : row (x j) * signal (t k) (x j) =
      if j.val < k.val then max (row (x j)) 0 else min (row (x j)) 0 := by
    rcases lt_or_gt_of_ne (live j) with neg|pos
    · by_cases h : j.val < k.val <;>
        simp [signal,pick,b,h,neg,neg.not_gt,max_eq_right neg.le,min_eq_left neg.le]
    by_cases h : j.val < k.val <;>
      simp [signal,pick,b,h,pos,pos.not_gt,max_eq_left pos.le,min_eq_right pos.le]
  refine ⟨t,star,?_⟩
  intro k l lt
  let j : Fin n := ⟨k.val,by omega⟩
  refine Finset.sum_lt_sum ?_ ⟨x j,mem_univ _,?_⟩
  · intro v _
    by_cases hit : v ∈ Set.range x
    · obtain ⟨i,rfl⟩ := hit
      rw [value,value]
      split_ifs <;> first | exact le_rfl | exact min_le_max | omega
    simp only [signal,fixed _ v hit,le_refl]
  rw [value,value,ite_eq_right (show ¬ j.val < k.val from lt_irrefl _),
    ite_eq_left (show j.val < l.val from lt)]
  rcases lt_or_gt_of_ne (live j) with neg|pos
  · exact (min_le_left _ _).trans_lt (neg.trans_le (le_max_right _ _))
  exact (min_le_right _ _).trans_lt (pos.trans_le (le_max_left _ _))

theorem thinFrom (obsBound : Observed) : ThinRows := by
  intro d
  obtain ⟨A,fin,bound⟩ := obsBound d
  refine ⟨A.ncard+1,A.ncard,?_⟩
  intro E V I _ _ _ a z e C S bypass neutral cap mobile i
  let T := {v ∈ S | C i v ≠ 0}
  by_contra! big
  obtain ⟨g⟩ : Nonempty (Fin A.ncard ↪ T) := by
    apply Embedding.nonempty_of_card_le
    rw [Fintype.card_fin,← Nat.card_eq_fintype_card,Nat.card_coe_set_eq]
    exact big.le
  let x := (Subtype.val : T → V) ∘ g
  have sub : Set.range x ⊆ S := by
    rintro _ ⟨j,rfl⟩
    exact (g j).property.1
  have move := mobile (R := Fin A.ncard) (J := Unit) (by simp) x (fun _ ↦ ())
    (Subtype.val_injective.comp g.injective) sub
  obtain ⟨t,star,strict⟩ := many_values x (C i) (fun j ↦ (g j).property.2) move
  have inside : Set.range (fun k ↦ C i ⬝ᵥ signal (t k)) ⊆ A := by
    rintro _ ⟨k,rfl⟩
    exact bound a z e C bypass neutral cap _ (star k) i
  have size := Set.ncard_le_ncard inside fin
  rw [Set.ncard_range_of_injective strict.injective,Nat.card_fin] at size
  omega

end GroupOptimization.GeneralDeltaIP.Detour
