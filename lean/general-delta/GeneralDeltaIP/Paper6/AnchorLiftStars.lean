import GeneralDeltaChallenges.Paper6Host

/-! # Pairwise incidence of the edges representing a star -/

noncomputable section

set_option autoImplicit false

namespace GroupOptimization.GeneralDeltaIP.Paper.S6.Arity.Local

open Function

variable {m v : ℕ} {u w : Link m → Fin (v+1)}

theorem anchor_nonloop
    (complete : ∀ q : Site m → ℚ, ∃ x : Fin (v+1) → ℚ, ∀ i,
      x (u i) - x (w i) = q i.val.1 - q i.val.2) (i : Link m) : u i ≠ w i := by
  obtain ⟨x,h⟩ := complete fun a ↦ if a = i.val.1 then 1 else 0
  intro eq
  simpa [eq,i.property.ne'] using h i

theorem anchor_distinct
    (complete : ∀ q : Site m → ℚ, ∃ x : Fin (v+1) → ℚ, ∀ i,
      x (u i) - x (w i) = q i.val.1 - q i.val.2) (i j : Fin m) (ne : i ≠ j)
    (same : u (star i) = u (star j)) (other : w (star i) = w (star j)) : False := by
  obtain ⟨x,h⟩ := complete fun a ↦ if a = i.castSucc then 1 else 0
  have a := h (star i)
  have b := h (star j)
  rw [same,other] at a
  have contra := a.symm.trans b
  simp [star,Ne.symm ne,i.castSucc_lt_last.ne'] at contra

theorem anchor_adjacent
    (complete : ∀ q : Site m → ℚ, ∃ x : Fin (v+1) → ℚ, ∀ i,
      x (u i) - x (w i) = q i.val.1 - q i.val.2)
    (only : ∀ x : Fin (v+1) → ℚ, ∃ q : Site m → ℚ, ∀ i,
      x (u i) - x (w i) = q i.val.1 - q i.val.2) (i j : Fin m) (lt : i < j) :
    u (star i) = u (star j) ∨ w (star i) = w (star j) := by
  by_contra! bad
  let x : Fin (v+1) → ℚ := fun a ↦ if a = u (star i) ∨ a = w (star j) then 1 else 0
  obtain ⟨q,h⟩ := only x
  have first := h (star i)
  have second := h (star j)
  simp only [x, anchor_nonloop complete (star j), (anchor_nonloop complete (star i)).symm,
    bad.1.symm,bad.2,or_true,true_or,or_false,ite_true,ite_false] at first second
  let ij : Link m := ⟨(i.castSucc,j.castSucc),Fin.castSucc_lt_castSucc_iff.mpr lt⟩
  have large : x (u ij) - x (w ij) = 2 := by
    rw [h]
    change q i.castSucc - q j.castSucc = 2
    simp only [star] at first second
    linarith
  unfold x at large
  split_ifs at large <;> norm_num at large

/-- The first two distinct edges determine which endpoint is common. -/
theorem anchor_center
    (complete : ∀ q : Site m → ℚ, ∃ x : Fin (v+1) → ℚ, ∀ i,
      x (u i) - x (w i) = q i.val.1 - q i.val.2)
    (only : ∀ x : Fin (v+1) → ℚ, ∃ q : Site m → ℚ, ∀ i,
      x (u i) - x (w i) = q i.val.1 - q i.val.2) (a b : Fin m) (ne : a ≠ b) :
    (if w (star a) = w (star b) then ∀ i, w (star i) = w (star a)
     else ∀ i, u (star i) = u (star a)) := by
  have adj (i j : Fin m) : u (star i) = u (star j) ∨ w (star i) = w (star j) := by
    rcases lt_trichotomy i j with h|h|h
    · exact anchor_adjacent complete only i j h
    · exact .inl (congrArg (u ∘ star) h)
    · exact (anchor_adjacent complete only j i h).imp Eq.symm Eq.symm
  split_ifs with eq
  · intro i
    rcases adj i a with same|done
    · rcases adj i b with other|endpt
      · exact (anchor_distinct complete a b ne (same.symm.trans other) eq).elim
      · exact endpt.trans eq.symm
    · exact done
  intro i
  have shared := (adj a b).resolve_right eq
  rcases adj i a with done|same
  · exact done
  rcases adj i b with endpt|other
  · exact endpt.trans shared.symm
  · exact (eq (same.symm.trans other)).elim

end GroupOptimization.GeneralDeltaIP.Paper.S6.Arity.Local
