import GeneralDeltaChallenges.TrackTents

/-! # Integer tents with independently adjustable peaks -/

namespace GroupOptimization.GeneralDeltaIP.Tracks

open Finset

/-- Truncate the distance from below at one when the peak is lowered. -/
private def radius (c : Bool) (x y u v : ℕ) : ℕ :=
  max (if c then 0 else 1) (max (max (x-u) (u-x)) (max (y-v) (v-y)))

private theorem radius_le {c : Bool} {x y u v d : ℕ} :
    radius c x y u v ≤ d ↔ (if c then 0 else 1) ≤ d ∧ within d x y u v := by
  unfold radius within close
  omega

private theorem radius_step (c : Bool) {x y x' y' : ℕ} (u v : ℕ)
    (near : within 1 x y x' y') :
    radius c x' y' u v ≤ radius c x y u v + 1 := by
  have h := radius_le.mp (le_refl (radius c x y u v))
  apply radius_le.mpr
  unfold within close at *
  omega

private theorem radius_off (c : Bool) {x y u v : ℕ} (ne : x ≠ u ∨ y ≠ v) :
    radius c x y u v = max (max (x-u) (u-x)) (max (y-v) (v-y)) := by
  unfold radius
  apply max_eq_right
  split <;> omega

theorem tents : Tents := by
  intro R _ b u v t spread ht
  let h (c : R → Bool) (x y : ℕ) (i : R) := t i - radius (c i) x y (u i) (v i)
  let f (c : R → Bool) (x y : ℕ) := univ.sup (h c x y)
  have step (c : R → Bool) (x y x' y' : ℕ) (near : within 1 x y x' y') :
      f c x y ≤ f c x' y' + 1 := by
    refine Finset.sup_le fun i _ ↦ le_trans ?_
      (Nat.add_le_add_right (Finset.le_sup (f := h c x' y') (mem_univ i)) 1)
    have := radius_step (c i) (u i) (v i) near
    unfold h
    omega
  have local_eq (c : R → Bool) (i : R) (x y : ℕ) (near : within 1 x y (u i) (v i)) :
      f c x y = h c x y i := by
    refine le_antisymm (Finset.sup_le fun j _ ↦ ?_) (Finset.le_sup (mem_univ i))
    by_cases pos : 0 < h c x y j
    · have dist : radius (c j) x y (u j) (v j) ≤ b :=
        (Nat.sub_pos_iff_lt.mp pos).le.trans (ht j).2
      have hit := (radius_le.mp dist).2
      have eq : i = j := by
        apply spread
        unfold within close at *
        omega
      exact eq ▸ le_rfl
    exact (Nat.le_of_not_gt pos).trans (Nat.zero_le _)
  refine ⟨f,?_,?_,?_,?_⟩
  · intro c
    refine ⟨fun x y ↦ Finset.sup_le fun i _ ↦ (Nat.sub_le _ _).trans (ht i).2,?_⟩
    intro x y x' y' near
    exact ⟨step c x y x' y' near,step c x' y' x y ⟨near.1.symm,near.2.symm⟩⟩
  · intro c i
    rw [local_eq c i _ _ (by unfold within close; omega)]
    cases eq : c i <;> simp [h,radius,eq]
  · intro c i x y near ne
    rw [local_eq c i x y near]
    have eq : radius (c i) x y (u i) (v i) = 1 := by
      rw [radius_off _ ne]
      unfold within close at near
      omega
    exact congrArg (t i - ·) eq
  · intro c c' x y same
    apply congrArg (fun g : R → ℕ ↦ univ.sup g)
    funext i
    unfold h
    by_cases center : x = u i ∧ y = v i
    · rw [same i center.1 center.2]
    push Not at center
    have ne : x ≠ u i ∨ y ≠ v i := or_iff_not_imp_left.mpr fun eq ↦ center (not_not.mp eq)
    rw [radius_off _ ne,radius_off _ ne]

end GroupOptimization.GeneralDeltaIP.Tracks
