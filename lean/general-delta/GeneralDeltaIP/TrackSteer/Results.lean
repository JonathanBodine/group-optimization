import GeneralDeltaChallenges.TrackSteer

/-! # Steering consecutive lanes while preserving overlap between rows -/

namespace GroupOptimization.GeneralDeltaIP.Tracks

open scoped Classical

private def shift (p d t x : ℕ) := min (min p x) (max t (x - d))

private theorem common {m p d t t' l : ℕ} (fit : d + p ≤ m) (hl : l ≤ p)
    (a : t ≤ t' + 1) (b : t' ≤ t + 1) :
    ∃ x ≤ m, shift p d t x = l ∧ shift p d t' x = l := by
  unfold shift
  by_cases small : l ≤ t ∧ l ≤ t'
  · exact ⟨l,by omega,by omega,by omega⟩
  exact ⟨l+d,by omega,by omega,by omega⟩

theorem steer : Steer := by
  intro R _ m n p u v w fit targets spaced
  let dist (y : ℕ) (i : R) := y - v i + (v i - y)
  let f (x y : ℕ) := if h : ∃ i, dist y i ≤ p then
      shift p (u h.choose - w h.choose) (dist y h.choose) x
    else min p x
  have row (y : ℕ) (i : R) (hi : dist y i ≤ p) (x : ℕ) :
      f x y = shift p (u i - w i) (dist y i) x := by
    have h : ∃ j, dist y j ≤ p := ⟨i,hi⟩
    have eq : h.choose = i := by
      by_contra ne
      have gap := spaced _ _ ne
      have near := h.choose_spec
      unfold Gap at gap
      unfold dist at near hi
      omega
    unfold f
    rw [dite_eq_left h,eq]
  have reach (l : ℕ) (hl : l ≤ p) (y z : ℕ) (a : y ≤ z + 1) (b : z ≤ y + 1) :
      ∃ x ≤ m, f x y = l ∧ f x z = l := by
    by_cases hit : ∃ i, dist y i < p ∨ dist z i < p
    · obtain ⟨i,hi⟩ := hit
      have near : dist y i ≤ dist z i + 1 ∧ dist z i ≤ dist y i + 1 := by
        unfold dist
        omega
      have bound := (targets i).2.1
      obtain ⟨x,hx,h1,h2⟩ := common (d := u i - w i) (m := m) (by omega) hl near.1 near.2
      exact ⟨x,hx,(row y i (by omega) x).trans h1,(row z i (by omega) x).trans h2⟩
    have plain (r : ℕ) (far : ∀ i, p ≤ dist r i) : f l r = l := by
      unfold f
      split
      · rename_i h
        have := far h.choose
        unfold shift
        omega
      exact min_eq_right hl
    exact ⟨l,hl.trans fit,plain y (fun i ↦ le_of_not_gt fun h ↦ hit ⟨i,.inl h⟩),
      plain z (fun i ↦ le_of_not_gt fun h ↦ hit ⟨i,.inr h⟩)⟩
  refine ⟨f,⟨?_,?_,?_,?_⟩,?_⟩
  · intro x _ x' _ y _ le
    unfold f
    split
    · unfold shift
      omega
    omega
  · intro x _ y _
    unfold f
    split
    · unfold shift
      omega
    omega
  · intro l hl y _
    obtain ⟨x,hx,eq,_⟩ := reach l hl y y (by omega) (by omega)
    exact ⟨x,hx,eq⟩
  · intro l hl y _
    exact reach l hl y (y+1) (by omega) le_rfl
  intro i
  have zero : dist (v i) i = 0 := by simp [dist]
  have here := row (v i) i (by omega)
  rw [here,here,zero]
  have := targets i
  unfold shift
  omega

end GroupOptimization.GeneralDeltaIP.Tracks
