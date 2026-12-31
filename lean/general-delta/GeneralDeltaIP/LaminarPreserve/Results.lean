import GeneralDeltaChallenges.LaminarDivide
import GeneralDeltaIP.LaminarPrivate.Basic

/-! # Initial four-type samples and preservation under refinement -/

namespace GroupOptimization.GeneralDeltaIP.Laminar

open Relations

private theorem same_child {I J : Type} {f : J → Bits I} {R : Set J} {P : Set (Set I)}
    {m n : ℕ} {p : Sample f m n} {A : Set I} {i : J} {u v : Bits (Fin m)}
    (ok : taken p R P) (good : compatible f R A) (hi : i ∈ R)
    (left : active f i (child p A u)) (right : active f i (child p A v)) :
    child p A u = child p A v := by
  suffices u = v from congrArg (child p A) this
  funext j
  by_contra diff
  apply good (p.row j) (ok.1 j) i hi
  apply four_of_variation diff
  · obtain ⟨x, hx, y, hy, ne⟩ := left.pair
    exact ⟨x, hx.1, y, hy.1, hx.2.2 j, hy.2.2 j, ne⟩
  obtain ⟨x, hx, y, hy, ne⟩ := right.pair
  exact ⟨x, hx.1, y, hy.1, hx.2.2 j, hy.2.2 j, ne⟩

theorem preserve : Preserve := by
  intro I J _ _ f m n p R P ok old
  constructor
  · rintro _ ⟨A, ha, u, rfl, _⟩
    exact (old.1 A ha).restrict Set.sdiff_subset (fun _ h ↦ h.1)
  rintro i hi _ ⟨A, ha, u, rfl, _⟩ _ ⟨B, hb, v, rfl, _⟩ _ ⟨C, hc, w, rfl, _⟩ a b c
  rcases old.2 i hi.1 A ha B hb C hc (a.mono (fun _ h ↦ h.1))
      (b.mono (fun _ h ↦ h.1)) (c.mono (fun _ h ↦ h.1)) with rfl | rfl | rfl
  · exact .inl (same_child ok (old.1 _ ha) hi.1 a b)
  · exact .inr (.inl (same_child ok (old.1 _ ha) hi.1 a c))
  exact .inr (.inr (same_child ok (old.1 _ hb) hi.1 b c))

theorem firstSample : FirstSample := by
  intro I J _ _ f R P bad
  unfold compatible at bad
  push Not at bad
  obtain ⟨A, ha, i, hi, j, hj, all⟩ := bad
  let e := Fintype.equivFinOfCardEq (α := ZMod 2 × ZMod 2) (n := 4) (by decide)
  choose c inside read using all
  let col (b : Fin 4) := c (e.symm b).1 (e.symm b).2
  let row : Fin 2 → J := ![i, j]
  have fails (u : Fin 2 → Bits (Fin 4)) (fixed : ∀ a b d, True → u a b = u a d) :
      ∃ a b, ∀ x y : ZMod 2, ∃ l, f (row a) (col l) - u a l = x ∧
        f (row b) (col l) - u b l = y := by
    refine ⟨0, 1, fun x y ↦ ?_⟩
    let t := (x + u 0 0, y + u 1 0)
    refine ⟨e t, ?_⟩
    change f i (col (e t)) - u 0 (e t) = x ∧ f j (col (e t)) - u 1 (e t) = y
    rw [fixed 0 _ 0 trivial, fixed 1 _ 0 trivial]
    simp only [col, e.symm_apply_apply, t, (read _ _).1, (read _ _).2,
      add_sub_cancel_right, and_self]
  refine ⟨⟨row, col, fun _ _ ↦ True, fails⟩, ?_, ?_, ?_⟩
  · intro a
    fin_cases a
    · exact hi
    exact hj
  · exact fun b ↦ ⟨A, ha, inside _ _⟩
  exact fun b d _ ↦ ⟨A, ha, inside _ _, inside _ _⟩

end GroupOptimization.GeneralDeltaIP.Laminar
