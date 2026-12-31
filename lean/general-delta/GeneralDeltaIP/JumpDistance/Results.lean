import GeneralDeltaChallenges.JumpDistance

namespace GroupOptimization.GeneralDeltaIP.Jump

open scoped Classical

private def walk {I J : Type} (w : I → J → Prop) (a : I) : ℕ → I → Prop
  | 0, b => b = a
  | d+1, b => ∃ y, walk w a d y ∧ touch w y b

theorem distance : Distance := by
  intro I J w a b reach
  let ok (x : I) := ∃ d, walk w a d x
  let f (x : I) := if h : ok x then Nat.find h else 0
  have spec (x : I) (h : ok x) : walk w a (f x) x := by
    rw [show f x = Nat.find h from dite_eq_left h]
    exact Nat.find_spec h
  have least (x : I) (d : ℕ) (h : walk w a d x) : f x ≤ d := by
    have hx : ok x := ⟨d, h⟩
    rw [show f x = Nat.find hx from dite_eq_left hx]
    exact Nat.find_min' hx h
  have bound (x y : I) (adj : touch w x y) : f x ≤ f y + 1 := by
    by_cases hx : ok x
    · have hy : ok y := ⟨f x + 1, x, spec x hx, adj⟩
      obtain ⟨c, xc, yc⟩ := adj
      exact least x _ ⟨y, spec y hy, c, yc, xc⟩
    · rw [show f x = 0 from dite_eq_right hx]
      exact Nat.zero_le _
  have path (d : ℕ) (z : I) (h : walk w a d z) (eq : f z = d) :
      ∃ (p : Fin (d+1) → I) (q : Fin d → J),
        p 0 = a ∧ p (Fin.last d) = z ∧ chain w p q ∧ ∀ i, f (p i) = i.val := by
    induction d generalizing z with
    | zero =>
      refine ⟨fun _ ↦ z, Fin.elim0, h, rfl, fun i ↦ Fin.elim0 i, ?_⟩
      intro i
      exact eq.trans (by omega)
    | succ d ih =>
      obtain ⟨y, prev, c, yc, zc⟩ := h
      have dist : f y = d := by
        have low := bound z y ⟨c, zc, yc⟩
        have up := least y d prev
        omega
      obtain ⟨p, q, first, last, edges, pos⟩ := ih y prev dist
      let P : Fin (d+1+1) → I := Fin.snoc p z
      let Q : Fin (d+1) → J := Fin.snoc q c
      have old (i : Fin (d+1)) : P i.castSucc = p i := Fin.snoc_castSucc ..
      have endP : P (Fin.last (d+1)) = z := Fin.snoc_last ..
      refine ⟨P, Q, (old 0).trans first, endP, ?_, ?_⟩
      · intro i
        cases i using Fin.lastCases with
        | last =>
          change w (P (Fin.last d).castSucc) (Q (Fin.last d)) ∧
            w (P (Fin.last (d+1))) (Q (Fin.last d))
          rw [old, last, endP, show Q (Fin.last d) = c from Fin.snoc_last ..]
          exact ⟨yc, zc⟩
        | cast i =>
          change w (P i.castSucc.castSucc) (Q i.castSucc) ∧ w (P i.succ.castSucc) (Q i.castSucc)
          rw [old, old, show Q i.castSucc = q i from Fin.snoc_castSucc ..]
          exact edges i
      · intro i
        cases i using Fin.lastCases with
        | last => rw [endP]; exact eq
        | cast i => rw [old]; exact pos i
  have hb : ok b := by
    induction reach with
    | refl => exact ⟨0, rfl⟩
    | @tail x y _ adj ih =>
      obtain ⟨d, hd⟩ := ih
      exact ⟨d+1, x, hd, adj⟩
  obtain ⟨p, q, first, last, edges, pos⟩ := path (f b) b (spec b hb) rfl
  exact ⟨f b, p, q, f, first, last, edges, pos, bound⟩

end GroupOptimization.GeneralDeltaIP.Jump
