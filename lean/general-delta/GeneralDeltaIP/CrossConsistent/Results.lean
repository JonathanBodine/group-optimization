import GeneralDeltaChallenges.CrossObservations
import GeneralDeltaChallenges.SampleLists

/-! # Realizing a finite timed pattern on arbitrarily many copies -/

namespace GroupOptimization.GeneralDeltaIP.Cross

open Filter Border Timed Sample

theorem consistentOf (ls : Sample.Lists) : Consistent := by
  intro X V W R C S T G D p q P obs I J _ _ a b x y k
  let bit (i : I) (j : J) := decide (y j ≤ x i)
  have single : ∀ᶠ z in G.one, admissible (D z) ∧
      (∀ i, (D z).out (p (a i) z) = P.inner.out (a i)) ∧
      (∀ j, (D z).feed (q (b j) z) = P.inner.feed (b j)) ∧
      ∀ i j, reading (D z) (p (a i) z) (q (b j) z) (bit i j) =
        reading P.inner (a i) (b j) (bit i j) := by
    exact obs.good.and ((eventually_all.mpr fun i ↦ obs.out (a i)).and
      ((eventually_all.mpr fun j ↦ obs.feed (b j)).and
        (eventually_all.mpr fun i ↦ eventually_all.mpr fun j ↦ obs.diag (a i) (b j) (bit i j))))
  have pairs : ∀ᶠ z : X × X in G.pair, D z.1 = D z.2 ∧ ∀ i j,
      reading (D z.1) (p (a i) z.1) (q (b j) z.2) (bit i j) = P.upper (a i) (b j) ∧
      reading (D z.2) (p (a i) z.2) (q (b j) z.1) (bit i j) = P.lower (a i) (b j) := by
    exact obs.same.and (eventually_all.mpr fun i ↦ eventually_all.mpr fun j ↦
      (obs.above (a i) (b j) (bit i j)).and (obs.below (a i) (b j) (bit i j)))
  obtain ⟨f,one,two⟩ := ls G single pairs (k+1)
  have same (u) : D (f 0) = D (f u) := by
    rcases (Fin.zero_le u).eq_or_lt with eq | lt
    · rw [eq]
    exact (two _ _ lt).1
  let rows (u : Fin (k+1) × I) := p (a u.2) (f u.1)
  let cols (v : Fin (k+1) × J) := q (b v.2) (f v.1)
  have eq : table (D (f 0)) rows cols (x ∘ Prod.snd) (y ∘ Prod.snd) =
      tile (sample P a b x y) (k+1) := by
    apply Chart.mk.injEq _ _ _ _ _ _ |>.mpr
    refine ⟨?_,?_,?_⟩
    · funext ⟨u,i⟩ ⟨v,j⟩
      rw [same u]
      change reading (D (f u)) (p (a i) (f u)) (q (b j) (f v)) (bit i j) =
        if u < v then P.upper (a i) (b j) else if v < u then P.lower (a i) (b j)
        else reading P.inner (a i) (b j) (bit i j)
      split
      · next lt => exact ((two _ _ lt).2 i j).1
      · next notLt =>
          split
          · next gt => exact ((two _ _ gt).2 i j).2
          · next notGt =>
              rw [le_antisymm (le_of_not_gt notGt) (le_of_not_gt notLt)]
              exact (one v).2.2.2 i j
    · funext ⟨u,i⟩
      rw [same u]
      exact (one u).2.1 i
    · funext ⟨v,j⟩
      rw [same v]
      exact (one v).2.2.1 j
  refine ⟨k+1,Nat.le_succ _,?_⟩
  rw [← eq]
  exact (one 0).1 _ _ _ _

end GroupOptimization.GeneralDeltaIP.Cross
