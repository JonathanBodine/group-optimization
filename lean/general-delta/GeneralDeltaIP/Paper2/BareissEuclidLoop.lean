import GeneralDeltaIP.Paper2.BareissEuclidean

/-! # The Euclidean while loop on a pair of columns -/

namespace GroupOptimization.GeneralDeltaIP.Paper.S2.Bareiss.Completion

variable {r n b s : ℕ} {Q : Grid r n} {S : State r n} {i : Fin r} {j : Fin n}
  {h : r ≤ n} {x y : ℤ}

structure Cleared (Q : Grid r n) (h : r ≤ n) (i : Fin r) (b : ℕ) (S : State r n)
    (j : Fin n) (T : State r n) : Prop extends Live Q h i b T where
  zero : T.A i j = 0
  away : ∀ k, k ≠ place h i → k ≠ j → T.A i k = S.A i k

theorem euclid_ok {x y : ℤ} {S : State r n} {s : ℕ} (a : Live Q h i b S) (hj : j < place h i)
    (hx : S.A i (place h i) = x) (hy : S.A i j = y) (yn : 0 ≤ y) (u : Small S s) :
    let e := euclid (place h i) j x y S
    Cleared Q h i b S j e.val ∧ Advance e s (work n b * (potential x y + 1)) := by
  have hn : 1 ≤ n := by omega
  have xn : 0 ≤ x := hx ▸ a.pos
  have xb : x.natAbs ≤ 2^b := hx ▸ a.row _
  have xs : x.natAbs ≤ 2^s := hx ▸ u.data i _
  have ys : y.natAbs ≤ 2^s := hy ▸ u.data i _
  have z := Run.sub_cost ys ys (by simp)
  have test := Run.lt_cost (x := (Run.sub y y).val) (by change (y-y).natAbs ≤ _; simp) ys
  have wm := work_min n b
  rw [euclid]
  dsimp only
  by_cases yp : 0 < y
  · have e : (Run.lt (Run.sub y y).val y).val = true := by
      change decide (y-y < y) = true
      simpa using yp
    rw [dite_eq_left e]
    obtain ⟨live,x',y',away⟩ := a.rotate hj hx hy yp
    have d := div_cost yp xs ys
    have q := (Int.natAbs_ediv_le_natAbs x y).trans xb
    have step := change_cost h hn u (exchange_cost (place h i) j q s)
    obtain ⟨rec,ct⟩ := euclid_ok live hj x' y' (Int.emod_nonneg x yp.ne') step.small
    refine ⟨⟨rec.toLive,rec.zero,?_⟩,
      ((((step.seq ct).pre d).pre (Run.control_cost 8 ())).pre test).pre z |>.mono ?_⟩
    · intro k hp hk
      exact (rec.away k hp hk).trans (away k hp hk)
    have dec := Nat.mul_le_mul_left (work n b) (descent xn yp)
    change work n b * (potential y (x%y)+1) ≤ work n b * potential x y at dec
    rw [Nat.mul_add (work n b) (potential x y),Nat.mul_one]
    unfold work updateWork at *
    omega
  have e : (Run.lt (Run.sub y y).val y).val ≠ true := by
    change decide (y-y < y) ≠ true
    simpa using yp
  rw [dite_eq_right e]
  refine ⟨⟨a,hy.trans (by omega),fun _ _ _ ↦ rfl⟩,
    ((((Advance.skip 4 u).pre (Run.control_cost 8 ())).pre test).pre z).mono ?_⟩
  rw [Nat.mul_add,Nat.mul_one]
  omega
termination_by y.natAbs
decreasing_by
  exact Int.natAbs_lt_natAbs_of_nonneg_of_lt (Int.emod_nonneg x yp.ne')
    (Int.emod_lt_of_pos x yp)

theorem merge_ok (a : Live Q h i b S) (hj : j < place h i) (u : Small S s) :
    let e := merge 0 i (place h i) j S
    Cleared Q h i b S j e.val ∧ Advance e s (work n b * (2*b + 5)) := by
  have norm := normalize_cost h (by omega) u i j b
  obtain ⟨l,pos,eq⟩ := a.norm hj
  obtain ⟨d,cost⟩ := euclid_ok l hj rfl rfl pos norm.small
  refine ⟨⟨d.toLive,d.zero,fun k hp hk ↦ (d.away k hp hk).trans (eq k hk)⟩,
    (norm.seq cost).mono ?_⟩
  have le := potential_le (l.row (place h i)) (l.row j)
  rw [Nat.add_comm,← Nat.mul_succ]
  exact Nat.mul_le_mul_left _ (Nat.succ_le_succ (Nat.succ_le_succ le))

end GroupOptimization.GeneralDeltaIP.Paper.S2.Bareiss.Completion
