-- Trimmed from upstream commit 6b9cb9dd for this release.
module

public import GraphMinor.Compute.TwoPathsCyc

/-!
# Chords of the cycle that join two vertices that are apart

Line 2 of Algorithm 5.1 (Humeau and Pous, page 22) needs a `C`-path between two vertices of `C`
that are not consecutive. The shortest such paths are *chords*: edges `x y` of `H` with `x, y ∈ C`
apart on `C`. The program `chordScan` looks at every edge at every vertex of the cycle and stops
looking once it has found such a chord; it writes the chord into registers `rPx`, `rPy`, writes
`n` into `rPu0` (to say that the path is a single edge) and sets `rFound` to `1`
(`chordScan_exec`). Otherwise `rFound` stays `0` and no edge of `H` joins two vertices of `C` that
are apart.

`PairOK` is the result shared with the search of components (`TwoPathsSweep.lean`): either a
chord, or two vertices `u₀, u₁` off the cycle, joined in `H - C`, with `x u₀` and `u₁ y` edges.
-/

@[expose] public section

namespace GraphMinor.Compute.TwoPaths

open SimpleGraph

/-! ### Registers -/

/-- First end of the pair. -/
abbrev rPx : Reg := 78
/-- Second end of the pair. -/
abbrev rPy : Reg := 79
/-- A position just read. -/
abbrev rQ : Reg := 90
/-- Cursor of an adjacency list. -/
abbrev rK2 : Reg := 92
/-- End of an adjacency list. -/
abbrev rHi2 : Reg := 93
/-- A neighbour. -/
abbrev rY : Reg := 94

variable {n : ℕ}

/-! ### Conditions as expressions -/

theorem lt_eval {w : ℕ} {s : State} {A B : Expr} {a b : ℕ} (hA : A.eval w s = some a)
    (hB : B.eval w s = some b) (hw : 1 < 2 ^ w) :
    (Expr.op .lt A B).eval w s = some (if a < b then 1 else 0) := by
  by_cases h : a < b <;>
    simp [Expr.eval, hA, hB, BinOp.eval, BinOp.raw, checkWord, h, hw, show 0 < 2 ^ w by omega]

theorem eq_eval {w : ℕ} {s : State} {A B : Expr} {a b : ℕ} (hA : A.eval w s = some a)
    (hB : B.eval w s = some b) (hw : 1 < 2 ^ w) :
    (Expr.op .eq A B).eval w s = some (if a = b then 1 else 0) := by
  by_cases h : a = b <;>
    simp [Expr.eval, hA, hB, BinOp.eval, BinOp.raw, checkWord, h, hw, show 0 < 2 ^ w by omega]

theorem mul_eval {w : ℕ} {s : State} {A B : Expr} {a b : Prop} [Decidable a] [Decidable b]
    (hA : A.eval w s = some (if a then 1 else 0)) (hB : B.eval w s = some (if b then 1 else 0))
    (hw : 1 < 2 ^ w) :
    (Expr.op .mul A B).eval w s = some (if a ∧ b then 1 else 0) := by
  by_cases ha : a <;> by_cases hb : b <;>
    simp [Expr.eval, hA, hB, BinOp.eval, BinOp.raw, checkWord, ha, hb, hw,
      show 0 < 2 ^ w by omega]

/-- The distance from position `P` to position `Q` around the cycle of length `rk`. -/
def distE (P Q : Expr) : Expr := .op .mod (.op .sub (.op .add Q (.reg rk)) P) (.reg rk)

/-- `1` when position `Q` and position `P` are apart, else `0`. -/
def apartE (P Q : Expr) : Expr :=
  .op .mul (.op .lt (.const 1) (distE P Q)) (.op .lt (distE P Q) (.op .sub (.reg rk) (.const 1)))

theorem apartE_eval {w : ℕ} {s : State} {P Q : Expr} {p q k : ℕ} (hP : P.eval w s = some p)
    (hQ : Q.eval w s = some q) (hk : s.regs rk = k) (hk0 : 0 < k) (hqk : q + k < 2 ^ w)
    (hw : 1 < 2 ^ w) :
    (apartE P Q).eval w s = some (if Apart k q p then 1 else 0) := by
  have hkw' : k < 2 ^ w := by omega
  have hw0 : w ≠ 0 := by rintro rfl; simp at hw
  have hkw : (Expr.reg rk).eval w s = some k := by simp [checkWord, hk, hkw']
  have hadd : (Expr.op .add Q (.reg rk)).eval w s = some (q + k) := by
    simp [Expr.eval, hQ, hk, hkw', BinOp.eval, BinOp.raw, checkWord, hqk]
  have hsub : (Expr.op .sub (.op .add Q (.reg rk)) P).eval w s = some (q + k - p) := by
    simp [Expr.eval, hQ, hk, hkw', hqk, hP, BinOp.eval, BinOp.raw, checkWord,
      show q + k - p < 2 ^ w by omega]
  have hd : (distE P Q).eval w s = some (cdist k q p) := by
    have hm : (q + k - p) % k < 2 ^ w := lt_trans (Nat.mod_lt _ hk0) hkw'
    simp [distE, Expr.eval, hQ, hk, hkw', hqk, hP, BinOp.eval, BinOp.raw, checkWord, cdist,
      Nat.ne_of_gt hk0, hm, show q + k - p < 2 ^ w by omega]
  have h1 : (Expr.const 1).eval w s = some 1 := by simp [checkWord, hw]
  have hk1 : (Expr.op .sub (.reg rk) (.const 1)).eval w s = some (k - 1) := by
    simp [Expr.eval, hk, hkw', hw0, hw, BinOp.eval, BinOp.raw, checkWord,
      show k - 1 < 2 ^ w by omega]
  exact mul_eval (lt_eval h1 hd hw) (lt_eval hd hk1 hw) hw

/-! ### The pair -/

/-! ### The program -/

/-- The array of positions of `T`. -/
def posArr (T : List (Fin n)) : List ℕ :=
  List.ofFn (fun x : Fin n => if x ∈ T then T.idxOf x + 1 else 0)

/-- What the chord scan needs of the state it starts from. -/
structure ChordPre (H : SimpleGraph (Fin n)) (lists : Fin n → List ℕ) (T : List (Fin n))
    (s : State) : Prop where
  adj : IsAdjList H aStart aEnd aEnt lists s
  cyc : s.arrs aCyc = T.map Fin.val
  pos : s.arrs aPos = posArr T
  k : s.regs rk = T.length
  n : s.regs 40 = n

theorem pos_le {T : List (Fin n)} {y : Fin n} (hy : y ∈ T) : T.idxOf y + 1 ≤ T.length := by
  have := List.idxOf_lt_length_iff.mpr hy
  omega



theorem sum_range_getD (f : ℕ → ℕ) : ∀ l : List ℕ,
    ∑ i ∈ Finset.range l.length, f (l.getD i 0) = (l.map f).sum
  | [] => by simp
  | a :: l => by
    rw [List.length_cons, Finset.sum_range_succ', List.map_cons, List.sum_cons, ← sum_range_getD f l]
    simp [Nat.add_comm]

/-- The degrees of the vertices of `T` add up to at most the number of adjacency entries. -/
theorem sum_deg_cycle_le (lists : Fin n → List ℕ) {T : List (Fin n)} (hT : T.Nodup) :
    ∑ i ∈ Finset.range T.length, degOf lists ((T.map Fin.val).getD i 0) ≤
      totalAdjEntries lists := by
  have h := sum_range_getD (degOf lists) (T.map Fin.val)
  rw [List.length_map] at h
  rw [h]
  exact sum_degOf_le lists (hT.map Fin.val_injective) (by simp)

end GraphMinor.Compute.TwoPaths
