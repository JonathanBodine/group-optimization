/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public import HexGramSchmidtMathlib.Int.Swap
import all HexGramSchmidtMathlib.Int.Swap

public section

namespace Hex
namespace GramSchmidt
namespace Int
/-! # Row-add determinant helper lemmas -/

/-- Entry-level expansion of the leading Gram matrix, with rows in the
`getElem` normal form. -/
private theorem getElem_leadingGramMatrixInt (b : Matrix Int n m) (t : Nat)
    (ht : t ≤ n) (p q : Fin t) :
    (GramSchmidt.leadingGramMatrixInt b t ht)[p][q] =
      (b[GramSchmidt.liftFinLE p ht]).dotProduct (b[GramSchmidt.liftFinLE q ht]) := by
  show (GramSchmidt.leadingGramMatrixInt b t ht)[p][q] =
    (b.row (GramSchmidt.liftFinLE p ht)).dotProduct (b.row (GramSchmidt.liftFinLE q ht))
  rw [GramSchmidt.leadingGramMatrixInt, Matrix.getElem_ofFn]

/-- Entry-level expansion of `Matrix.rowAdd` for a rectangular matrix. -/
private theorem rowAdd_get_rect {R : Type u} [Mul R] [Add R] {n' m' : Nat}
    (M : Matrix R n' m') (src dst r : Fin n') (c : R) (k : Fin m') :
    (Matrix.rowAdd M src dst c)[r][k] =
      if r = dst then M[dst][k] + c * M[src][k] else M[r][k] :=
  Matrix.getElem_rowAdd M src dst r c k

private theorem foldl_dot_comm_int {n' : Nat} (xs : List (Fin n'))
    (u v : Vector Int n') (accU accV : Int) (hacc : accU = accV) :
    xs.foldl (fun acc i => acc + u[i] * v[i]) accU =
      xs.foldl (fun acc i => acc + v[i] * u[i]) accV := by
  induction xs generalizing accU accV with
  | nil =>
      simp [hacc]
  | cons i xs ih =>
      simp only [List.foldl_cons]
      apply ih
      grind

/-- The dot product of integer vectors is commutative. -/
private theorem dot_comm_int {n' : Nat} (u v : Vector Int n') :
    u.dotProduct v = v.dotProduct u := by
  simpa [Vector.dotProduct, Fin.foldl_eq_finRange_foldl] using
    foldl_dot_comm_int (xs := List.finRange n') (u := u) (v := v)
      (accU := 0) (accV := 0) rfl

/-- A row of `Matrix.rowAdd M src dst c` away from `dst` is unchanged. -/
private theorem rowAdd_row_eq_of_ne {R : Type u} [Mul R] [Add R] {n' m' : Nat}
    (M : Matrix R n' m') (src dst r : Fin n') (c : R) (hr : r.val ≠ dst.val) :
    (Matrix.rowAdd M src dst c)[r] = M[r] := by
  rw [Matrix.rowAdd_eq_set]
  exact Hex.Matrix.setRow_row_ne M dst r _ (fun heq => hr (congrArg Fin.val heq))

/-- Inductive helper for `dot_rowAdd_row_at_left`: distribution along a foldl. -/
private theorem foldl_dot_rowAdd_at {n' m' : Nat}
    (M : Matrix Int n' m') (src dst : Fin n') (c : Int) (w : Vector Int m')
    (xs : List (Fin m')) (acc accX accY : Int) (hacc : acc = accX + c * accY) :
    xs.foldl (fun a i => a + (Matrix.rowAdd M src dst c)[dst][i] * w[i]) acc =
      xs.foldl (fun a i => a + M[dst][i] * w[i]) accX +
        c * xs.foldl (fun a i => a + M[src][i] * w[i]) accY := by
  induction xs generalizing acc accX accY with
  | nil =>
      simpa using hacc
  | cons i xs ih =>
      simp only [List.foldl_cons]
      apply ih
      have hentry : (Matrix.rowAdd M src dst c)[dst][i] = M[dst][i] + c * M[src][i] := by
        rw [rowAdd_get_rect]
        simp
      rw [hentry, hacc]
      grind

/-- Distribute dot product on the left over the row produced by
`Matrix.rowAdd`: at index `dst`, the row is `M[dst] + c * M[src]` componentwise,
so dot with `w` distributes over the sum. -/
private theorem dot_rowAdd_row_at_left {n' m' : Nat}
    (M : Matrix Int n' m') (src dst : Fin n') (c : Int) (w : Vector Int m') :
    ((Matrix.rowAdd M src dst c)[dst]).dotProduct w =
      M[dst].dotProduct w + c * M[src].dotProduct w := by
  simp only [Vector.dotProduct]
  exact foldl_dot_rowAdd_at M src dst c w (List.finRange m')
    0 0 0 (by show (0 : Int) = 0 + c * 0; grind)

/-- Symmetric form: dot product on the right with the modified row. -/
private theorem dot_rowAdd_row_at_right {n' m' : Nat}
    (M : Matrix Int n' m') (src dst : Fin n') (c : Int) (w : Vector Int m') :
    w.dotProduct ((Matrix.rowAdd M src dst c)[dst]) =
      w.dotProduct M[dst] + c * w.dotProduct M[src] := by
  rw [dot_comm_int w, dot_rowAdd_row_at_left, dot_comm_int w M[dst], dot_comm_int w M[src]]

/-- Determinant-level pivot identity for scaled Gram-Schmidt coefficients under
an elementary row addition. In the Cramer matrix computing `nu[k,j]`, replacing
row `k` by `row k + c * row j` changes the replaced last column linearly: the
new determinant is the old Cramer determinant plus `c` times the leading Gram
determinant. This formulation does not require the rational coefficient
denominator to be nonzero. -/
theorem scaledCoeffMatrix_rowAdd_pivot_det
    (b : Matrix Int n m) (j k : Fin n) (hjk : j.val < k.val) (c : Int) :
    Matrix.det (GramSchmidt.scaledCoeffMatrix (Matrix.rowAdd b j k c) k j hjk) =
      Matrix.det (GramSchmidt.scaledCoeffMatrix b k j hjk) +
        c * Matrix.det
          (GramSchmidt.leadingGramMatrixInt b (j.val + 1) (Nat.succ_le_of_lt j.isLt)) := by
  let t := j.val + 1
  let ht : t ≤ n := Nat.succ_le_of_lt j.isLt
  let last : Fin t := ⟨j.val, Nat.lt_succ_self j.val⟩
  let M := GramSchmidt.leadingGramMatrixInt b t ht
  let oldCol : Fin t → Int := fun p =>
    (b.row (GramSchmidt.liftFinLE p ht)).dotProduct (b.row k)
  let gramCol : Fin t → Int := fun p =>
    (b.row (GramSchmidt.liftFinLE p ht)).dotProduct (b.row j)
  have hnew :
      GramSchmidt.scaledCoeffMatrix (Matrix.rowAdd b j k c) k j hjk =
        Matrix.setCol M last (fun p => oldCol p + c * gramCol p) := by
    apply Hex.Matrix.ext_getElem
    intro p qf
    have hp_ne : (GramSchmidt.liftFinLE p ht).val ≠ k.val := by
      exact Nat.ne_of_lt (Nat.lt_of_lt_of_le p.isLt (Nat.succ_le_iff.mp hjk))
    have hp_row :
        (Matrix.rowAdd b j k c)[GramSchmidt.liftFinLE p ht] =
          b[GramSchmidt.liftFinLE p ht] :=
      rowAdd_row_eq_of_ne b j k (GramSchmidt.liftFinLE p ht) c hp_ne
    by_cases hqj : qf.val = j.val
    · have hqNat : qf.val = j.val := hqj
      have hq_last : qf = last := Fin.ext hqj
      simp only [GramSchmidt.scaledCoeffMatrix, Hex.Matrix.getElem_setCol,
        Hex.Matrix.getElem_ofFn, hqNat, ite_true]
      rw [ite_eq_left hq_last]
      simp only [Matrix.row]
      change ((Matrix.rowAdd b j k c)[GramSchmidt.liftFinLE p ht]).dotProduct
          ((Matrix.rowAdd b j k c)[k]) =
        oldCol p + c * gramCol p
      rw [hp_row]
      change (b.row (GramSchmidt.liftFinLE p ht)).dotProduct
          ((Matrix.rowAdd b j k c)[k]) =
        oldCol p + c * gramCol p
      exact dot_rowAdd_row_at_right b j k c (b.row (GramSchmidt.liftFinLE p ht))
    · have hq_ne_last : qf ≠ last := by
        intro h
        exact hqj (congrArg Fin.val h)
      have hqNat : qf.val ≠ j.val := hqj
      have hq_ne_k : (GramSchmidt.liftFinLE qf ht).val ≠ k.val := by
        exact Nat.ne_of_lt (Nat.lt_of_lt_of_le qf.isLt (Nat.succ_le_iff.mp hjk))
      have hq_row :
          (Matrix.rowAdd b j k c)[GramSchmidt.liftFinLE qf ht] =
            b[GramSchmidt.liftFinLE qf ht] :=
        rowAdd_row_eq_of_ne b j k (GramSchmidt.liftFinLE qf ht) c hq_ne_k
      simp only [GramSchmidt.scaledCoeffMatrix, Hex.Matrix.getElem_setCol,
        Hex.Matrix.getElem_ofFn, ite_eq_right hqNat]
      rw [ite_eq_right hq_ne_last]
      simp only [Matrix.row, ← Hex.Matrix.getElem_eq_getRow]
      rw [hp_row, hq_row]
      show _ = (GramSchmidt.leadingGramMatrixInt b t ht)[p][qf]
      rw [getElem_leadingGramMatrixInt]
  have hold :
      GramSchmidt.scaledCoeffMatrix b k j hjk =
        Matrix.setCol M last oldCol := by
    apply Hex.Matrix.ext_getElem
    intro p qf
    by_cases hqj : qf.val = j.val
    · have hqNat : qf.val = j.val := hqj
      have hq_last : qf = last := Fin.ext hqj
      simp only [GramSchmidt.scaledCoeffMatrix, Hex.Matrix.getElem_setCol,
        Hex.Matrix.getElem_ofFn, hqNat, ite_true]
      rw [ite_eq_left hq_last]
    · have hq_ne_last : qf ≠ last := by
        intro h
        exact hqj (congrArg Fin.val h)
      have hqNat : qf.val ≠ j.val := hqj
      simp only [GramSchmidt.scaledCoeffMatrix, Hex.Matrix.getElem_setCol,
        Hex.Matrix.getElem_ofFn, ite_eq_right hqNat]
      rw [ite_eq_right hq_ne_last]
      show _ = (GramSchmidt.leadingGramMatrixInt b t ht)[p][qf]
      rw [getElem_leadingGramMatrixInt]
      rfl
  have hgram :
      Matrix.setCol M last gramCol = M := by
    apply Hex.Matrix.ext_getElem
    intro p qf
    by_cases hq_last : qf = last
    · have hq_lift : GramSchmidt.liftFinLE qf ht = j := by
        apply Fin.ext
        show (qf : Nat) = (j : Nat)
        have hval := congrArg Fin.val hq_last
        simpa [last] using hval
      simp only [M, gramCol, GramSchmidt.leadingGramMatrixInt, Hex.Matrix.getElem_setCol,
        Hex.Matrix.getElem_ofFn]
      rw [ite_eq_left hq_last, hq_lift]
    · simp only [M, gramCol, GramSchmidt.leadingGramMatrixInt, Hex.Matrix.getElem_setCol,
        Hex.Matrix.getElem_ofFn]
      rw [ite_eq_right hq_last]
  calc
    Matrix.det (GramSchmidt.scaledCoeffMatrix (Matrix.rowAdd b j k c) k j hjk)
        = Matrix.det (Matrix.setCol M last (fun p => oldCol p + c * gramCol p)) := by
          rw [hnew]
    _ = Matrix.det (Matrix.setCol M last oldCol) +
          Matrix.det (Matrix.setCol M last (fun p => c * gramCol p)) := by
          rw [Matrix.det_setCol_add]
    _ = Matrix.det (Matrix.setCol M last oldCol) +
          c * Matrix.det (Matrix.setCol M last gramCol) := by
          rw [Matrix.det_setCol_smul]
    _ = Matrix.det (GramSchmidt.scaledCoeffMatrix b k j hjk) +
          c * Matrix.det
            (GramSchmidt.leadingGramMatrixInt b (j.val + 1) (Nat.succ_le_of_lt j.isLt)) := by
          rw [← hold, hgram]

/-- When the modified row index `k` lies outside the leading `t`-prefix
(`t ≤ k.val`), the leading Gram matrix of `Matrix.rowAdd b j k c` agrees with
that of `b`. Internal support lemma for the row-add determinant theorem in
`HexGramSchmidtMathlib.Int`. -/
theorem leadingGramMatrixInt_rowAdd_outside
    (b : Matrix Int n m) (j k : Fin n) (c : Int) (t : Nat) (ht : t ≤ n)
    (hkt : t ≤ k.val) :
    GramSchmidt.leadingGramMatrixInt (Matrix.rowAdd b j k c) t ht =
      GramSchmidt.leadingGramMatrixInt b t ht := by
  -- Prove the matrices agree row-by-row using a stronger row-level identity:
  -- for all r : Fin n with r.val < t, the rows of `rowAdd b j k c` and `b`
  -- agree.
  apply Hex.Matrix.ext_getElem
  intro p q
  have hp_ne : (GramSchmidt.liftFinLE p ht).val ≠ k.val :=
    Nat.ne_of_lt (Nat.lt_of_lt_of_le p.isLt hkt)
  have hq_ne : (GramSchmidt.liftFinLE q ht).val ≠ k.val :=
    Nat.ne_of_lt (Nat.lt_of_lt_of_le q.isLt hkt)
  have hp_eq : (Matrix.rowAdd b j k c)[GramSchmidt.liftFinLE p ht] =
      b[GramSchmidt.liftFinLE p ht] :=
    rowAdd_row_eq_of_ne b j k (GramSchmidt.liftFinLE p ht) c hp_ne
  have hq_eq : (Matrix.rowAdd b j k c)[GramSchmidt.liftFinLE q ht] =
      b[GramSchmidt.liftFinLE q ht] :=
    rowAdd_row_eq_of_ne b j k (GramSchmidt.liftFinLE q ht) c hq_ne
  rw [getElem_leadingGramMatrixInt, getElem_leadingGramMatrixInt, hp_eq, hq_eq]

/-- Entry-level structural identity for the leading Gram matrix of
`Matrix.rowAdd b j k c` when the modified row `k` lies inside the leading
`t`-prefix. The four cases (`p = k.val ∨ p ≠ k.val` × `q = k.val ∨ q ≠ k.val`)
are handled separately. -/
private theorem leadingGramMatrixInt_rowAdd_entry_inside
    (b : Matrix Int n m) (j k : Fin n) (c : Int) (t : Nat) (ht : t ≤ n)
    (hjk : j.val < k.val) (hkt : k.val < t)
    (p q : Fin t) :
    (GramSchmidt.leadingGramMatrixInt (Matrix.rowAdd b j k c) t ht)[p][q] =
      (Matrix.colAdd
          (Matrix.rowAdd (GramSchmidt.leadingGramMatrixInt b t ht)
            ⟨j.val, Nat.lt_trans hjk hkt⟩ ⟨k.val, hkt⟩ c)
          ⟨j.val, Nat.lt_trans hjk hkt⟩ ⟨k.val, hkt⟩ c)[p][q] := by
  -- Abbreviations as Fin t.
  let jt : Fin t := ⟨j.val, Nat.lt_trans hjk hkt⟩
  let kt : Fin t := ⟨k.val, hkt⟩
  -- liftFinLE jt ht = j, liftFinLE kt ht = k as Fin n.
  have hjt_lift : GramSchmidt.liftFinLE jt ht = j := Fin.ext rfl
  have hkt_lift : GramSchmidt.liftFinLE kt ht = k := Fin.ext rfl
  -- The Gram matrix entry as a dot product of integer rows.
  have hM_entry : ∀ (a b' : Fin t),
      (GramSchmidt.leadingGramMatrixInt b t ht)[a][b'] =
        (b[GramSchmidt.liftFinLE a ht]).dotProduct (b[GramSchmidt.liftFinLE b' ht]) := by
    intro a b'
    exact getElem_leadingGramMatrixInt b t ht a b'
  -- LHS is a dot product over `Matrix.rowAdd b j k c` rows.
  have hLHS :
      (GramSchmidt.leadingGramMatrixInt (Matrix.rowAdd b j k c) t ht)[p][q] =
        ((Matrix.rowAdd b j k c)[GramSchmidt.liftFinLE p ht]).dotProduct
          ((Matrix.rowAdd b j k c)[GramSchmidt.liftFinLE q ht]) := by
    exact getElem_leadingGramMatrixInt (Matrix.rowAdd b j k c) t ht p q
  -- RHS: the colAdd-rowAdd entry as a conditional.
  have hRHS :
      (Matrix.colAdd
          (Matrix.rowAdd (GramSchmidt.leadingGramMatrixInt b t ht) jt kt c) jt kt c)[p][q] =
        if q = kt then
          (Matrix.rowAdd (GramSchmidt.leadingGramMatrixInt b t ht) jt kt c)[p][q] +
            c * (Matrix.rowAdd (GramSchmidt.leadingGramMatrixInt b t ht) jt kt c)[p][jt]
        else (Matrix.rowAdd (GramSchmidt.leadingGramMatrixInt b t ht) jt kt c)[p][q] := by
    exact Matrix.getElem_colAdd
      (Matrix.rowAdd (GramSchmidt.leadingGramMatrixInt b t ht) jt kt c) jt kt c p q
  rw [hLHS, hRHS]
  -- Case split on `q = kt` and `p = kt`.
  by_cases hqk : q = kt
  · -- q = kt branch
    rw [ite_eq_left hqk]
    rw [rowAdd_get_rect (GramSchmidt.leadingGramMatrixInt b t ht) jt kt p c q,
        rowAdd_get_rect (GramSchmidt.leadingGramMatrixInt b t ht) jt kt p c jt]
    -- The `b[·]` rewrites for `liftFinLE jt ht` and `liftFinLE kt ht`
    -- give `b[j]` and `b[k]` respectively. These survive even when direct
    -- `rw` fails on motive: we rewrite the matrix row indexings via
    -- `congrArg b.getRow` once and reuse.
    have hbjt_lift : b[GramSchmidt.liftFinLE jt ht] = b[j] :=
      congrArg b.getRow hjt_lift
    have hbkt_lift : b[GramSchmidt.liftFinLE kt ht] = b[k] :=
      congrArg b.getRow hkt_lift
    by_cases hpk : p = kt
    · -- p = kt, q = kt
      have hpn_k : GramSchmidt.liftFinLE p ht = k :=
        Fin.ext (Fin.val_eq_of_eq hpk : p.val = kt.val)
      have hqn_k : GramSchmidt.liftFinLE q ht = k :=
        Fin.ext (Fin.val_eq_of_eq hqk : q.val = kt.val)
      have hrowAdd_p :
          (Matrix.rowAdd b j k c)[GramSchmidt.liftFinLE p ht] =
            (Matrix.rowAdd b j k c)[k] :=
        congrArg (Matrix.rowAdd b j k c).getRow hpn_k
      have hrowAdd_q :
          (Matrix.rowAdd b j k c)[GramSchmidt.liftFinLE q ht] =
            (Matrix.rowAdd b j k c)[k] :=
        congrArg (Matrix.rowAdd b j k c).getRow hqn_k
      rw [hrowAdd_p, hrowAdd_q, dot_rowAdd_row_at_left b j k c ((Matrix.rowAdd b j k c)[k])]
      have hrec_k :
          b[k].dotProduct ((Matrix.rowAdd b j k c)[k]) =
            b[k].dotProduct b[k] + c * b[k].dotProduct b[j] :=
        dot_rowAdd_row_at_right b j k c b[k]
      have hrec_j :
          b[j].dotProduct ((Matrix.rowAdd b j k c)[k]) =
            b[j].dotProduct b[k] + c * b[j].dotProduct b[j] :=
        dot_rowAdd_row_at_right b j k c b[j]
      rw [hrec_k, hrec_j]
      simp only [ite_eq_left hpk]
      rw [hM_entry kt q, hM_entry jt q, hM_entry kt jt, hM_entry jt jt]
      have hb_q : b[GramSchmidt.liftFinLE q ht] = b[k] :=
        congrArg b.getRow hqn_k
      rw [hbjt_lift, hbkt_lift, hb_q]
      have hsym : b[j].dotProduct b[k] = b[k].dotProduct b[j] := dot_comm_int _ _
      rw [hsym]
    · -- p ≠ kt, q = kt
      have hpn_ne : (GramSchmidt.liftFinLE p ht).val ≠ k.val :=
        fun h => hpk (Fin.ext h)
      have hqn_k : GramSchmidt.liftFinLE q ht = k :=
        Fin.ext (Fin.val_eq_of_eq hqk : q.val = kt.val)
      have hrowAdd_q :
          (Matrix.rowAdd b j k c)[GramSchmidt.liftFinLE q ht] =
            (Matrix.rowAdd b j k c)[k] :=
        congrArg (Matrix.rowAdd b j k c).getRow hqn_k
      have hb_q : b[GramSchmidt.liftFinLE q ht] = b[k] :=
        congrArg b.getRow hqn_k
      rw [hrowAdd_q, rowAdd_row_eq_of_ne b j k (GramSchmidt.liftFinLE p ht) c hpn_ne,
        dot_rowAdd_row_at_right b j k c (b[GramSchmidt.liftFinLE p ht])]
      simp only [ite_eq_right hpk]
      rw [hM_entry p q, hM_entry p jt, hbjt_lift, hb_q]
  · -- q ≠ kt branch
    rw [ite_eq_right hqk]
    have hqn_ne : (GramSchmidt.liftFinLE q ht).val ≠ k.val :=
      fun h => hqk (Fin.ext h)
    rw [rowAdd_get_rect (GramSchmidt.leadingGramMatrixInt b t ht) jt kt p c q,
      rowAdd_row_eq_of_ne b j k (GramSchmidt.liftFinLE q ht) c hqn_ne]
    have hbjt_lift : b[GramSchmidt.liftFinLE jt ht] = b[j] :=
      congrArg b.getRow hjt_lift
    have hbkt_lift : b[GramSchmidt.liftFinLE kt ht] = b[k] :=
      congrArg b.getRow hkt_lift
    by_cases hpk : p = kt
    · -- p = kt, q ≠ kt
      have hpn_k : GramSchmidt.liftFinLE p ht = k :=
        Fin.ext (Fin.val_eq_of_eq hpk : p.val = kt.val)
      have hrowAdd_p :
          (Matrix.rowAdd b j k c)[GramSchmidt.liftFinLE p ht] =
            (Matrix.rowAdd b j k c)[k] :=
        congrArg (Matrix.rowAdd b j k c).getRow hpn_k
      rw [hrowAdd_p, dot_rowAdd_row_at_left b j k c (b[GramSchmidt.liftFinLE q ht])]
      simp only [ite_eq_left hpk]
      rw [hM_entry kt q, hM_entry jt q, hbjt_lift, hbkt_lift]
    · -- p ≠ kt, q ≠ kt
      have hpn_ne : (GramSchmidt.liftFinLE p ht).val ≠ k.val :=
        fun h => hpk (Fin.ext h)
      rw [rowAdd_row_eq_of_ne b j k (GramSchmidt.liftFinLE p ht) c hpn_ne]
      simp only [ite_eq_right hpk]
      rw [hM_entry p q]

/-- When the modified row index `k` lies inside the leading `t`-prefix
(`k.val < t`), the leading Gram matrix of `Matrix.rowAdd b j k c` agrees with
the row-and-column-add of the original leading Gram matrix at the lifted
`Fin t` indices `jt`, `kt`. Internal support lemma for the row-add
determinant theorem in `HexGramSchmidtMathlib.Int`. -/
theorem leadingGramMatrixInt_rowAdd_inside
    (b : Matrix Int n m) (j k : Fin n) (c : Int) (t : Nat) (ht : t ≤ n)
    (hjk : j.val < k.val) (hkt : k.val < t) :
    GramSchmidt.leadingGramMatrixInt (Matrix.rowAdd b j k c) t ht =
      Matrix.colAdd
        (Matrix.rowAdd (GramSchmidt.leadingGramMatrixInt b t ht)
          ⟨j.val, Nat.lt_trans hjk hkt⟩ ⟨k.val, hkt⟩ c)
        ⟨j.val, Nat.lt_trans hjk hkt⟩ ⟨k.val, hkt⟩ c := by
  apply Hex.Matrix.ext_getElem
  intro p q
  exact leadingGramMatrixInt_rowAdd_entry_inside b j k c t ht hjk hkt p q

/-- The executable scaled-coefficient pivot entry changes predictably under
an earlier-row addition. This packages the Cramer/Bareiss pivot identity at
the public `scaledCoeffs` level so update callers need not unfold the
underlying determinant identity directly. -/
theorem scaledCoeffs_rowAdd_pivot (b : Matrix Int n m) (j k : Fin n)
    (hjk : j.val < k.val) (c : Int) :
    GramSchmidt.entry (scaledCoeffs (Matrix.rowAdd b j k c)) k j =
      GramSchmidt.entry (scaledCoeffs b) k j +
        c * Int.ofNat (gramDet b (j.val + 1) (Nat.succ_le_of_lt j.isLt)) := by
  have hnew := scaledCoeffs_eq_scaledCoeffMatrix_det
    (b := Matrix.rowAdd b j k c) (i := k) (j := j) hjk
  have hold := scaledCoeffs_eq_scaledCoeffMatrix_det (b := b) (i := k) (j := j) hjk
  have hbridge := scaledCoeffMatrix_rowAdd_pivot_det (b := b) (j := j) (k := k) hjk c
  have hlead := leadingGramMatrixInt_det_eq_gramDet_int
    (b := b) (t := j.val + 1) (ht := Nat.succ_le_of_lt j.isLt)
  calc
    GramSchmidt.entry (scaledCoeffs (Matrix.rowAdd b j k c)) k j =
        Matrix.det (GramSchmidt.scaledCoeffMatrix (Matrix.rowAdd b j k c) k j hjk) := hnew
    _ =
        Matrix.det (GramSchmidt.scaledCoeffMatrix b k j hjk) +
          c * Matrix.det
            (GramSchmidt.leadingGramMatrixInt b (j.val + 1)
              (Nat.succ_le_of_lt j.isLt)) := hbridge
    _ =
        GramSchmidt.entry (scaledCoeffs b) k j +
          c * Int.ofNat (gramDet b (j.val + 1) (Nat.succ_le_of_lt j.isLt)) := by
      rw [← hold, hlead]

/-- Adding a multiple of an earlier row to a later row leaves the leading
Gram determinant unchanged. The hypothesis `j.val < k.val` makes the source
row earlier than the destination row in the basis. -/
theorem gramDet_rowAdd_earlier
    (b : Matrix Int n m) (j k : Fin n) (c : Int) (t : Nat) (ht : t ≤ n)
    (hjk : j.val < k.val) :
    gramDet (Matrix.rowAdd b j k c) t ht = gramDet b t ht := by
  unfold gramDet
  -- Reduce to the underlying Bareiss-determinant equality on `Int`.
  congr 1
  by_cases hkt : k.val < t
  · -- Inside case: bareiss = det, then det_rowAdd / det_colAdd preserve.
    rw [leadingGramMatrixInt_rowAdd_inside b j k c t ht hjk hkt]
    -- Identify `bareiss = det` via Mathlib's `Matrix.det ∘ matrixEquiv`,
    -- composing `bareiss_eq_mathlib_det` with `det_eq.symm` to keep the
    -- executable determinant surface visible to `det_colAdd` / `det_rowAdd`.
    have hbareiss_det : ∀ (M : Hex.Matrix Int t t),
        Hex.Matrix.bareiss M = Hex.Matrix.det M := fun M =>
      (HexMatrixMathlib.bareiss_eq_mathlib_det M).trans
        (HexMatrixMathlib.det_eq M).symm
    rw [hbareiss_det, hbareiss_det]
    -- Indices and inequality between `jt` and `kt` in `Fin t`.
    have hjt_ne_kt : (⟨j.val, Nat.lt_trans hjk hkt⟩ : Fin t) ≠ ⟨k.val, hkt⟩ := by
      intro h
      have hval : (⟨j.val, Nat.lt_trans hjk hkt⟩ : Fin t).val =
          (⟨k.val, hkt⟩ : Fin t).val :=
        congrArg Fin.val h
      exact Nat.ne_of_lt hjk hval
    rw [Matrix.det_colAdd _ _ _ _ hjt_ne_kt, Matrix.det_rowAdd _ _ _ _ hjt_ne_kt]
  · -- Outside case: leading prefix unchanged.
    have hkt' : t ≤ k.val := Nat.le_of_not_lt hkt
    rw [leadingGramMatrixInt_rowAdd_outside b j k c t ht hkt']

/-! # `scaledCoeffs` row-by-row updates under earlier-row addition

The three theorems below package the scaled-coefficient update under
`Matrix.rowAdd b j k c` with `j.val < k.val` at each below-diagonal column
position (left of the pivot, the row that is unchanged when not the
destination, and strictly between the source and the pivot column). They
mirror the pattern of `scaledCoeffs_rowAdd_pivot` and let the
`LLLState.sizeReduceColumn` proof-field discharges in `HexLLL/Basic.lean`
work against `rowAdd` directly, without reaching for the Mathlib-side
`scaledCoeffs_sizeReduce_*` wrappers in `HexGramSchmidt/Update.lean`. -/

private theorem intCast_rat_injective_for_rowAdd {a b : Int}
    (h : (a : Rat) = (b : Rat)) : a = b := by
  have hz : ((a - b : Int) : Rat) = 0 := by
    push_cast
    grind
  have hsub : a - b = 0 := Rat.intCast_eq_zero_iff.mp hz
  omega

private theorem scaledCoeffs_eq_fin_of_lt (b : Matrix Int n m) (i j : Fin n)
    (hji : j.val < i.val) :
    ((GramSchmidt.entry (scaledCoeffs b) i j : Int) : Rat) =
      (gramDet b (j.val + 1) (Nat.succ_le_of_lt j.isLt) : Rat) *
        GramSchmidt.entry (coeffs b) i j := by
  simpa using scaledCoeffs_eq (b := b) i.val j.val i.isLt hji

/-- Under `Matrix.rowAdd b j k c` with `l.val < j.val < k.val`, the
destination-row scaled coefficient at column `l` updates by the linear
combination `(scaledCoeffs b)[k][l] + c * (scaledCoeffs b)[j][l]`. -/
theorem scaledCoeffs_rowAdd_lower (b : Matrix Int n m) (l j k : Fin n)
    (hlj : l.val < j.val) (hjk : j.val < k.val) (c : Int) :
    GramSchmidt.entry (scaledCoeffs (Matrix.rowAdd b j k c)) k l =
      GramSchmidt.entry (scaledCoeffs b) k l +
        c * GramSchmidt.entry (scaledCoeffs b) j l := by
  apply intCast_rat_injective_for_rowAdd
  have hlk : l.val < k.val := Nat.lt_trans hlj hjk
  have hnew := scaledCoeffs_eq_fin_of_lt (b := Matrix.rowAdd b j k c) k l hlk
  have holdk := scaledCoeffs_eq_fin_of_lt (b := b) k l hlk
  have holdj := scaledCoeffs_eq_fin_of_lt (b := b) j l hlj
  have hdet :
      gramDet (Matrix.rowAdd b j k c) (l.val + 1) (Nat.succ_le_of_lt l.isLt) =
        gramDet b (l.val + 1) (Nat.succ_le_of_lt l.isLt) :=
    gramDet_rowAdd_earlier b j k c (l.val + 1)
      (Nat.succ_le_of_lt l.isLt) hjk
  have hcoeff := coeffs_rowAdd_lower (b := b) l j k hlj hjk c
  calc
    ((GramSchmidt.entry (scaledCoeffs (Matrix.rowAdd b j k c)) k l : Int) : Rat)
        =
          (gramDet (Matrix.rowAdd b j k c) (l.val + 1)
              (Nat.succ_le_of_lt l.isLt) : Rat) *
            GramSchmidt.entry (coeffs (Matrix.rowAdd b j k c)) k l := hnew
    _ =
          (gramDet b (l.val + 1) (Nat.succ_le_of_lt l.isLt) : Rat) *
            (GramSchmidt.entry (coeffs b) k l +
              (c : Rat) * GramSchmidt.entry (coeffs b) j l) := by
          rw [hdet, hcoeff]
    _ =
          ((GramSchmidt.entry (scaledCoeffs b) k l +
            c * GramSchmidt.entry (scaledCoeffs b) j l : Int) : Rat) := by
          calc
            (gramDet b (l.val + 1) (Nat.succ_le_of_lt l.isLt) : Rat) *
                (GramSchmidt.entry (coeffs b) k l +
                  (c : Rat) * GramSchmidt.entry (coeffs b) j l)
                =
                  (gramDet b (l.val + 1) (Nat.succ_le_of_lt l.isLt) : Rat) *
                    GramSchmidt.entry (coeffs b) k l +
                    (c : Rat) *
                      ((gramDet b (l.val + 1) (Nat.succ_le_of_lt l.isLt) : Rat) *
                        GramSchmidt.entry (coeffs b) j l) := by
                  grind
            _ =
                  ((GramSchmidt.entry (scaledCoeffs b) k l : Int) : Rat) +
                    (c : Rat) *
                      ((GramSchmidt.entry (scaledCoeffs b) j l : Int) : Rat) := by
                  rw [← holdk, ← holdj]
            _ =
                  ((GramSchmidt.entry (scaledCoeffs b) k l +
                    c * GramSchmidt.entry (scaledCoeffs b) j l : Int) : Rat) := by
                  grind

/-- Under `Matrix.rowAdd b j k c` with `j.val < k.val`, every row of
`scaledCoeffs` other than the destination row `k` is preserved. -/
theorem scaledCoeffs_rowAdd_other_row (b : Matrix Int n m) (j k : Fin n)
    (hjk : j.val < k.val) (c : Int) (i : Fin n) (hik : i ≠ k) :
    (scaledCoeffs (Matrix.rowAdd b j k c)).row i = (scaledCoeffs b).row i := by
  apply Vector.ext
  intro col hcol
  let l : Fin n := ⟨col, hcol⟩
  change GramSchmidt.entry (scaledCoeffs (Matrix.rowAdd b j k c)) i l =
    GramSchmidt.entry (scaledCoeffs b) i l
  by_cases hli : l.val < i.val
  · apply intCast_rat_injective_for_rowAdd
    have hnew := scaledCoeffs_eq_fin_of_lt (b := Matrix.rowAdd b j k c) i l hli
    have hold := scaledCoeffs_eq_fin_of_lt (b := b) i l hli
    have hdet :
        gramDet (Matrix.rowAdd b j k c) (l.val + 1) (Nat.succ_le_of_lt l.isLt) =
          gramDet b (l.val + 1) (Nat.succ_le_of_lt l.isLt) :=
      gramDet_rowAdd_earlier b j k c (l.val + 1)
        (Nat.succ_le_of_lt l.isLt) hjk
    have hrow := coeffs_rowAdd_other_row (b := b) j k c hjk i hik
    have hcoeff :
        GramSchmidt.entry (coeffs (Matrix.rowAdd b j k c)) i l =
          GramSchmidt.entry (coeffs b) i l := by
      have hget := congrArg (fun row => row[l]) hrow
      simpa [GramSchmidt.entry] using hget
    calc
      ((GramSchmidt.entry (scaledCoeffs (Matrix.rowAdd b j k c)) i l : Int) : Rat)
          =
            (gramDet (Matrix.rowAdd b j k c) (l.val + 1)
                (Nat.succ_le_of_lt l.isLt) : Rat) *
              GramSchmidt.entry (coeffs (Matrix.rowAdd b j k c)) i l := hnew
      _ =
            (gramDet b (l.val + 1) (Nat.succ_le_of_lt l.isLt) : Rat) *
              GramSchmidt.entry (coeffs b) i l := by
            rw [hdet, hcoeff]
      _ = ((GramSchmidt.entry (scaledCoeffs b) i l : Int) : Rat) := hold.symm
  · by_cases hil : i = l
    · subst l
      rw [← hil, scaledCoeffs_diag, scaledCoeffs_diag]
      exact congrArg Int.ofNat
        (gramDet_rowAdd_earlier b j k c (i.val + 1)
          (Nat.succ_le_of_lt i.isLt) hjk)
    · have hilv : i.val < l.val := by
        have hle : i.val ≤ l.val := Nat.le_of_not_lt hli
        exact Nat.lt_of_le_of_ne hle (fun h => hil (Fin.ext h))
      rw [scaledCoeffs_upper (Matrix.rowAdd b j k c) i.val l.val i.isLt l.isLt hilv,
        scaledCoeffs_upper b i.val l.val i.isLt l.isLt hilv]

/-- Under `Matrix.rowAdd b j k c` with `j.val < l.val < k.val`, the
destination-row scaled coefficient at column `l` between the source column
and the pivot is preserved. -/
theorem scaledCoeffs_rowAdd_above_pivot (b : Matrix Int n m) (j k : Fin n)
    (hjk : j.val < k.val) (c : Int) (l : Fin n)
    (hjl : j.val < l.val) (hlk : l.val < k.val) :
    GramSchmidt.entry (scaledCoeffs (Matrix.rowAdd b j k c)) k l =
      GramSchmidt.entry (scaledCoeffs b) k l := by
  apply intCast_rat_injective_for_rowAdd
  have hnew := scaledCoeffs_eq_fin_of_lt (b := Matrix.rowAdd b j k c) k l hlk
  have hold := scaledCoeffs_eq_fin_of_lt (b := b) k l hlk
  have hdet :
      gramDet (Matrix.rowAdd b j k c) (l.val + 1) (Nat.succ_le_of_lt l.isLt) =
        gramDet b (l.val + 1) (Nat.succ_le_of_lt l.isLt) :=
    gramDet_rowAdd_earlier b j k c (l.val + 1)
      (Nat.succ_le_of_lt l.isLt) hjk
  have hcoeff := coeffs_rowAdd_above_pivot (b := b) j l k hjl hlk c
  calc
    ((GramSchmidt.entry (scaledCoeffs (Matrix.rowAdd b j k c)) k l : Int) : Rat)
        =
          (gramDet (Matrix.rowAdd b j k c) (l.val + 1)
              (Nat.succ_le_of_lt l.isLt) : Rat) *
            GramSchmidt.entry (coeffs (Matrix.rowAdd b j k c)) k l := hnew
    _ =
          (gramDet b (l.val + 1) (Nat.succ_le_of_lt l.isLt) : Rat) *
            GramSchmidt.entry (coeffs b) k l := by
          rw [hdet, hcoeff]
    _ = ((GramSchmidt.entry (scaledCoeffs b) k l : Int) : Rat) := hold.symm

/-! # Determinant-backed independence

These determinant-positivity lemmas for `gramDet` live in
`HexGramSchmidtMathlib` because their proofs identify `gramDet` with the
Leibniz determinant of the leading Gram matrix via the composition of
`HexMatrixMathlib.bareiss_eq_mathlib_det` and `HexMatrixMathlib.det_eq.symm`
(packaged here as `leadingGramMatrixInt_det_eq_gramDet_int`). Callers that
already have a determinant lemma for a special matrix family can produce the
public `independent` predicate stated over Mathlib-free computed data. -/

private theorem gramDet_pos_of_det_positive (b : Matrix Int n m)
    (hdet : ∀ (k : Nat) (hk : k ≤ n), 0 < k →
      0 < Matrix.det (Matrix.principalSubmatrix (Matrix.gramMatrix b) k hk))
    (k : Nat) (hk : k ≤ n) (hk' : 0 < k) :
    0 < gramDet b k hk := by
  cases k with
  | zero =>
      omega
  | succ r =>
      have hsub :
          0 < Matrix.det (Matrix.principalSubmatrix (Matrix.gramMatrix b) (r + 1) hk) :=
        hdet (r + 1) hk (Nat.succ_pos r)
      have hsub_eq :
          Matrix.principalSubmatrix (Matrix.gramMatrix b) (r + 1) hk =
            GramSchmidt.leadingGramMatrixInt b (r + 1) hk :=
        (GramSchmidt.leadingGramMatrixInt_eq_principalSubmatrix_gram b (r + 1) hk).symm
      have hdet_pos :
          0 < Matrix.det (GramSchmidt.leadingGramMatrixInt b (r + 1) hk) := by
        simpa [hsub_eq] using hsub
      have hdet_nat :
          Matrix.det (GramSchmidt.leadingGramMatrixInt b (r + 1) hk) =
            Int.ofNat (gramDet b (r + 1) hk) :=
        leadingGramMatrixInt_det_eq_gramDet_int b (r + 1) hk
      have hnat_int : 0 < Int.ofNat (gramDet b (r + 1) hk) := by
        simpa [hdet_nat] using hdet_pos
      exact Int.ofNat_lt.mp hnat_int

/-- A determinant-positive leading-Gram-prefix proof induces the executable
`gramDet` independence predicate. This is useful for callers that already
have determinant lemmas for special matrix families, while keeping the public
predicate stated over Mathlib-free computed data. -/
theorem independent_of_det_positive (b : Matrix Int n m)
    (hdet : ∀ (k : Nat) (hk : k ≤ n), 0 < k →
      0 < Matrix.det (Matrix.principalSubmatrix (Matrix.gramMatrix b) k hk)) :
    independent b := by
  intro k
  exact gramDet_pos_of_det_positive b hdet (k.val + 1) (Nat.succ_le_of_lt k.isLt)
    (Nat.succ_pos k.val)

/-! # Singular-prefix zero propagation for the Gram-Bareiss surface

When the no-pivot Bareiss loop on a Gram matrix records a singular step at
index `s`, the `(s+1)`-leading Gram prefix has zero determinant. By the
multiplicative succession `gramSchmidtNormProduct_succ`, the same vanishing
propagates to every larger prefix. This is the singular branch of the
`gramDetVecEntry_eq_principalSubmatrix_bareiss` placeholder. -/

end Int
end GramSchmidt
end Hex
