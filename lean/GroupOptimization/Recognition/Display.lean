import GroupOptimization.Recognition.Tokens

/-!
# Parsing the local display

A matrix has a bounded explicit row count. In a graph the vertex
count may greatly exceed the number of slots. We preserve this count
without using it as a loop size. Out-of-range endpoints in a malformed
record are clipped to obtain a typed graph.
-/

namespace GroupOptimization.Recognition

open StarRefinement Polyhedra

variable {e v r : ℕ}

def endpoint (v e : ℕ) (x : List ℤ) (i : Fin e) : Fin (v+1) :=
  ⟨min (name x i.val) v, Nat.lt_succ_of_le (min_le_right ..)⟩

def readGraph (v e : ℕ) (x : List ℤ) : Graph (v+1) e :=
  ⟨endpoint v e x, endpoint v e (x.drop e)⟩

def readDisplay (e : ℕ) (x : List ℤ) : Display e :=
  let q := x.drop 2
  let v := name x 1 - 1
  let G := readGraph v e q
  if token x 0 = 0 then .graphic _ G else
  if token x 0 = 1 then .cographic _ G else
  .matrix (count x 1) (readMatrix (count x 1) e q)

def displayRecord : Display e → List ℚ
  | .graphic v G => [0, (v : ℚ)] ++ IntegerTape.idArray G.tail ++ IntegerTape.idArray G.head
  | .cographic v G => [1, (v : ℚ)] ++ IntegerTape.idArray G.tail ++ IntegerTape.idArray G.head
  | .matrix r A => [2, (r : ℚ)] ++ TreePaths.entries A

theorem endpoint_round (f : Fin e → Fin (v+1)) (x : List ℤ) :
    endpoint v e (pack (IntegerTape.idArray f) ++ x) = f := by
  funext i
  apply Fin.ext
  have h := congrFun (names_ofFn (fun j ↦ (f j).val) x) i
  change min (names e _ i) v = _
  unfold IntegerTape.idArray
  rw [h]
  exact min_eq_left (Nat.le_of_lt_succ (f i).isLt)

theorem graph_round (G : Graph (v+1) e) (x : List ℤ) :
    readGraph v e (pack (IntegerTape.idArray G.tail) ++ pack (IntegerTape.idArray G.head) ++ x) = G := by
  rw [List.append_assoc, readGraph, endpoint_round, IntegerTape.idArray, drop_ofFn, endpoint_round]

theorem rows_bound (A : Mat ℤ r e) (h : 0 < e) :
    r ≤ (pack (TreePaths.entries A)).length := by
  simp only [pack, TreePaths.entries, List.length_map, RationalSolve.length_rowMajor]
  exact Nat.le_mul_of_pos_right r h

theorem display_round (d : Display e) (h : 0 < e) (x : List ℤ) :
    readDisplay e (pack (displayRecord d) ++ x) = d := by
  cases d with
  | graphic v G =>
    cases v with
    | zero => exact Fin.elim0 (G.tail ⟨0,h⟩)
    | succ v =>
      have hn : pack (displayRecord (.graphic _ G)) =
          0 :: (↑(v+1 : ℕ) : ℤ) :: (pack (IntegerTape.idArray G.tail) ++ pack (IntegerTape.idArray G.head)) := by
        simp [pack, displayRecord]
        have hp := Rat.num_natCast (v+1)
        push_cast at hp
        exact hp
      rw [hn]
      change Display.graphic _ (readGraph v e
        (pack (IntegerTape.idArray G.tail) ++ pack (IntegerTape.idArray G.head) ++ x)) = _
      rw [graph_round]
  | cographic v G =>
    cases v with
    | zero => exact Fin.elim0 (G.tail ⟨0,h⟩)
    | succ v =>
      have hn : pack (displayRecord (.cographic _ G)) =
          1 :: (↑(v+1 : ℕ) : ℤ) :: (pack (IntegerTape.idArray G.tail) ++ pack (IntegerTape.idArray G.head)) := by
        simp [pack, displayRecord]
        have hp := Rat.num_natCast (v+1)
        push_cast at hp
        exact hp
      rw [hn]
      change Display.cographic _ (readGraph v e
        (pack (IntegerTape.idArray G.tail) ++ pack (IntegerTape.idArray G.head) ++ x)) = _
      rw [graph_round]
  | matrix r A =>
    have hn : pack (displayRecord (.matrix r A)) = 2 :: (r : ℤ) :: pack (TreePaths.entries A) := by
      norm_num [pack, displayRecord]
    have hr : count ((2 :: (r : ℤ) :: pack (TreePaths.entries A)) ++ x) 1 = r := by
      simp [count, name, token, TreePaths.entries, pack]
      exact (Nat.le_mul_of_pos_right r h).trans (by omega)
    rw [hn]
    let m := count ((2 :: (r : ℤ) :: pack (TreePaths.entries A)) ++ x) 1
    change Display.matrix m (readMatrix m e (pack (TreePaths.entries A) ++ x)) = _
    unfold m
    rw [hr, matrix_entries]

end GroupOptimization.Recognition
