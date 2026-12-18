import GroupOptimization.Recognition.Layout
import GroupOptimization.LinearAlgebra.ArithmeticAlgorithms

/-!
# Total readers for integer tokens

A dimension that controls a loop is clipped to the length of the
remaining token stream. Names used for equality and comparison are
kept at full precision. Every out-of-range read returns zero.
-/

namespace GroupOptimization

open Polyhedra

abbrev GroupSFM.Machine.Value.tokens := GroupSFM.Machine.Value.list
  (fun z : ℤ ↦ GroupSFM.Machine.Value.rat z)

namespace Recognition

abbrev pack (x : List ℚ) := x.map Rat.num

def token (x : List ℤ) (i : ℕ) := x[i]?.getD 0

def name (x : List ℤ) (i : ℕ) := (token x i).natAbs

def count (x : List ℤ) (i : ℕ) := min (name x i) x.length

def names (e : ℕ) (x : List ℤ) (j : Fin e) := name x j.val

def signs (e : ℕ) (x : List ℤ) (j : Fin e) := decide (token x j.val = 1)

def readMatrix (r e : ℕ) (x : List ℤ) : Mat ℤ r e :=
  fun i j ↦ token x (i.val * e + j.val)

variable {e r : ℕ}

theorem token_ofFn (f : Fin e → ℚ) (x : List ℤ) (j : Fin e) :
    token (pack (List.ofFn f) ++ x) j.val = (f j).num := by
  have h : j.val < (pack (List.ofFn f)).length := by simp [pack]
  rw [token, List.getElem?_append_left h, List.getElem?_eq_getElem h]
  simp [pack]

theorem drop_ofFn (f : Fin e → ℚ) (x : List ℤ) :
    (pack (List.ofFn f) ++ x).drop e = x :=
  List.drop_left' (by simp [pack])

theorem names_ofFn (f : Fin e → ℕ) (x : List ℤ) :
    names e (pack (List.ofFn fun i ↦ (f i : ℚ)) ++ x) = f := by
  funext j
  rw [names, name, token_ofFn]
  simp

theorem signs_ofFn (f : Fin e → Bool) (x : List ℤ) :
    signs e (pack (List.ofFn fun i ↦ if f i then (1 : ℚ) else 0) ++ x) = f := by
  funext j
  rw [signs, token_ofFn]
  cases f j <;> simp

theorem matrix_entries (A : Mat ℤ r e) (x : List ℤ) :
    readMatrix r e (pack (TreePaths.entries A) ++ x) = A := by
  ext i j
  have hh := (Fin.mkDivMod i j).isLt
  change e*i.val+j.val < r*e at hh
  have h : i.val*e+j.val < (TreePaths.entries A).length := by
    simpa [TreePaths.entries, Nat.mul_comm i.val e] using hh
  have hp := RationalSolve.rowMajor_at (A.map Int.cast) i j
  change (TreePaths.entries A)[i.val*e+j.val]?.getD 0 = (A i j : ℚ) at hp
  rw [List.getElem?_eq_getElem h, Option.getD_some] at hp
  have hk : i.val*e+j.val < (pack (TreePaths.entries A)).length := by simpa [pack] using h
  rw [readMatrix, token, List.getElem?_append_left hk, List.getElem?_eq_getElem hk,
    Option.getD_some]
  simp only [pack, List.getElem_map, hp, Rat.num_intCast]

end Recognition
end GroupOptimization
