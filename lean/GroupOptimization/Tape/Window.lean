import GroupOptimization.Tape.Tables
import GroupOptimization.Statements.TreePaths

/-!
# Finite views of an unbounded work tape

With r steps remaining, retain just the 2r+1 cells around each
current head. A move translates the next window wholly into the
previous one. This avoids encoding any absolute work-tape addresses.
-/

namespace GroupOptimization.GroupSFM.Machine.Tape

open Turing

abbrev State (k q : ℕ) (xs : List Bool) := Cfg k Bool (Fin q) xs
abbrev Key (k q : ℕ) := Option (Fin q) × Option Bool × (Fin k → Option Bool)

variable {k q : ℕ} {xs : List Bool}

def symbol : Option Bool → ℕ
  | none => 0
  | some false => 1
  | some true => 2

def label : Option (Fin q) → ℕ
  | none => 0
  | some i => i.val + 1

theorem symbol_le (s : Option Bool) : symbol s ≤ 2 := by
  match s with
  | none | some false | some true => decide

theorem label_le (s : Option (Fin q)) : label s ≤ q := by
  cases s with
  | none => exact Nat.zero_le _
  | some i => exact i.isLt

theorem symbol_injective : Function.Injective symbol := by
  intro a b
  cases a with
  | none => cases b with
    | none => exact fun _ ↦ rfl
    | some b => cases b <;> simp [symbol]
  | some a =>
    cases b with
    | none => cases a <;> simp [symbol]
    | some b => cases a <;> cases b <;> simp [symbol]

theorem label_injective : Function.Injective (@label q) := by
  intro a b
  cases a <;> cases b <;> simp [label, Fin.ext_iff]

def key (c : State k q xs) : Key k q :=
  (c.state, c.inputSymbol, c.workTapeSymbols)

def slot (r : ℕ) (f : ℤ → Option Bool) (head : ℤ) : Value :=
  .vec (2*r+1) fun j ↦ .idx (symbol (f (head + j.val - r)))

def view (r : ℕ) (c : State k q xs) : Value :=
  .pair (.pair (.idx (label c.state)) (.idx c.inputPos.val))
    (.pair (.vec k fun i ↦ slot r (c.workTapes i) (c.workTapePos i))
      (.list .bit c.output))

theorem slot_words (r : ℕ) (f : ℤ → Option Bool) (head : ℤ) :
    (slot r f head).words ≤ 4*(2*r+1)+1 := by
  have h := Finset.sum_le_sum (s := Finset.univ)
    (f := fun j : Fin (2*r+1) ↦ symbol (f (head + j.val - r)) + 1)
    (g := fun _ ↦ 3) fun _ _ ↦ Nat.succ_le_succ (symbol_le _)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at h
  simp only [slot, Value.words]
  omega

theorem view_words (r : ℕ) (c : State k q xs) :
    (view r c).words ≤ q + xs.length + k * (4*(2*r+1)+1) + k + 2*c.output.length + 10 := by
  have h := Finset.sum_le_sum (s := Finset.univ)
    (f := fun i ↦ (slot r (c.workTapes i) (c.workTapePos i)).words)
    (g := fun _ ↦ 4*(2*r+1)+1) fun _ _ ↦ slot_words _ _ _
  have hq := label_le c.state
  have hi := c.inputPos.isLt
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at h
  simp only [view, Value.words, Value.list, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
  omega

theorem view_width (r : ℕ) (c : State k q xs) : (view r c).width = 0 := by
  simp [view, slot, Value.list, Value.width]

end GroupOptimization.GroupSFM.Machine.Tape
