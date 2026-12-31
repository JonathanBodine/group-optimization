import GeneralDeltaChallenges.PathClass

/-! # Naming endpoints after projecting onto a bounded set of rows -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.PathClass

open Finset Matrix Module Function
open GroupSFM GroupSFM.Machine GroupConstrainedIP PathCube PathTest BinaryCode PathPlacement
open scoped Classical

variable {r n s t h : ℕ} {F Y : Matrix (Fin r) (Fin n) (ZMod 2)}
    {R : Matrix (Fin s) (Fin n) (ZMod 2)} {B : Finset (Fin r)} {E : Finset (Fin n)}
    {X : Finset (Bits r)} {a c : Fin n → Bits r}

def parts (t : ℕ) := height t + 1

def groups (t : ℕ) := 2^t * (1 + (parts t)^2)

abbrev Name (t : ℕ) := Option (Fin (parts t) × Fin (parts t))

abbrev Table (t : ℕ) := Bits t × Bits (height t) → Name t

def number (t : ℕ) : (Bits t × Name t) ≃ Fin (groups t) :=
  Fintype.equivFinOfCardEq (by
    simp [groups,Name,Bits,ZMod.card,pow_two,add_comm])

def key (t : ℕ) (F : Matrix (Fin r) (Fin n) (ZMod 2))
    (R : Matrix (Fin s) (Fin n) (ZMod 2)) (B : Finset (Fin r)) (j : Fin n) :=
  (color t R j, view t B (F.col j))

def plan (t : ℕ) (F : Matrix (Fin r) (Fin n) (ZMod 2))
    (R : Matrix (Fin s) (Fin n) (ZMod 2)) (B : Finset (Fin r)) (T : Table t) :
    Plan n (groups t) (parts t) where
  inner := {j | T (key t F R B j) = none}
  group j := number t (color t R j, T (key t F R B j))
  left u := ((number t).symm u).2.elim ⟨0,Nat.zero_lt_succ _⟩ Prod.fst
  right u := ((number t).symm u).2.elim ⟨0,Nat.zero_lt_succ _⟩ Prod.snd

def data (t : ℕ) (F : Matrix (Fin r) (Fin n) (ZMod 2))
    (R : Matrix (Fin s) (Fin n) (ZMod 2)) (B : Finset (Fin r))
    (E : Finset (Fin n)) (T : Table t) : Matrix (Fin r) (Fin n) (ZMod 2) :=
  Matrix.of fun i j ↦ if T (key t F R B j) = none then fixCol F R E j i else F i j

def Named (t : ℕ) (Y : Matrix (Fin r) (Fin n) (ZMod 2))
    (B : Finset (Fin r)) (X : Finset (Bits r)) (a c : Fin n → Bits r)
    (name : Bits r → Fin (parts t)) :=
  (∀ j, a j ∈ X ∧ c j ∈ X ∧ c j - a j = Y.col j ∧
    name (keep B (a j)) ≤ name (keep B (c j))) ∧
  Set.InjOn name (projects X B : Set (Bits r))

def tag (B : Finset (Fin r)) (a c : Fin n → Bits r) (name : Bits r → Fin (parts t))
    (j : Fin n) : Name t :=
  if keep B (a j) = keep B (c j) then none else some (name (keep B (a j)),name (keep B (c j)))

def Names : Prop :=
  ∀ {r n t : ℕ} {X : Finset (Bits r)}, Shape univ X →
    ∀ (Y : Matrix (Fin r) (Fin n) (ZMod 2)), (∀ j, link X (Y.col j)) →
    ∀ B : Finset (Fin r), B.card ≤ height t → ∃ a c name, Named t Y B X a c name

def Located : Prop :=
  ∀ {r t : ℕ} {X : Finset (Bits r)}, Shape univ X → ∀ (B : Finset (Fin r))
    (name : Bits r → Fin (parts t)), ∃ f : Fin r → Fin (parts t),
    ∀ x ∈ X, ∀ y ∈ X, keep B x = keep B y →
      supported (Part f (name (keep B x))) (y-x)

end GroupOptimization.GeneralDeltaIP.PathClass
