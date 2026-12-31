import GeneralDeltaChallenges.SignPairs

/-! # Encoding the admitted relative signs by binary equations -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.SignTable

open Finset Matrix Module Function
open GroupSFM GroupSFM.Machine GroupConstrainedIP
open scoped Classical

variable {r n : ℕ} {B : Matrix (Fin r) (Fin n) ℤ} {S : Finset (Fin n)}
    {x y : Fin n → ℤ} {a b j : Fin n}

def write (S : Finset (Fin n)) (v : Fin n → ZMod 2) (j : Fin n) : ℤ :=
  if j ∈ S then (if v j = 0 then 1 else -1) else 0

def trial (B : Matrix (Fin r) (Fin n) ℤ) (S : Finset (Fin n)) (a b : Fin n) (t : ZMod 2) :=
  mask S a b (stack B (write S (Pi.single b t)))

def Test (B : Matrix (Fin r) (Fin n) ℤ) (S : Finset (Fin n)) (a b : Fin n) (t : ZMod 2) :=
  (trial B S a b t).IsTotallyUnimodular

def Relative : Prop :=
  ∀ {r n : ℕ} (B : Matrix (Fin r) (Fin n) ℤ) (S : Finset (Fin n))
    (v : Fin n → ZMod 2), Local B S (write S v) ↔
      ∀ a ∈ S, ∀ b ∈ S, a ≠ b → Test B S a b (v a + v b)

abbrev labels (n : ℕ) := Fin n → Fin n → ZMod 2 → Prop

def obligation (S : Finset (Fin n)) (T : labels n) (a b : Fin n) :=
  a ∈ S ∧ b ∈ S ∧ a ≠ b ∧ ¬ (T a b 0 ∧ T a b 1)

def equation (S : Finset (Fin n)) (T : labels n) (a b : Fin n) : Fin (n+1) → ZMod 2 :=
  if obligation S T a b then
    Pi.single a.succ 1 + Pi.single b.succ 1 + Pi.single 0 (if T a b 0 then 0 else 1)
  else 0

def equations (S : Finset (Fin n)) (T : labels n) : Matrix (Fin (n*n)) (Fin (n+1)) (ZMod 2) :=
  Matrix.of fun i ↦ equation S T (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2

def Admits (S : Finset (Fin n)) (T : labels n) (v : Fin n → ZMod 2) :=
  ∀ a ∈ S, ∀ b ∈ S, a ≠ b → T a b (v a + v b)

def Equations : Prop :=
  ∀ {n : ℕ} (S : Finset (Fin n)) (T : labels n), (∃ x, Admits S T x) →
    ∀ v, Admits S T v ↔ equations S T *ᵥ (Fin.cons 1 v) = 0

end GroupOptimization.GeneralDeltaIP.SignTable
