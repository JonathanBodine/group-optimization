import GeneralDeltaChallenges.Readings

/-! # The grounded literal model of signed incidence readings -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Gain

open Finset Matrix Module GroupSFM GroupSFM.Machine GroupConstrainedIP Cap
open scoped Classical

namespace Reading

open Stable.Clause (Literal)
open Stable.Box (act atLit)

abbrev Site (m : ℕ) := Option (Literal (Fin m))

variable {m N : ℕ}

def flip (l : Literal (Fin m)) : Literal (Fin m) := (l.1,!l.2)

def rev : Site m → Site m := Option.map flip

def readAt {H : Type} [Zero H] [Neg H] (x : Fin m → H) : Site m → H
  | none => 0
  | some l => atLit x l

inductive Form : Site m → Site m → (Fin m → ℤ) → Prop
  | zero : Form none none 0
  | one (i : Literal (Fin m)) : Form (some i) none (unit i)
  | two (i j : Literal (Fin m)) (ne : i.1 ≠ j.1) :
      Form (some i) (some j) (unit i + unit j)

structure Drawing (A : Matrix (Fin N) (Fin m) ℤ) where
  first : Fin N → Site m
  second : Fin N → Site m
  row : ∀ e, Form (first e) (second e) (A e)

variable {A : Matrix (Fin N) (Fin m) ℤ} (P : Drawing A)

def Drawing.wire : Wiring (Site m) N where
  rev := rev
  inv := by rintro (_|⟨i,b⟩) <;> simp [rev,flip]
  base := none
  fixed := rfl
  src e := rev (P.second e)
  dst := P.first

def IntegralRead : Prop :=
  ∀ {N m : ℕ} (A : Matrix (Fin N) (Fin m) ℤ) (P : Drawing A) (x : Fin m → ℤ)
    (e : Fin N), (A *ᵥ x) e = readAt x (P.wire.dst e) - readAt x (P.wire.src e)

def Ground : Prop :=
  ∀ {N m : ℕ} (A : Matrix (Fin N) (Fin m) ℤ) (P : Drawing A)
    (R : Matrix (Fin m) (Fin N) ℤ), R * A = 1 → ∃ r, P.wire.Grounded r

def Packing : Prop :=
  ∀ {N m q : ℕ} (A : Matrix (Fin N) (Fin m) ℤ) (P : Drawing A),
    Stable.Clause.Packing (physical A) q → P.wire.graph.Pack univ q

def Kernel : Prop :=
  ∀ {N : ℕ} (B : Chart N) (P : Drawing B.A), B.R * B.A = 1 →
    P.wire.Represents B.proj ∅

end Reading

end GroupOptimization.GeneralDeltaIP.Gain
