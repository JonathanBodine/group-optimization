import GeneralDeltaChallenges.PathMarks
import GeneralDeltaChallenges.PathBundleCode
import GeneralDeltaChallenges.TwoChoice

/-! # Independent path tests with two options and shared marks -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.PathSlots

open Finset Matrix Module Function
open GroupSFM GroupSFM.Machine GroupConstrainedIP PathCube PathTest BinaryCode PathMarks
open scoped Classical

structure Trial (r n m : ℕ) where
  allowed : Prop
  U : Matrix (Fin r) (Fin n) (ZMod 2)
  z : Fin m → Bits r

abbrev Task (s r n m : ℕ) := Fin s → Bool → Trial r n m

variable {s r n m k : ℕ} {g : Fin m → Fin k} {T : Task s r n m}
    {b : Fin s → Bool} {x : Fin s → Fin m → Bits r}

def agrees (g : Fin m → Fin k) (z y : Fin m → Bits r) :=
  ∀ j l, g j = g l → y j - y l = z j - z l

def fits (g : Fin m → Fin k) (t : Trial r n m) (y : Fin m → Bits r) :=
  t.allowed ∧ agrees g t.z y ∧ ∃ X : Finset (Bits r),
    Shape univ X ∧ (∀ j, link X (t.U.col j)) ∧ ∀ j, y j ∈ X

def accepts (g : Fin m → Fin k) (T : Task s r n m) (b : Fin s → Bool)
    (x : Fin s → Fin m → Bits r) :=
  (∀ i, fits g (T i (b i)) (x i)) ∧ compatible univ x

def possible (g : Fin m → Fin k) (T : Task s r n m) := ∃ b x, accepts g T b x

def trial (t : Trial r n m) := Value.pair (.bit (decide t.allowed))
  (.pair (BinaryCode.matrix t.U) (BinaryCode.matrix (Matrix.of t.z)))

def data (T : Task s r n m) (a : Bool) := Value.vec s fun i ↦ trial (T i a)

def input (g : Fin m → Fin k) (T : Task s r n m) :=
  Value.pair (.pair (.idx 1) (.rat 1))
    (.pair (.pair (.idx r) (.idx n)) (.pair (points g) (.pair (data T false) (data T true))))

def positions (x : Fin s → Fin m → Bits r) :=
  Value.vec s fun i ↦ BinaryCode.matrix (Matrix.of (x i))

def reply (g : Fin m → Fin k) (T : Task s r n m) (y : Value) :=
  (¬ possible g T ∧ y = noResult) ∨
    ∃ b x, accepts g T b x ∧ y = withResult (.pair (TwoChoice.bits b) (positions x))

def Solve (k : ℕ) := ∃ (q : ICode) (a d : ℕ),
  ∀ {s r n m : ℕ} (g : Fin m → Fin k) (T : Task s r n m), 0 < m →
    Runs q a d (s+r+n+m) (input g T) (reply g T)

def Program : Prop := ∀ k, Solve k

end GroupOptimization.GeneralDeltaIP.PathSlots
