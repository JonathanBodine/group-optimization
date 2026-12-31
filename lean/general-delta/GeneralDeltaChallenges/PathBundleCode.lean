import GeneralDeltaChallenges.PathBundle

/-! # Computing several unknown base vertices in a path representation -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.PathBundle

open Finset Matrix Module Function
open GroupSFM GroupSFM.Machine GroupConstrainedIP Subdivision BinaryCode PathTest TreePaths Polyhedra PathCube
open scoped Classical

variable {r n m d : ℕ} {U : Matrix (Fin r) (Fin n) (ZMod 2)}
    {Z : Matrix (Fin r) (Fin m) (ZMod 2)} {c : Fin m → Fin d}
    {v : Fin d → Bits r} {X : Finset (Bits r)}

def input (U : Matrix (Fin r) (Fin n) (ZMod 2)) (Z : Matrix (Fin r) (Fin m) (ZMod 2))
    (c : Fin m → Fin d) :=
  Value.pair (SignTable.source U)
    (.pair (.pair (.idx m) (.idx d)) (.pair (BinaryCode.matrix Z) (points c)))

def reply (U : Matrix (Fin r) (Fin n) (ZMod 2)) (Z : Matrix (Fin r) (Fin m) (ZMod 2))
    (c : Fin m → Fin d) (y : Value) :=
  (¬ PathBundle.valid U Z c ∧ y = noResult) ∨
    ∃ v X, Places U Z c v X ∧ y = withResult (BinaryCode.matrix (Matrix.of v))

def CombineCode : Prop :=
  ∀ {Ω : Type} {E : Env Ω} {r n m d : Ω → ℕ}
    {U : ∀ i, Matrix (Fin (r i)) (Fin (n i)) (ZMod 2)}
    {Z : ∀ i, Matrix (Fin (r i)) (Fin (m i)) (ZMod 2)}
    {c : ∀ i, Fin (m i) → Fin (d i)},
    SP E (fun i ↦ input (U i) (Z i) (c i)) →
    SP E (fun i ↦ SignTable.source (combined (U i) (Z i) (c i)))

def AnchorsCode : Prop :=
  ∀ {Ω : Type} {E : Env Ω} {r d : Ω → ℕ} {T : ∀ i, TreeEdges (r i+d i)},
    SP E (fun i ↦ .idx (r i)) → SP E (fun i ↦ .idx (d i)) →
    SP E (fun i ↦ .pair (points (T i).tail) (points (T i).head)) →
    SP E (fun i ↦ BinaryCode.matrix (Matrix.of (anchors (r i) (d i) (T i))))

def Program : Prop :=
  ∃ (q : ICode) (a b : ℕ), ∀ {r n m d : ℕ} (U : Matrix (Fin r) (Fin n) (ZMod 2))
    (Z : Matrix (Fin r) (Fin m) (ZMod 2)) (c : Fin m → Fin d),
    Runs q a b (r+n+m+d) (input U Z c) (reply U Z c)

end GroupOptimization.GeneralDeltaIP.PathBundle
