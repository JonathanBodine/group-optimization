import GeneralDeltaChallenges.RecoverGraph

/-! # Separating vertices by a small set of binary coordinates -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Envelope

open Finset Matrix Module Function
open GroupSFM GroupSFM.Machine GroupConstrainedIP Subdivision BinaryCode PathTest
open scoped Classical

variable {r n m p b : ℕ} {A : Matrix (Fin r) (Fin n) (ZMod 2)}
    {V W Q : Submodule (ZMod 2) (Fin n → ZMod 2)} {a c : Fin n → Fin m}
    {S : Finset (Fin m)}

def point {m : ℕ} (i : Fin m) : Fin m → ZMod 2 := fun j ↦ if j = i then 1 else 0

/-- The tag vectors restrict to the unit vectors on the specified set.
All tag vectors have image supported on the same small set. -/
def SparseTags : Prop :=
  ∀ {m r : ℕ} (F : (Fin m → ZMod 2) →ₗ[ZMod 2] (Fin r → ZMod 2))
    (S : Finset (Fin m)), ∃ (L : Finset (Fin r)) (u : ↥S → Fin m → ZMod 2),
      L.card + finrank (ZMod 2) (LinearMap.range F) ≤ r + S.card ∧
      (∀ i j : ↥S, u i j = point i.val j.val) ∧
      ∀ i, nz (F (u i)) ⊆ L

def slice (u : ↥S → Fin m → ZMod 2) (i : ↥S) (v : Fin m) : ZMod 2 :=
  if ∀ j, u j v = point j.val i.val then 1 else 0

/-- A family of cuts in the graph. A vertex belongs to at most one cut side. -/
structure Slices (S : Finset (Fin m)) (h : ↥S → Fin m → ZMod 2) : Prop where
  unit : ∀ i j : ↥S, h i j = point i.val j.val
  unique : ∀ v i j, h i v ≠ 0 → h j v ≠ 0 → i = j

def SparseSlices : Prop :=
  ∀ {m r : ℕ} (a c : Fin r → Fin m) (S : Finset (Fin m)),
    ∃ h : ↥S → Fin m → ZMod 2, Slices S h ∧
      (∑ i, (nz (diff (ZMod 2) a c (h i))).card) +
        2 * finrank (ZMod 2) (tension (ZMod 2) a c) ≤ 2 * (r + S.card)

def SliceLoad : Prop :=
  ∀ {m n : ℕ} (a c : Fin n → Fin m) (S : Finset (Fin m))
    (h : ↥S → Fin m → ZMod 2), Slices S h →
    ∀ j, #{i | diff (ZMod 2) a c (h i) j ≠ 0} ≤ 2

end GroupOptimization.GeneralDeltaIP.Envelope
