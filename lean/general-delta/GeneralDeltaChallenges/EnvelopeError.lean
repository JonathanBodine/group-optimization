import GeneralDeltaChallenges.EnvelopeTags

/-! # Discrepancies on all the original pivot columns -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Envelope

open Finset Matrix Module Function
open GroupSFM GroupSFM.Machine GroupConstrainedIP Subdivision BinaryCode PathTest
open scoped Classical

variable {r n m p b : ℕ} {A : Matrix (Fin r) (Fin n) (ZMod 2)}
    {V W Q : Submodule (ZMod 2) (Fin n → ZMod 2)} {a c : Fin n → Fin m}
    {S : Finset (Fin m)}

def takeKeys (A : Matrix (Fin r) (Fin n) (ZMod 2)) :
    (Fin n → ZMod 2) →ₗ[ZMod 2] (Fin (keys A).card → ZMod 2) where
  toFun x := x ∘ order A
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def delta (A : Matrix (Fin r) (Fin n) (ZMod 2)) :
    Module.End (ZMod 2) (Fin n → ZMod 2) where
  toFun x := x - takeKeys A x ᵥ* basis A
  map_add' x y := by simp only [map_add,add_vecMul]; abel
  map_smul' d x := by simp only [map_smul,smul_vecMul,smul_sub,RingHom.id_apply]

def miss (A : Matrix (Fin r) (Fin n) (ZMod 2)) (W : Submodule (ZMod 2) (Fin n → ZMod 2)) :=
  W.map (delta A)

def ErrorSpace : Prop :=
  ∀ {r n : ℕ} (A : Matrix (Fin r) (Fin n) (ZMod 2))
    (W : Submodule (ZMod 2) (Fin n → ZMod 2)),
    LinearMap.ker (delta A) = space A ∧ miss A W ≤ space A ⊔ W ∧
    finrank (ZMod 2) (miss A W) = Binary.deficit W (space A) ∧
    (keys A).card ≤ finrank (ZMod 2) (W.map (takeKeys A)) + Binary.deficit (space A) W

def bad (A : Matrix (Fin r) (Fin n) (ZMod 2)) (a c : Fin n → Fin m)
    (Q : Submodule (ZMod 2) (Fin n → ZMod 2)) : Finset (Fin m) :=
  {v | delta A (diff (ZMod 2) a c (point v)) ∉ Q}

def Outside : Prop :=
  ∀ {r n m : ℕ} (A : Matrix (Fin r) (Fin n) (ZMod 2)) (a c : Fin n → Fin m)
    (Q : Submodule (ZMod 2) (Fin n → ZMod 2))
    (h : ↥(bad A a c Q) → Fin m → ZMod 2), Slices (bad A a c Q) h →
    ∀ i, delta A (diff (ZMod 2) a c (h i)) ∉ Q

end GroupOptimization.GeneralDeltaIP.Envelope
