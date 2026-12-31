import GeneralDeltaChallenges.MarkStar
import GeneralDeltaChallenges.Relations

/-! # Free shifts and triangle differences on the original labels -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Device

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations GroupOptimization.GeneralDeltaIP.Flag Block

variable {E M T V C : Type} {A B D S Q P : Set E} {X U W H : Space E}
    {e : Fin 3 → E} {x y : Bits E} {k b n d : ℕ}

def shift (e : Fin 3 → E) : Bits E := (Set.range e).indicator 1

def parity (e : Fin 3 → E) (x : Bits E) := x (e 0) + x (e 1) + x (e 2)

/-- Replace each of three entries by the sum of its two mates. -/
def omitOne (e : Fin 3 → E) : Bits E →ₗ[ZMod 2] Bits E where
  toFun x := x + parity e x • shift e
  map_add' x y := by
    have eq : parity e (x+y) = parity e x + parity e y := by
      simp only [parity,Pi.add_apply]
      ac_rfl
    rw [eq,add_smul,add_add_add_comm]
  map_smul' a x := by
    have eq : parity e (a • x) = a * parity e x := by simp [parity,mul_add]
    rw [eq,smul_add,smul_smul]
    rfl

def StarRegular : Prop :=
  ∀ {E : Type} [Fintype E] (U : Space E) (e : Fin 3 → E),
    Injective e → shift e ∈ U → Regular U → Regular (U.map (omitOne e))

def TriangleRegular : Prop :=
  ∀ {E : Type} [Fintype E] (U : Space E) (e : Fin 3 → E),
    Injective e → (∀ x ∈ U, parity e x = 0) → Regular U → Regular (U.comap (omitOne e))

def CopyBits : Prop :=
  ∀ {E M : Type} [Fintype E] [Fintype M] (U : Space E) (f : Bits E →ₗ[ZMod 2] Bits M),
    Regular U → (∀ i, (∀ x ∈ U, f x i = 0) ∨ ∃ j, ∀ x ∈ U, f x i = x j) →
    Regular (U.map f)

def keep (A : Set E) : Bits E →ₗ[ZMod 2] Bits E where
  toFun x := A.indicator x
  map_add' x y := by ext i; by_cases h : i ∈ A <;> simp [h]
  map_smul' a x := by ext i; by_cases h : i ∈ A <;> simp [h]

def padded (X : Space E) (A B : Set E) := (center X A).map (keep B)

def PaddedGrade : Prop :=
  ∀ {E : Type} [Fintype E] (U : Space E) (A B : Set E),
    Regular (padded U A B) ↔ Regular (grade U A B)

def FlagTransfer : Prop :=
  ∀ {E M : Type} [Fintype E] [Fintype M] (U : Space E) (V : Space M)
    (t : Set M → Set E),
    Monotone t → t ∅ = ∅ → t Set.univ = Set.univ →
    (∀ A B, A ⊆ B → Regular (padded U (t A) (t B)) → Regular (padded V A B)) →
      nonregularity V ≤ nonregularity U

def StarFlags : Prop :=
  ∀ {E : Type} [Fintype E] (U : Space E) (e : Fin 3 → E),
    Injective e → shift e ∈ U → nonregularity (U.map (omitOne e)) ≤ nonregularity U

end GroupOptimization.GeneralDeltaIP.Device
