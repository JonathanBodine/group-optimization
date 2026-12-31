import GeneralDeltaChallenges.RegularPorts
import GeneralDeltaChallenges.PathCube
import GeneralDeltaChallenges.Restore

/-! # Replacing one side of a cut by its boundary readings -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.RecoverRegular

open Finset Matrix Module Function
open GroupSFM GroupSFM.Machine GroupConstrainedIP PathTest BinaryCode Binary
open scoped Classical

variable {n r p b k : ℕ} {A : Matrix (Fin r) (Fin n) (ZMod 2)}
    {U V W : Space n} {B C : Mat n} {S T : Finset (Fin n)}
variable {F : Box n p} {R : Space (Sᶜ.card + p)}

def keepOn (S : Finset (Fin n)) : (Fin n → ZMod 2) →ₗ[ZMod 2] (Fin n → ZMod 2) where
  toFun := PathCube.keep S
  map_add' x y := by ext i; simp [PathCube.keep]; split <;> simp
  map_smul' a x := by ext i; simp [PathCube.keep]

def signal (S : Finset (Fin n)) (F : Box n p) := F.vecMulLinear.comp (keepOn S)

def portsMap (S : Finset (Fin n)) (F : Box n p) (j : Fin p) :=
  (LinearMap.proj j).comp (signal S F)

def send (S : Finset (Fin n)) (F : Box n p) :
    (Fin n → ZMod 2) →ₗ[ZMod 2] (Fin (Sᶜ.card + p) → ZMod 2) where
  toFun x := Fin.append (x ∘ Sᶜ.orderEmbOfFin rfl) (signal S F x)
  map_add' x y := by
    funext i
    refine Fin.addCases (fun j ↦ ?_) (fun j ↦ ?_) i <;> simp
  map_smul' a x := by
    funext i
    refine Fin.addCases (fun j ↦ ?_) (fun j ↦ ?_) i <;> simp

def allowedWords (U : Space n) (S : Finset (Fin n)) :=
  (upper U S).comap (keepOn S)

def expand (U : Space n) (S : Finset (Fin n)) (F : Box n p) (R : Space (Sᶜ.card + p)) :=
  allowedWords U S ⊓ R.comap (send S F)

def PushCover : Prop :=
  ∀ {n p : ℕ} {U : Space n} {S : Finset (Fin n)} {F : Box n p} {R : Space (Sᶜ.card + p)},
    order U S ≤ 2 → Ports U S F → Covers 3 (U.map (send S F)) R →
    Covers 3 U (expand U S F R)

end GroupOptimization.GeneralDeltaIP.RecoverRegular
