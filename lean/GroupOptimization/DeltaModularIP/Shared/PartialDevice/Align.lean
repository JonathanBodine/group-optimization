import GroupOptimization.DeltaModularIP.Shared.BlockWidth.Cells

/-! # Removing whole devices and retaining ordinary labels -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.PartialDevice

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Replication Block Device BlockWidth

variable {E M C I F J : Type} {S T : Set E} {X : Set C} {U Y W : Space E}
    {t : E → C} {s : M → C} {f : Bits E →ₗ[ZMod 2] Bits M} {x : Bits E}

def embed (S : Set E) : Bits S →ₗ[ZMod 2] Bits E where
  toFun x i := if h : i ∈ S then x ⟨i,h⟩ else 0
  map_add' x y := by ext i; by_cases h : i ∈ S <;> simp [h]
  map_smul' a x := by ext i; by_cases h : i ∈ S <;> simp [h]

def narrow (t : E → C) (s : M → C) (X : Set C) (f : Bits E →ₗ[ZMod 2] Bits M) :=
  (restrictCoords (ZMod 2) (s ⁻¹' X)).comp (f.comp (embed (t ⁻¹' X)))

def plus (I : Type) (f : Bits E →ₗ[ZMod 2] Bits M) :
    Bits (I ⊕ E) →ₗ[ZMod 2] Bits (I ⊕ M) where
  toFun x := Sum.elim (phys I E x) (f (marks I E x))
  map_add' x y := by ext (i|j) <;> simp
  map_smul' a x := by ext (i|j) <;> simp

end GroupOptimization.DeltaModularIP.Shared.PartialDevice

end

/-! # Comparing the projection and supported section on retained labels -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.PartialDevice

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Replication Block Device BlockWidth

variable {E M C I F J : Type} {S T : Set E} {X : Set C} {U Y W : Space E}
    {t : E → C} {s : M → C} {f : Bits E →ₗ[ZMod 2] Bits M} {x : Bits E}

def Agrees {A : Type} [Fintype E] [Fintype F] (U : Space E) (Z : Space F)
    (i : A → E) (j : A → F) :=
  copies U i = copies Z j ∧ copies (dual U) i = copies (dual Z) j

def Shares (U : Space E) (S : Set E) (Z : Relations.Rel I S) :=
  Z.map (marks I S) = project U S ∧
    ∀ x : Bits S, Sum.elim (0 : Bits I) x ∈ Z ↔ embed S x ∈ U

end GroupOptimization.DeltaModularIP.Shared.PartialDevice

end

/-! # A projection shielded from the exterior by a fringe -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.PartialDevice

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Replication Block Device BlockWidth

variable {E M C I F J : Type} {S T : Set E} {X : Set C} {U Y W : Space E}
    {t : E → C} {s : M → C} {f : Bits E →ₗ[ZMod 2] Bits M} {x : Bits E}

def Keeps [Fintype E] [Fintype F] (U : Space E) (Z : Space F) (i : E → F) (S : Set E) :=
  Agrees U Z (Subtype.val : ↥S → E) (i ∘ Subtype.val)

end GroupOptimization.DeltaModularIP.Shared.PartialDevice

end
