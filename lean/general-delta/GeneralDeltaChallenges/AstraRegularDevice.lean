import GeneralDeltaChallenges.DeviceInputs

/-! # Normal forms for individual devices -/

set_option autoImplicit false
noncomputable section
namespace GroupOptimization.GeneralDeltaIP.Astra.Regular.Gadget

open Binary Relations Device Function Block
open scoped Classical

variable {E I : Type} {R : Relations.Rel E I}

/-- Coordinates P on the private subspace. -/
structure Normal (R : Relations.Rel E I) where
  P : Set E
  α : Bits I →ₗ[ZMod 2] Bits E
  β : Bits P →ₗ[ZMod 2] Bits E
  zero : ∀ z, ∀ p ∈ P, α z p = 0
  slots : ∀ t (p : P), β t p.val = t p
  mem : ∀ v, v ∈ R ↔ ∃ t, phys E I v = α (marks E I v) + β t

def part (D : Normal R) (e : E) : Form I := (LinearMap.proj e).comp D.α

def marked (R : Relations.Rel E I) : Set (Form I) := {a | Detected R Set.univ a}

def outputAt (R : Relations.Rel E I) (z : Bits I) (Q : Set E) : Set (Bits E) :=
  {x | Sum.elim x z ∈ R ∧ ∀ i ∈ Q, x i = 0}

/-- The sum of the input parts with binary coefficients x. -/
def signal [Fintype E] (D : Normal R) : Bits E →ₗ[ZMod 2] Form I where
  toFun x := (dotProductBilin (ZMod 2) (ZMod 2) x).comp D.α
  map_add' x y := by ext z; exact add_dotProduct _ _ _
  map_smul' a x := by ext z; exact smul_dotProduct _ _ _

/-- Supported coefficient vectors with vanishing private sum. -/
def sigma [Fintype E] (D : Normal R) (Q : Set E) :=
  (center (dual (LinearMap.range D.β)) Qᶜ).map (signal D)

/-- B.M, valid for any input dimension. -/
def Pins : Prop :=
  ∀ {E I : Type} [Fintype E] [Fintype I] (R : Relations.Rel E I),
    R.map (marks E I) = ⊤ → Nonempty (Normal R) ∧
    ∀ D : Normal R,
      (∀ Q, (∀ z, z ∈ attainable R Q ↔ ∀ a ∈ sigma D Q, a z = 0) ∧
        sigma D Q = Submodule.span (ZMod 2) ((sigma D Q : Set (Form I)) ∩ marked R)) ∧
      (∀ e, part D e ≠ 0 → part D e ∈ marked R) ∧
      (∀ a ∈ marked R, ∃ x, signal D x = a) ∧
      ∀ z z', (∀ a ∈ marked R, a z = a z') → ∀ Q, outputAt R z Q = outputAt R z' Q

def Direct (D : Normal R) :=
  ∃ l : marked R → E, Injective l ∧ (∀ a, l a ∉ D.P) ∧
    ∀ z, (outputAt R z D.P).Nonempty ∧
      ∀ x ∈ outputAt R z D.P, ∀ a : marked R, x (l a) = a.val z

def Star (D : Normal R) :=
  ∃ (a b : Form I) (Q : Set E) (i j p : E), a ≠ b ∧ marked R = {a,b,a+b} ∧
    (∀ e ∈ Q, part D e = 0) ∧ i ≠ j ∧ i ≠ p ∧ j ≠ p ∧ p ∈ D.P ∧
    i ∉ Q ∧ j ∉ Q ∧ p ∉ Q ∧
    ∀ z u v w, (∃ x ∈ outputAt R z Q, x i = u ∧ x j = v ∧ x p = w) ↔
      u = a z + w ∧ v = b z + w

/-- Restricting the private bits to one side restricts the output accordingly. -/
def Product (D : Normal R) (a b : Form I) :=
  ∃ S : Set E, (∀ e ∈ S, part D e = 0 ∨ part D e = a) ∧
    (∀ e ∉ S, part D e = 0 ∨ part D e = b) ∧
    ∀ t, D.β ((Subtype.val ⁻¹' S).indicator t) = S.indicator (D.β t)

/-- B.N. Pins for the direct minor are the private coordinates themselves. -/
def Extraction : Prop :=
  ∀ {E I : Type} [Fintype E] [Fintype I] (R : Relations.Rel E I),
    R.map (marks E I) = ⊤ → Fintype.card I ≤ 2 → Nonempty (Normal R) ∧
    ∀ D : Normal R, (Direct D ∨ Star D) ∧
      ∀ a b, a ≠ b → marked R = {a,b} → Product D a b

end GroupOptimization.GeneralDeltaIP.Astra.Regular.Gadget
