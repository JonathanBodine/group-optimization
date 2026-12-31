import GeneralDeltaChallenges.WallRegionProjection
import GeneralDeltaChallenges.BrickModel

/-! # A protected wall rectangle in the original labelling -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.WallRegion

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Replication PotentialTable TableRegion Subdivision Tracks Wall PortCut Perimeter
open Patchwork Fringe

variable {E F H I : Type} {r s n x y k h : ℕ} {D : Link r → ℕ} {T : Relations.Rel F (Mark D)}
    {q : F → H} {o : Site r} {p : Site s → Site r} {l : Link s → Link r}

open Brick

def Coverage : Prop :=
  ∀ {E I : Type} [Fintype E] [Fintype I] (U : Space I) (V Z : Space E) (S B : Set E)
    (e : E ≃ I) (b : ℕ), B ⊆ S → Protected Z S B → distance (copies U e) Z ≤ b →
    project Z S = project V S → Covered U (project V S) (e ∘ Subtype.val) (Subtype.val ⁻¹' B) b

def edgeFringe (D : Link r → ℕ) (T : Relations.Rel F (Mark D)) (q : F → H)
    (x y t : ℕ) (l : Link (12*t) → Link r) : Set (strip D T q x y t l) :=
  Subtype.val ⁻¹' (Sum.inr '' fringe D t l)

def Fit (r x y t : ℕ) (X : Set (Site r)) (p : Site (12*t) → Site r)
    (l : Link (12*t) → Link r) :=
  Placed x y p l ∧ middleBox r x y t ⊆ X ∧ Set.range p ⊆ X

def Fitting : Prop :=
  ∀ r a b n t : ℕ, room r a b n → 24*t+2 ≤ n →
    ∃ (x y : ℕ) (p : Site (12*t) → Site r) (l : Link (12*t) → Link r),
      Fit r x y t (square r a b n) p l

def UseFit : Prop :=
  ∀ {F H I : Type} [Fintype F] [Fintype H] [Fintype I] (r x y t k b : ℕ)
    (D : Link r → ℕ) (p : Site (12*t) → Site r) (l : Link (12*t) → Link r)
    (T : Relations.Rel F (Mark D)) (q : F → H) (o : Site r) (X : Set (Site r))
    (U : Space I) (e : F ⊕ Steps D ≃ I),
    k+20 ≤ t → Fit r x y t X p l → Faithful T → EvenMarks T → Supports T q →
    o ∉ X → Patch D T q X o k → distance (copies U e) (wallSpace D T) ≤ b →
    Regular (project (wallSpace D T) (region D T q X)) →
      Covered U (rectangle D T q x y t l) (e ∘ Subtype.val) (edgeFringe D T q x y t l) (b+1) ∧
      Regular (rectangle D T q x y t l) ∧ Injective (label D T q x y t l) ∧
      copies (rectangle D T q x y t l) (label D T q x y t l) =
        paths (ZMod 2) (lo (12*t)) (hi (12*t)) (D ∘ l)

end GroupOptimization.GeneralDeltaIP.WallRegion
