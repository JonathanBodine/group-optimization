import GeneralDeltaChallenges.WallRegionFringe

/-! # Exact wall projection and regularity inside the shielded rectangle -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.WallRegion

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Replication PotentialTable TableRegion Subdivision Tracks Wall PortCut Perimeter
open Patchwork Fringe

variable {E F H I : Type} {r s n x y k h : ℕ} {D : Link r → ℕ} {T : Relations.Rel F (Mark D)}
    {q : F → H} {o : Site r} {p : Site s → Site r} {l : Link s → Link r}

def label (D : Link r → ℕ) (T : Relations.Rel F (Mark D)) (q : F → H)
    (x y t : ℕ) (l : Link (12*t) → Link r) :
    Steps (D ∘ l) → ↥(strip D T q x y t l) :=
  fun i ↦ ⟨.inr (step D l i),Or.inr ⟨_,⟨i,rfl⟩,rfl⟩⟩

def rectangle [Fintype F] (D : Link r → ℕ) (T : Relations.Rel F (Mark D)) (q : F → H)
    (x y t : ℕ) (l : Link (12*t) → Link r) :=
  project (wallSpace D T) (strip D T q x y t l)

def Projection : Prop :=
  ∀ {F H : Type} [Fintype F] (r x y t : ℕ) (D : Link r → ℕ)
    (p : Site (12*t) → Site r) (l : Link (12*t) → Link r)
    (T : Relations.Rel F (Mark D)) (q : F → H),
    Placed x y p l → Faithful T →
      Injective (label D T q x y t l) ∧
      copies (rectangle D T q x y t l) (label D T q x y t l) =
        paths (ZMod 2) (lo (12*t)) (hi (12*t)) (D ∘ l)

def RegularOn : Prop :=
  ∀ {F H : Type} [Fintype F] (r x y t : ℕ) (D : Link r → ℕ)
    (p : Site (12*t) → Site r) (l : Link (12*t) → Link r)
    (T : Relations.Rel F (Mark D)) (q : F → H) (X : Set (Site r)),
    Placed x y p l → middleBox r x y t ⊆ X → Set.range p ⊆ X →
    Regular (project (wallSpace D T) (region D T q X)) → Regular (rectangle D T q x y t l)

end GroupOptimization.GeneralDeltaIP.WallRegion
