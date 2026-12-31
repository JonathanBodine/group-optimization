import GeneralDeltaChallenges.WallRegionPlace

/-! # The fringe and the middle square of a translated wall -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.WallRegion

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Replication PotentialTable TableRegion Subdivision Tracks Wall PortCut Perimeter
open Patchwork Fringe

variable {E F H I : Type} {r s n x y k h : ℕ} {D : Link r → ℕ} {T : Relations.Rel F (Mark D)}
    {q : F → H} {o : Site r} {p : Site s → Site r} {l : Link s → Link r}

def middleBox (r x y t : ℕ) := square r (x+9*t) (y+3*t) (6*t)

def fringe (D : Link r → ℕ) (t : ℕ) (l : Link (12*t) → Link r) :=
  step D l '' (pathsAt (D ∘ l) (square (12*t) (10*t) (4*t) (4*t)))ᶜ

def strip (D : Link r → ℕ) (T : Relations.Rel F (Mark D)) (q : F → H)
    (x y t : ℕ) (l : Link (12*t) → Link r) :=
  roomLabels q (touched D T q (middleBox r x y t)) (Set.range (step D l))

def Shared : Prop :=
  ∀ r x y t (D : Link r → ℕ) (p : Site (12*t) → Site r) (l : Link (12*t) → Link r),
    20 ≤ t → Placed x y p l → ∃ c : Mark D, ∀ u : Bits (Mark D),
    (∀ e ∈ fringe D t l, diff (ZMod 2) (source (lo r) D) (target (hi r) D) u e = 0) →
    ∀ v ∈ Set.range (node D p l), owner D v ∉ middleBox r x y t → u v = u c

def Inside : Prop :=
  ∀ r x y t k (D : Link r → ℕ) (p : Site (12*t) → Site r) (l : Link (12*t) → Link r),
    k+20 ≤ t → Placed x y p l → ∀ P ∈ middleBox r x y t, ∀ v : Mark D,
    far k P (owner D v) → v ∈ Set.range (node D p l)

def Omitted : Prop :=
  ∀ r x y t (D : Link r → ℕ) (p : Site (12*t) → Site r) (l : Link (12*t) → Link r),
    20 ≤ t → Placed x y p l → ∀ e ∉ Set.range (step D l),
    owner D (source (lo r) D e) ∉ middleBox r x y t ∧
    owner D (target (hi r) D e) ∉ middleBox r x y t

def Boundary : Prop :=
  ∀ {F H : Type} (r x y t k : ℕ) (D : Link r → ℕ)
    (p : Site (12*t) → Site r) (l : Link (12*t) → Link r)
    (T : Relations.Rel F (Mark D)) (q : F → H) (o : Site r),
    k+20 ≤ t → Placed x y p l → o ∉ middleBox r x y t →
    Patch D T q (middleBox r x y t) o k →
      ∃ c, Rim (source (lo r) D) (target (hi r) D) T q (.inl o)
        (touched D T q (middleBox r x y t)) (Set.range (step D l)) (fringe D t l)
        (Set.range (node D p l)) c

end GroupOptimization.GeneralDeltaIP.WallRegion
