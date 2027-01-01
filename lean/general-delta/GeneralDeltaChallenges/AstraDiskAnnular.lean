import GeneralDeltaChallenges.AstraDiskMaps
import GeneralDeltaChallenges.Faces

/-! # Rooted grid and interface conclusions from actual polygonal embeddings -/

set_option autoImplicit false
noncomputable section
namespace GroupOptimization.GeneralDeltaIP.Astra.Disk

open Set Binary Relations Block PairRepair Interpolation Exterior CyclicTest Paper.S3
open GroupOptimization.GeneralDeltaIP.Astra.Disk.Rings WallGraph

/-- The inner list can include unused vertices. Both boundary lists are
indexed in circular order. No restriction is imposed on additional
contacts with either circle. -/
def DrawnBelt {E V : Type} {m n : ℕ} (a b : E → V) (p : Fin (m+1) → V)
    (y : Fin (n+1) → V) :=
  ∃ v u J U W, Belt a b v u J U W p y

def Through {E V : Type} {m : ℕ} (a b : E → V) (p : Fin (m+1) → V) (h : ℕ) :=
  ∃ (n k : ℕ) (y : Fin (n+1) → V) (R : Fin k → Set V),
    Journey.Paths a b p (range y) ∧ (m+3)*(h+1) ≤ k ∧
      ∃ v u J U W, Belt a b v u J U W p y ∧ Separators a b v J U W R

/-- 9.8 with d = m+1, t = h+1 and perpendicular grid side p+1
using the row-space coordinates of Boundary.RootedGrid. -/
def EmbeddedCylinder : Prop :=
  (∀ {I V : Type} [Fintype I] [Fintype V] {m h : ℕ} (a b : I → V)
    (p : Fin (m+1) → V), 2 ≤ m → Through a b p h →
    ∃ B : Cylinder.Site m h → Set V, Model a b univ Cylinder.origin Cylinder.dest B ∧
      ∀ i, p i ∈ B (Cylinder.contacts h i)) ∧
  Boundary.CoordinatesExist ∧
  (∀ {I V E L : Type} [Fintype I] [Fintype V] [Fintype E] [Fintype L] {d m : ℕ}
    (a b : I → V) (p : Fin (d+1) → V), 2 ≤ m → 4*(m+1) ≤ d+1 → Through a b p (m+1) →
    ∀ (R : Matrix L E (ZMod 2)) (H : Matrix L (Fin (d+1)) (ZMod 2))
      (Y : Bits E →ₗ[ZMod 2] Bits (Fin (d+1))) (U : Space (E ⊕ I)),
    Y.comp R.vecMulLinear = H.vecMulLinear → Boundary.Equations R H a b p U →
    ∀ (B : Set E) (v : E → Bits E), IdentityRows (LinearMap.range R.vecMulLinear) B v →
    ∀ j : SquareTest.Rim m ↪o Fin (d+1), ∃ Z, HasMinor U Z ∧
      Readout.presents Z (SquareTest.around (CyclicTest.select (fun i : B ↦ Y (v i.val)) j)))

/-- D.53 allows the spoked grid as a rooted minor. -/
def EmbeddedBoundary : Prop :=
  ∀ k, ∃ e m : ℕ, 2 ≤ m ∧ 4*(m+1) ≤ e ∧
    (∀ {E M I V : Type} [Fintype E] [Fintype M] [Fintype I]
      (T : Relations.Rel E M) (a b : I → V) (u : M → V),
      translation T → freeInput T → Cylinder.graphTest T a b u k →
      Cylinder.linkedFan a b u → repair (dual T) e) ∧
    (∀ {E : Type} [Fintype E] {d : ℕ} (T : Relations.Rel E (Fin (d+1))),
      repair (dual T) (d+1)) ∧
    (∀ {E I V : Type} [Fintype E] [Fintype I] [Fintype V] {d : ℕ}
      (T : Relations.Rel E (Fin (d+1))) (a b : I → V) (u : Fin (d+1) → V),
      translation T → freeInput T → Cylinder.graphTest T a b u k →
      4*(m+1) ≤ d+1 → Through a b u (m+1) → within T e)

/-- Only the indicated edges have physical incidence. A vacant cap is
the exterior of the disk. -/
def OnDisk {E V : Type} {n : ℕ} (a b : E → V) (S : Set E) (p : Fin (n+1) → V) :=
  ∃ v u J U, Picture (a ∘ Subtype.val : S → V) (b ∘ Subtype.val) v u J ∧
    Contacts U (v ∘ p) ∧ Disjoint (OnePoint.some '' ink v u J) U

/-- 9.9.3 uses a single ambient set of physical labels, and gives the
same bound even if the rim edges are merely present as adjacencies. -/
def EmbeddedJoin : Prop :=
  ∀ {E I : Type} [Fintype E] [Fintype I] (a b : E → I) (S : Set E)
    (n : ℕ) (p : Fin (n+1) → I) (R : Relations.Rel E (Fin (n+1))) (k : ℕ),
    OnDisk a b S p → (∀ i, Adj a b S (p i) (p (after n i))) → Pair.Supported (domain R) Sᶜ →
    let V := PairRepair.matching (edgeSide a b p S) R
    (repair (gaps R (cyclic n)) k → ∃ W, Pair.Join W S ∧ distance V W ≤ k) ∧
    (repair (dual R) k → ∃ W, Pair.Join W S ∧ distance (dual V) W ≤ k)

def EmbeddedTransport : Prop :=
  (EitherRepair ∧ CostConverse) ∧
  (∀ {E F I : Type} [Fintype E] [Fintype F] [Fintype I] {m n : ℕ}
    (T : Relations.Rel E (Fin (m+1))) (a b : F → I) (p : Fin (m+1) → I) (y : Fin (n+1) → I)
    (k : ℕ), translation T → DrawnBelt a b p y →
    let Q := Transport.series T (edgeSide a b (Sum.elim p y) univ)
    (repair (dual T) k → repair (dual Q) k) ∧
    (repair (gaps T (cyclic m)) k → repair (gaps Q (cyclic n)) k)) ∧
  Transport.MinorBounds ∧ EmbeddedJoin

end GroupOptimization.GeneralDeltaIP.Astra.Disk
