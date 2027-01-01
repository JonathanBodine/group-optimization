import GeneralDeltaChallenges.AstraDiskContract
import GeneralDeltaChallenges.Paper3Sparse
import GeneralDeltaChallenges.PerimeterSide

/-! # Moving marked vertices on a wall (D.9) -/

set_option autoImplicit false
noncomputable section
namespace GroupOptimization.GeneralDeltaIP.Astra.Disk

open Wall Tracks Subdivision Relations Interior Paper.S3.Sparse
open scoped Classical

variable {r : ℕ}

def spans (n x : ℕ) := 8 < x ∧ x + 8 ≤ n

def noncorner (P : Site r) := spans (2*r) (col P) ∨ spans r (row P)

def central (P : Site r) :=
  close r (500 * col P) (500 * r) ∧ close r (500 * row P) (250 * r)

def spreadWall {I : Type} (s : I → Site r) (k : ℕ) :=
  ∀ i j, i ≠ j → Gap (col (s i)) (col (s j)) k ∨ Gap (row (s i)) (row (s j)) k

/-- Paper III uses n unit steps for a grid with n+1 vertices on each axis. -/
abbrev coarse (r : ℕ) := Grid.Vertex (r/100 - 1)

/-- D.9 without the color restriction, with a smaller corner exclusion, an
explicit large-order cutoff and a fixed increasing orientation. -/
def MoveWallVertex : Prop :=
  ∀ (c r : ℕ), 1 ≤ c → 1000*(c+2) ≤ r →
    ∀ (D : Link r → ℕ) {I : Type} [Fintype I] (v : I → Mark D),
      (∀ i, noncorner (owner D (v i))) →
      spreadWall (owner D ∘ v) (2000*(c+2)) →
      ∃ g : I → coarse r, Function.Injective g ∧ separated c (Set.range g) ∧
        (∀ i, central (owner D (v i)) → deep c (g i)) ∧
        ∀ {F : Type} (N : Matrix F (Mark D) (ZMod 2)), (∀ f, ∑ x, N f x = 0) →
          ∃ C : Matrix F I (ZMod 2), ∀ ξ : Bits I, ∃ A : Matrix F (coarse r) (ZMod 2),
            (∀ f, ∑ x, A f x = 0) ∧
            HasMinor (gradientReadings (source (lo r) D) (target (hi r) D) N)
              (gradientReadings left right A) ∧
            ∀ i f, A f (g i) = C f i + ξ i * N f (v i)

end GroupOptimization.GeneralDeltaIP.Astra.Disk
