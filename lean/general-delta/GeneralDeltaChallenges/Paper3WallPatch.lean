import GeneralDeltaChallenges.WallRegionFit
import GeneralDeltaChallenges.Paper3Compression

/-!
# The input and the individual rounds in Theorem 3.21

Only the local square is used. Global localization elsewhere, proportional
growth, an upper bound on the distance of the exceptional site from a
corner and regularity of the section are unnecessary hypotheses.
-/

noncomputable section

set_option autoImplicit false

namespace GroupOptimization.GeneralDeltaIP.Paper.S3

open Binary Relations Replication PotentialTable TableRegion Subdivision Tracks Wall PortCut Perimeter
open Patchwork
open scoped Classical

variable {E M : Type}

def LocalizedPatch [Fintype E] (U : Space E) (a b n : ℕ) : Prop :=
  ∃ (F H : Type) (_ : Fintype F) (_ : Fintype H) (r x y : ℕ) (D : Link r → ℕ)
    (e : F ⊕ Steps D ≃ E) (T : Relations.Rel F (Mark D)) (q : F → H) (o : Site r),
    room r x y n ∧ o ∉ square r x y n ∧ Faithful T ∧ EvenMarks T ∧ Supports T q ∧
    Patch D T q (square r x y n) o a ∧ distance (copies U e) (wallSpace D T) ≤ b ∧
    Regular (project (wallSpace D T) (region D T q (square r x y n)))

/-- No polarity switch. Every block, including any untouched label, has
a wide complement in Z after the edit and before compressing. -/
def WideRound [Fintype E] (U : Space E) (V : Space M) (b w : ℕ) : Prop :=
  ∃ (C : Type) (_ : Fintype C) (t : E → C) (Z : Space E),
    distance U Z ≤ b ∧ CompressionOn t Z V ∧
    ∀ c, w < branchWidth (project Z (t ⁻¹' {c})ᶜ)

end GroupOptimization.GeneralDeltaIP.Paper.S3
