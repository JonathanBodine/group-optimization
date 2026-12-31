import GeneralDeltaChallenges.PortCutWall

/-! # Choosing a large central square twice while avoiding a short list of sites -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.PortCut

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations TableEdit TableCut PotentialTable TableRegion Replication
open BoxGrid Subdivision Tracks Wall Perimeter

variable {F H : Type} {r x y n s k h b : ℕ} {P Q : Site r} {D : Link r → ℕ}
    {T T' : Relations.Rel F (Mark D)} {q : F → H} {t : F → H × Bool}
    {B C X Y : Set (Site r)} {o : Site r}

def scale (k m : ℕ) := 64000 * (k+1) * (m+1)

def TwoSquares : Prop :=
  ∀ (r k m : ℕ), scale k m ≤ r → ∀ B : Set (Site r), B.ncard ≤ k →
    ∃ x y n : ℕ, 1 ≤ n ∧ room r x y (4*n) ∧ square r x y (4*n) ⊆ window r ∧
      (∀ P ∈ B, ∀ Q ∈ square r x y (4*n), ¬ far 1 P Q) ∧
      ∀ C : Set (Site r), C.ncard ≤ m →
        ∃ a b s : ℕ, 1 ≤ s ∧ r ≤ scale k m * s ∧ room r a b s ∧
          square r a b s ⊆ square r (x+n) (y+n) (2*n) ∧ Disjoint (square r a b s) C

def Corner : Prop :=
  ∀ r : ℕ, 10 ≤ r → ∃ o : Site r, col o = 2 ∧ row o = 1 ∧ o ∉ window r

end GroupOptimization.GeneralDeltaIP.PortCut
