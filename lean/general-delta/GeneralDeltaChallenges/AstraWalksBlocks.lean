import GeneralDeltaChallenges.AstraWalksCost
import GeneralDeltaChallenges.Paper5Cube
import GeneralDeltaChallenges.DifferenceBlocks
import Mathlib.Data.Nat.Choose.Basic

/-! # Appendix P. Disjoint blocks with simultaneous removal guarantees. -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.AstraWalks

open Finset PolyHit Paper.S5
open scoped Classical

variable {V K : Type} [DecidableEq V] [AddCommGroup K] {m d r : ℕ}

/-- On disjoint slots, the top mixed difference sums exactly the top coefficients
with one variable from each slot, counted in the order of the slots. -/
structure Blocks (L : Finset (Finset V)) (F : Finset V → ℝ) (a : Finset V → K)
    (B : Finset V) (t : Fin m → Tile V (Fin d)) (z : ℝ) : Prop where
  mem : B ∈ L
  split : ∀ i j, i ≠ j → Disjoint (t i).whole (t j).whole
  good : ∀ i, (t i).Good B a
  remove : ∀ Y : Fin m → Finset V, (∀ i, Y i = ∅ ∨ ∃ J, Y i = (t i).cut J) →
    B \ univ.biUnion Y ∈ L ∧ z ≤ F (B \ univ.biUnion Y)

def Admissible (L : Finset (Finset V)) (F : Finset V → ℝ) {p : ℕ} (a : Finset V → ZMod p)
    {q : Fin r → ℕ} (g : (i : Fin r) → Finset V → ZMod (q i)) :=
  RealReward L F ∧ a ∅ = 0 ∧ (∀ i, g i ∅ ≠ 0) ∧
    ∀ X ∈ L, 0 < F X → (∀ i, g i X ≠ 0) → a X = 1

def ManyBlocks : Prop :=
  ∀ (d D m p r : ℕ) (q : Fin r → ℕ), 1 ≤ d → 1 ≤ m → p.Prime → (∀ i, (q i).Prime) →
    ∃ e C : ℕ, 0 < e ∧ ∀ {V : Type} [Fintype V] [DecidableEq V]
      {L : Finset (Finset V)} {F : Finset V → ℝ} {M : ℝ}
      (a : Finset V → ZMod p) (g : (i : Fin r) → Finset V → ZMod (q i)),
      Admissible L F a g → Degree d a → (∀ i, Degree D (g i)) →
      (∀ X ∈ L, F X ≤ M) → AtLeast L F e →
      ∃ (B : Finset V) (t : Fin m → Tile V (Fin d)),
        a B = 0 ∧ (∀ i, g i B ≠ 0) ∧ Blocks L F a B t (-(C:ℝ)*M)

/-- Here d+1 is the degree in P.6 and D any common degree bound, in particular
the maximum. Only the lower-degree bound with the given secondary tests is used. -/
def OneBlock : Prop :=
  ∀ (d D r ρ : ℕ) (q : Fin (r+1) → ℕ), d+1 ≤ D → (∀ i, (q i).Prime) →
    let n := (List.ofFn q).foldl (cubeStep D 1) 1
    ∀ {V : Type} [Fintype V] [DecidableEq V]
      {L : Finset (Finset V)} {F : Finset V → ℝ} {M : ℝ}
      (g : (i : Fin (r+1)) → Finset V → ZMod (q i)),
      let a := g 0
      let f := fun i : Fin r ↦ g i.succ
      Admissible L F a f → Degree (d+1) a → (∀ i, Degree D (f i)) →
      (∀ X ∈ L, F X ≤ M) → AtLeast L F (n + ρ) →
      (∀ (L' : Finset (Finset V)) (a' : Finset V → ZMod (q 0)),
        Admissible L' F a' f → Degree d a' → Transversal L' F ρ) →
      ∃ (B : Finset V) (t : Fin 1 → Tile V (Fin (d+1))),
        a B = 0 ∧ (∀ i, f i B ≠ 0) ∧
        Blocks L F a B t (-((n + (d+1).choose 2 + (d+1) : ℕ) : ℝ)*M)

def Shrinking : Prop :=
  ∀ {V K : Type} [DecidableEq V] [AddCommGroup K] {m d : ℕ}
    {L : Finset (Finset V)} {F : Finset V → ℝ} {M b : ℝ}
    {f : Finset V → K} {B : Finset V} {t : Fin m → Tile V (Fin d)},
    RealReward L F → (∀ X ∈ L, X ⊆ B → F X ≤ M) → 0 ≤ b →
    Degree d f → Blocks L F f B t (M-b) →
    ∃ mark : Fin m → Fin d → V, (∀ i j, mark i j ∈ (t i).slots j) ∧
      Function.Injective (fun ij : Fin m × Fin d ↦ mark ij.1 ij.2) ∧
      ∀ S ∈ L, (∀ i j, mark i j ∉ S) →
        let h := fun i ↦ M - F (B \ ((t i).whole \ S))
        (∀ i, B \ ((t i).whole \ S) ∈ L ∧ 0 ≤ h i) ∧
        (∑ i, h i) ≤ m*b + (M - F (B ∩ S)) ∧ 0 ≤ M - F (B ∩ S) ∧
        ∀ i, ∃ Z : Fin d → Finset V, (∀ j, Z j ⊆ (t i).slots j \ S) ∧ top f Z ≠ 0 ∧
          ∀ Y : Finset V, Y = ∅ ∨ (∃ J : Finset (Fin d), Y = ((t i).common \ S) ∪ J.biUnion Z) →
            B \ Y ∈ L ∧ M - F (B \ Y) ≤ (6*(d:ℝ)+2)*(h i+b)

end GroupOptimization.GeneralDeltaIP.AstraWalks
