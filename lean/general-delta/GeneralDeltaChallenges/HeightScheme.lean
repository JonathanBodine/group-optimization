import GeneralDeltaChallenges.HeightErase
import GeneralDeltaChallenges.MirrorCuts

/-! # Obtaining the rounding scheme from the signed comparisons -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Terrain

open Finset Matrix Module Function
open Gain
open GroupOptimization.GeneralDeltaIP.Flow
open scoped Classical

def LongOptions : Prop :=
  ∀ q H d : ℕ, ∃ b, ∀ t, ∃ K : ℕ,
    ∀ {n k : ℕ} (D : Atlas n) (U : Matrix (Fin k) (Fin n) ℤ)
      (F : Finset (Fin n)), D.Valid → D.Clean F → D.Presents U F → D.Bounded F H →
      D.G.Pack univ q → ¬ D.G.Short univ K →
      Options U F t b (margin d) (room H)

def PrivateFlex : Prop := ∀ q H a d, Flexible (views q (some H)) a d

def PrivateFamily : Prop := ∀ q, Admits (views q none)

def SignedSplitting : Prop :=
  ∀ q h, Terminals.divisible (DisplayTree.products (Terminals.reported q) h)

def SolverReduction : Prop :=
  (∀ q, Terminals.priced (Terminals.reported q)) →
    GeneralDelta ∧ (∀ D : ℕ, 1 ≤ D → ReplayableAt D) ∧ (∀ D, FractionalAt D)

end GroupOptimization.GeneralDeltaIP.Terrain
