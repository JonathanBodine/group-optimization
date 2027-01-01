import GeneralDeltaChallenges.AstraSystems

/-! # Theorem 18.2. Box optimization with componentwise packing bounds. -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Astra.Systems

open Matrix Polyhedra IP GroupConstrainedIP GroupSFM GroupSFM.Machine
open scoped Classical

open Finset Module Function Binary DisplayTree Shore Terminals Circuits



variable {n : ℕ}

/-- Each list is a clique in the link graph. -/
def linked (F : Frame n) (v w : Fin F.t) :=
  ∃ i, v ∈ F.sites i ∧ w ∈ F.sites i

def component (F : Frame n) (v : Fin F.t) :=
  univ.filter (Relation.ReflTransGen (linked F) v)

def ComponentBound (F : Frame n) (q : ℕ) :=
  ∀ v {k : ℕ} (U : Fin k → Finset (Fin F.t)),
    Pairwise (fun i j ↦ Disjoint (U i) (U j)) →
    (∀ i, U i ⊆ component F v) → (∀ i, ¬ F.balanced (U i)) → k ≤ q

/-- The matrix part of I may be the given, possibly redundant stack of
all private and vertex rows in either input format. More generally any
equivalent presentation suffices. The machine needs no other input. -/
def Whole : Prop :=
  ∀ g q : ℕ, 1 ≤ g →
    ∃ (alg : ICode) (d b : ℕ), ∀ (I : RawBox) (F : Frame I.n) (p : Bool),
      Coupled F → ComponentBound F q → I.space = polar p F.space → I.L.m ≤ g →
      Solves alg d b (I.n + I.m) I.input I.Correct

end GroupOptimization.GeneralDeltaIP.Astra.Systems
