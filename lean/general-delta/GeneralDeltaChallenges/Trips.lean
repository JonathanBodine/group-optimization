import GeneralDeltaChallenges.Obstruction

/-! # Two orders of first contact with protected regions -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Flow

open Finset Matrix
open scoped Classical

open DirectedPaths

variable {I V : Type} {t w : ℕ}

/-- Fix two exterior starts and walks in both directions through the
surviving center. Away from any specified protected region, each walk
can continue back to a start from any earlier, unspoiled region. -/
structure Trips (f : I → Dart V) (W : Fin t → Set V) (τ : Fin t → Terminals V w)
    (Y : Fin t → Finset V) (E : Fin t → Finset (Fin t))
    (u : Bool → State V) (P : Bool → DirWalk (directed f)) : Prop where
  start : ∀ d, (P d).start = u d
  finish : ∀ d, (P d).finish = mate (u (!d))
  safe : ∀ d i, ∀ x ∈ (P d).verts, x.1 ∉ Y i
  entry : ∀ d i, approach f (W i) (terminals (τ i) d) (Y i) (u d)
  through : ∀ d i, u d ≠ mate (u (!d)) ∧
    Connect f (openSites (W i) (Y i)) (mate (u (!d))) (u d)
  turn : ∀ i j, j ∉ E i → ∀ x : State V, x.1 ∈ W j →
    (∀ d, u d ≠ x) ∧ ∃ e, Connect f (openSites (W i) (Y i)) x (u e)

def Arrangement (f : I → Dart V) (k l t : ℕ) : Prop :=
  ∃ w, ∃ (W : Fin t → Set V) (τ : Fin t → Terminals V w),
    Pairwise (fun i j ↦ Disjoint (W i) (W j)) ∧
    (∀ i, Separated (τ i) ∧ Interior f (W i) (τ i) k) ∧
    ∀ Y : Fin t → Finset V, (∀ i, (Y i).card ≤ l) →
      ∃ E u P, (∀ i, (E i).card ≤ l+1) ∧ Trips f W τ Y E u P

def OneNetwork : Prop :=
  ∀ a q : ℕ, ∃ l t : ℕ, ∀ {I V : Type} [Fintype I] [Fintype V]
    (f : I → Dart V) (k : ℕ), Limited (Values f) a → Arrangement f k l t → Network f k q

def MeshArrangement : Prop :=
  ∀ k l t : ℕ, 0 < k → ∃ b s : ℕ, 2 ≤ s ∧ ∀ {I V : Type} [Fintype V]
    (f : I → Dart V) (R : Finset V), Persistent f R b →
    ∀ M : Mesh f (2*s) s, FixedMesh M R b 78 → Arrangement f k l t

end GroupOptimization.GeneralDeltaIP.Flow
