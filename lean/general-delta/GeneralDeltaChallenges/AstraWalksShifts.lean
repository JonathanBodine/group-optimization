import GeneralDeltaChallenges.AstraWalksOrbits
import GeneralDeltaChallenges.AstraWalksGrid

/-! # Appendix J. Shifting labels in the double cover -/

noncomputable section
namespace GroupOptimization.GeneralDeltaIP.AstraWalks.Returns
open GeneralDeltaIP.Flow GainGraphs Finset Marks DirectedPaths FenceClosure Orbits
open scoped Classical

variable {V I G : Type} {f : I → Dart V} {γ δ : I → G} {X R : Finset V} {S : Finset I}
  {x y z : State V} {T : Finset (State V)} {i : I} {φ : State V → G}
  {Ω : Finset V → Finset (State V)} {D : Digraph (State V)} {r w n m b p : ℕ}


variable [AddCommGroup G]

def Potential (φ : State V → G) := ∀ x, φ (mate x) = -φ x

def shift (f : I → Dart V) (γ : I → G) (φ : State V → G) (i : I) :=
  γ i + φ (f i).tail - φ (f i).head

def generates (f : I → Dart V) (γ : I → G) (T : Finset (State V)) :=
  AddSubgroup.closure {g | ∃ C : SimpleCycle (base f), C.verts ⊆ T ∧ total γ C.arcs = g} = ⊤

structure Family (f : I → Dart V) (γ : I → G) (Ω : Finset V → Finset (State V)) (n : ℕ) : Prop where
  component : ∀ X : Finset V, X.card ≤ n → Component f X (Ω X)
  stable : ∀ X : Finset V, X.card ≤ n → ∀ x ∈ Ω X, mate x ∈ Ω X
  full : ∀ X : Finset V, X.card ≤ n → generates f γ (Ω X)

def Shifts : Prop :=
  ∀ {V I G : Type} [AddCommGroup G] (f : I → Dart V) (γ : I → G) (φ : State V → G),
    Potential φ → let δ := shift f γ φ
    (∀ i x y, (f i).Goes x y → δ i = γ i + φ x - φ y) ∧
    (∀ x L y, Follows (base f) x L y → total δ L = total γ L + φ x - φ y) ∧
    (∀ x L, Follows (base f) x L x → total δ L = total γ L) ∧
    (∀ S : Finset I, ∑ i ∈ S, Values f i = 0 → ∑ i ∈ S, δ i = ∑ i ∈ S, γ i) ∧
    ∀ Ω n, Family f δ Ω n ↔ Family f γ Ω n

/-- This allows singleton crossings even in a single-row fence. -/
structure Fence (D : Digraph (State V)) (r w : ℕ) where
  rows : Linkage D r
  cols : Linkage D w
  contact : Fin r → Fin w → DirPath D
  onRow : ∀ i j, (contact i j).IsSubpath (rows.paths i)
  onCol : ∀ i j, (contact i j).IsSubpath (cols.paths j)
  allCommon : ∀ i j x, x ∈ (rows.paths i).verts → x ∈ (cols.paths j).verts →
    x ∈ (contact i j).verts
  colOrder : ∀ j i k, i < k → PrecedesOn (cols.paths j) (contact i j) (contact k j)
  rowOrder : ∀ i j k, j < k →
    if i.val % 2 = 0 then PrecedesOn (rows.paths i) (contact i j) (contact i k)
    else PrecedesOn (rows.paths i) (contact i k) (contact i j)

namespace Fence
def Uses (F : Fence D r w) (x : State V) := F.rows.UsesVertex x ∨ F.cols.UsesVertex x
def Single (F : Fence D r w) := ∀ x, F.Uses x → ¬ F.Uses (mate x)
def Trimmed (F : Fence D r w) :=
  (∀ i, F.cols.UsesVertex (F.rows.paths i).start ∧ F.cols.UsesVertex (F.rows.paths i).finish) ∧
  (∀ j, F.rows.UsesVertex (F.cols.paths j).start ∧ F.rows.UsesVertex (F.cols.paths j).finish)

def Trim (F : Fence D r n) (e : Fin w ↪o Fin n) (Y : Fence D r w) :=
  Y.Trimmed ∧ (∀ i, (Y.rows.paths i).IsSubpath (F.rows.paths i)) ∧
  (∀ j, (Y.cols.paths j).IsSubpath (F.cols.paths (e j))) ∧
  (∀ i j, Y.contact i j = F.contact i (e j))

def Blank (F : Fence D r w) (c : State V → State V → G) (φ : State V → G) :=
  ∀ x y, F.rows.arcGraph.Adj x y ∨ F.cols.arcGraph.Adj x y → c x y + φ x - φ y = 0

end Fence

/-- One label per selected arc, retaining its value across every crossing. -/
def Thinning : Prop :=
  ∀ {V G : Type} [AddCommGroup G] [Fintype G] (D : Digraph (State V))
    (c : State V → State V → G) {r n w : ℕ}, 1 ≤ r → 1 ≤ w → w*(Fintype.card G)^r ≤ n →
    ∀ F : Fence D r n, F.Single →
      ∃ (e : Fin w ↪o Fin n) (φ : State V → G) (Y : Fence D r w), Potential φ ∧
        F.Trim e Y ∧ Y.Blank c φ ∧
        (∀ x y, F.rows.arcGraph.Adj x y → c x y + φ x - φ y = 0) ∧
        (∀ j x y, (F.cols.paths (e j)).toDirWalk.HasArc x y → c x y + φ x - φ y = 0)

end GroupOptimization.GeneralDeltaIP.AstraWalks.Returns
