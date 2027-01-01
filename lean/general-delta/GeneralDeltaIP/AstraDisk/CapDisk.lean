import GeneralDeltaIP.AstraDisk.Coded
import GeneralDeltaChallenges.AstraDiskSheet

/-! # The dual cap gives a disk with exactly the specified rim and corner order -/

set_option autoImplicit false
noncomputable section
namespace GroupOptimization.GeneralDeltaIP.Astra.Disk

open Set Function Relations WallGraph
open scoped Classical

namespace Book
open _root_.GroupOptimization.GeneralDeltaIP.Astra.Disk.Rings

variable {E V F : Type} {m n : ℕ} {a b : E → V} {p : Fin (m+1) → V}
    {c d : E → F} {q : Fin (m+1) → F}
    {L : List (Record (E ⊕ Fin (m+1)) (F ⊕ Unit))} {x : F ⊕ Unit}
    {U W D : Set Sphere}

def isCap : F ⊕ Unit → Prop := Sum.elim (fun _ ↦ False) (fun _ ↦ True)

lemma cap_cut (c d : E → F) (q : Fin (m+1) → F) :
    partitionBy (sideA c q) (sideB d) isCap (range Sum.inr) := by
  intro e
  cases e <;> simp [sideA,sideB,isCap]

lemma rim_loop (a b : E → V) (k : Injective p) :
    Carve.Loop (first a p) (last b p) univ p Sum.inr :=
  ⟨k,Sum.inr_injective,subset_univ _,fun _ ↦ .inl ⟨rfl,rfl⟩⟩

def platter (a b : E → V) (c d : E → F) (p : Fin (m+1) → V) (q : Fin (m+1) → F)
    (L : List (Record (E ⊕ Fin (m+1)) (F ⊕ Unit))) (x : F ⊕ Unit) :=
  Cluster (first a p) (last b p) (sideA c q) (sideB d) (active (first a p) (last b p)) L x

lemma cap [Finite E] (h : platter a b c d p q L x) (t : Fold (first a p) (last b p) (names L))
    (k : Injective p) (l : 0 < m) :
    ∃ U, Sheet (first a p) (last b p) p Sum.inr (upper (names L) (first a p) (last b p))
      (lower (names L)) (bend (names L) (first a p) (last b p)) U := by
  have neck := t.loop (rim_loop a b k) l
  obtain ⟨U,W,g⟩ := code t neck.jordan (cap_cut c d q) h
  refine ⟨U,t.picture,rim_loop a b k,neck.contacts (trace_poly _ _ _ (finite_range _))
    g.sides.region,neck.jordan.frontier g.sides.region,?_⟩
  intro i
  cases i with
  | inl e =>
    have sub := g.flip.edges (e := .inl e) (by simp) id
    rw [g.circle.closure g.sides.symm.region] at sub
    apply disjoint_left.mpr
    intro z m l
    exact (sub m).elim (disjoint_left.mp g.sides.apart l) (g.sides.region.2.1 l)
  | inr i =>
    apply disjoint_left.mpr
    intro z m l
    exact g.sides.region.2.1 l (neck.sub i m)

end Book

end GroupOptimization.GeneralDeltaIP.Astra.Disk
