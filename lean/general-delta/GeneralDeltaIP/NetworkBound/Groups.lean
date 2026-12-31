import GeneralDeltaChallenges.Network
import GeneralDeltaIP.Lanes.Basic

/-! # Disjoint supports for the selected groups of ports -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Flow.Wiring

open Finset Matrix Module Cap
open scoped Classical

open Relation DirectedPaths

variable {I V : Type} {f : I → Dart V} {D : Digraph (State V)}
    {W A B : Set V} {x y z : State V} {w m n k p q : ℕ}
    {τ : Terminals V w} {M : Ports m w} {a : Bool → Fin (8*k) → Fin w}
    {X : Fin m → Set V} {Y : Fin (8*k) → Set V} {l r : ℕ}

def group (a : Bool → Fin (8*k) → Fin w) (M : Ports m w) (X : Fin m → Set V)
    (Y : Fin (8*k) → Set V) (l : ℕ) : Set V :=
  {v | (∃ j, inLane a l (M (j,false)) ∧ v ∈ X j) ∨
       (∃ i, lane k i = l ∧ v ∈ Y i)}

theorem lane_unique (sel : Selection M a) {z : Bool × Fin w}
    (h : inLane a l z) (g : inLane a r z) : l = r := by
  obtain ⟨i,li,ai⟩ := h
  obtain ⟨j,lj,aj⟩ := g
  have eq := (sel.ordered _).injective (ai.trans aj.symm)
  subst j
  exact li.symm.trans lj

theorem same_label (sel : Selection M a) (j : Fin m) (d : Bool) :
    inLane a l (M (j,false)) ↔ inLane a l (M (j,d)) := by
  cases d
  · exact Iff.rfl
  exact sel.closed j l

theorem separate (sel : Selection M a) (out : OutsidePairs f W τ M X)
    (dis : Pairwise fun i j ↦ Disjoint (Y i) (Y j)) (sub : ∀ i, Y i ⊆ W)
    (only : ∀ i d j, (τ (d,j)).1 ∈ Y i → a d i = j) (ne : l ≠ r) :
    Disjoint (group a M X Y l) (group a M X Y r) := by
  have cross {v : V} {j i} {l : ℕ} (h : inLane a l (M (j,false)))
      (hx : v ∈ X j) (hy : v ∈ Y i) : l = lane k i := by
    obtain ⟨d,eq⟩ := out.only j v hx (sub i hy)
    apply lane_unique sel ((same_label sel j d).mp h)
    exact ⟨i,rfl,only i _ _ (eq ▸ hy)⟩
  apply Set.disjoint_left.mpr
  rintro v (⟨i,h,x⟩|⟨i,h,x⟩) (⟨j,g,y⟩|⟨j,g,y⟩)
  · have eq : i = j := by_contra fun d ↦ Set.disjoint_left.mp (out.disjoint d) x y
    subst j
    exact ne (lane_unique sel h g)
  · exact ne ((cross h x y).trans g)
  · exact ne (h.symm.trans (cross g y x).symm)
  have eq : i = j := by_contra fun d ↦ Set.disjoint_left.mp (dis d) x y
  subst j
  exact ne (h.symm.trans g)

end GroupOptimization.GeneralDeltaIP.Flow.Wiring
