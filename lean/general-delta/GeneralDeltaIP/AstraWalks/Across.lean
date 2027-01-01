import GeneralDeltaIP.AstraWalks.Crawl

/-! # Concatenation along an interval, with the two end crossings omitted -/
noncomputable section
namespace GroupOptimization.GeneralDeltaIP.AstraWalks.Returns
open GeneralDeltaIP.Flow GainGraphs Finset Marks DirectedPaths FenceClosure Orbits
open scoped Classical

variable {V I G : Type} {f : I → Dart V} {γ δ : I → G} {X R : Finset V} {S : Finset I}
  {x y z : State V} {T : Finset (State V)} {i : I} {φ : State V → G}
  {Ω : Finset V → Finset (State V)} {D : Digraph (State V)} {r w n m b p : ℕ}


open Atoms
variable {a d e j : Cell r w} {h : a.Next d} {k : e.Next j} {F : Mosaic D r w}
  {s l q : ℕ} {A B : Set V} {C : Set (Cell r w)}


def Between (a d u : Fin w) := a ≤ u ∧ u ≤ d ∨ d ≤ u ∧ u ≤ a

def RunsRight (a : Fin r) (i j : Fin w) :=
  if a.val % 2 = 0 then i < j else j < i

theorem across_interval {i : Fin r} {s t : Fin w} (dir : RunsRight i s t)
    {U : Type} (A B : Fin w → U) (ρ : U → U → Prop)
    (trans : ∀ {x y z}, ρ x y → ρ y z → ρ x z)
    (cross : ∀ k, Between s t k → k ≠ s → k ≠ t → ρ (A k) (B k))
    (step : ∀ k l, Between s t k → Between s t l → Cell.Across (i,k) (i,l) → ρ (B k) (A l)) :
    ρ (B s) (A t) := by
  suffices ∀ j : Fin w, RunsRight i s j → Between s t j → ρ (B s) (A j) from
    this t dir (by unfold Between; omega)
  intro j left y
  induction h : s.val - j.val + (j.val - s.val) using Nat.strong_induction_on generalizing j with
  | ind n ih =>
    unfold RunsRight at left dir
    unfold Between at y
    have x : Between s t s := by unfold Between; omega
    by_cases unit : n = 1
    · apply step _ _ x y
      refine ⟨rfl,?_⟩
      split at left <;> simp only [*,↓reduceIte] <;> omega
    obtain ⟨k,a,b,c,d⟩ : ∃ k : Fin w, RunsRight i s k ∧ Between s t k ∧
        Cell.Across (i,k) (i,j) ∧ k ≠ t := by
      unfold RunsRight Between Cell.Across
      split at left <;> rename_i e <;> simp only [e,↓reduceIte] at dir ⊢
      · exact ⟨⟨j.val-1,by omega⟩,by simp only [Fin.lt_def,Fin.le_def,Ne,Fin.ext_iff,true_and]; omega⟩
      exact ⟨⟨j.val+1,by omega⟩,by simp only [Fin.lt_def,Fin.le_def,Ne,Fin.ext_iff,true_and]; omega⟩
    refine trans (trans (ih _ ?_ k a b rfl) (cross k b ?_ d)) (step _ _ b y c)
    · have e := c.2
      dsimp only at e
      unfold RunsRight at a
      split at e <;> rename_i u <;> simp only [u,↓reduceIte] at left a <;> omega
    intro eq
    subst k
    simp [RunsRight] at a

end GroupOptimization.GeneralDeltaIP.AstraWalks.Returns
