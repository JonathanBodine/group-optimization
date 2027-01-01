import GeneralDeltaIP.AstraWalks.RoundRank
import GeneralDeltaIP.AstraWalks.OddRemains
import GeneralDeltaIP.AstraWalks.CompressedJoins

/-! # Rank bound for all characters and arbitrary initial object nodes -/

noncomputable section
namespace GroupOptimization.GeneralDeltaIP.AstraWalks.Ports
open GeneralDeltaIP.Flow Signs DirectedPaths Finset Relation
open scoped Classical

variable {V I P : Type} {f : I → Dart V} {p : P → State V}
  {x y z : Node I P} {s : State V} {a b : Place V I P}
  {L : List (Node I P)} {W : List (Place V I P)} {i j : P}

open Equality Wick Pairings Matrix
variable {G : Type} [AddCommGroup G] {γ : Node I P → G} {χ : AddChar G ℂ}
open Trails
variable {S T₀ : Finset (Node I P)}

theorem physical_round [Fintype I] (f : I → Dart V) (p : P → State V) (q : ℕ)
    (pack : FewCycles f q) (S : Finset (Node I P))
    (cover : Covers (Edge (directed (dirs f p))) S) :
    ∃ X ⊆ S, X.card ≤ q ∧ Pairs (Edge (directed (dirs f p))) (S \ X) := by
  obtain ⟨B,h⟩ := oddRemnants _ (fun _ _ e ↦ (shows _).symmetric e) S cover
  obtain ⟨X,sub,le,matched⟩ := h.defects
  refine ⟨X,sub,le.trans (fewRemnants pack h),?_⟩
  convert matched using 1
  congr 2
  exact Subsingleton.elim ..

theorem pathRank : PathRank := by
  intro V I P G U W _ _ _ _ _ f p γ χ s t q n pack h
  have j := compressedJoins h
  rw [step_directions] at j
  have nz (e : Link f p) : twist (toll f p γ) χ e ≠ 0 := by
    unfold twist
    exact left_ne_zero_of_mul (show χ (charge (toll f p γ) e) * χ (-charge (toll f p γ) e) ≠ 0 from by
      rw [← AddChar.map_add_eq_mul,add_neg_cancel,AddChar.map_zero_eq_one]
      exact one_ne_zero)
  have dec : (fun a b : I ⊕ P ↦ instDecidableEqSum a b) =
      (fun a b ↦ Classical.propDecidable (a = b)) := Subsingleton.elim _ _
  have r := physical_round f p q pack
  rw [dec] at j r
  convert rank_of_round (dirs f p) q n (twist (toll f p γ) χ) s t
    r nz (by simp [twist,charge]) j using 6
  rfl

end GroupOptimization.GeneralDeltaIP.AstraWalks.Ports