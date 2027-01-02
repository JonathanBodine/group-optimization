import GroupOptimization.DeltaModularIP.CutTheoremForSignedGraphs.DifferenceOfBoundedRankHelpers

noncomputable section

namespace GroupOptimization.DeltaModularIP.Cut

open Matrix Module
open scoped Classical

variable {V E R G I J K : Type}

/-! ## Statements -/

open PortGraph
open DirectedPaths
open Shared.Flow
open private extendDerivation from GroupOptimization.EP.CharacterCut
open private GainGraphs.independent_column_selection from GroupOptimization.EP.CharacterCut

/-!
For I.17–I.22, H denotes the graph currently under consideration. Every
object deletion from H° inherits the packing bound, the missing label and
the rank bound of Proposition I.14. Conversely, a graph with these data
can serve as its own H° with no deletions. In I.21 and I.22 the additional
rank stability of H♮ is explicit.
-/

section

variable [AddCommGroup G] [Fintype E] [Fintype R]
  (H : PortGraph V E R G) (ψ : AddChar G ℂ) (ω : ℂˣ)

private theorem rankStableGraph_aux_mono {O P : Set (Object E R)} (ho : O ⊆ P) :
    (H.YAfter ψ ω P).rank ≤ (H.YAfter ψ ω O).rank := by
  let k : {f : R // Sum.inr f ∉ P} → {f : R // Sum.inr f ∉ O} :=
    fun f ↦ ⟨f.val,fun h ↦ f.property (ho h)⟩
  refine le_trans ?_ ((H.YAfter ψ ω O).rank_submatrix_le k k)
  apply rankStableGraph_aux_rank (M := H.incidentTransitions P)
  intro i j
  have a (χ : AddChar G ℂ) : rationalFunctions_aux_rel (H.incidentTransitions P)
      (H.ΨAfter χ O (k i) (k j)) (H.ΨAfter χ P i j) := by
    simp only [ΨAfter,Matrix.submatrix_apply,← deletingObjects_aux_keep]
    exact deletingObjects_aux_inverse (deletingObjects_aux_further H χ O ho)
      (deletingObjects_aux_unit H χ P).ne_zero _ _
  rw [Matrix.submatrix_apply,rankStableGraph_aux_entry,rankStableGraph_aux_entry,
      sub_eq_add_neg,sub_eq_add_neg]
  exact rationalFunctions_aux_add (a 1) (rationalFunctions_aux_neg (rationalFunctions_aux_mul
    (rationalFunctions_aux_mul (rationalFunctions_aux_const _ _) (a ψ))
    (rationalFunctions_aux_const _ _)))

end

/-- Lemma I.17 (A rank-stable graph). For H° and its rescaling from
Proposition I.14, delete at most 4c b₀ objects. In the remaining graph
H♮ no deletion of at most b₀ more objects changes the rank of Y. -/
theorem rankStableGraph [Fintype V] [Fintype E] [Fintype R] [AddCommGroup G] [Fintype G]
    (H : PortGraph V E R G) (q : ℕ) (hq : H.PackingAtMost q) (hG : 2 ≤ Fintype.card G)
    (ρ : G) (hρ : H.Missing ρ) (ψ : AddChar G ℂ) (hψ : ψ ≠ 1)
    (ω : ℂˣ) (hY : (H.Y ψ ω).rank ≤ 4 * c G) :
    ∃ O₁ : Set (Object E R), O₁.ncard ≤ 4 * c G * b₀ G q ∧
      ∀ O : Set (Object E R), Disjoint O O₁ → O.ncard ≤ b₀ G q →
        (H.YAfter ψ ω (O₁ ∪ O)).rank = (H.YAfter ψ ω O₁).rank := by
  have first (O : Set (Object E R)) : (H.YAfter ψ ω O).rank ≤ (H.Y ψ ω).rank :=
    differenceOfBoundedRank_aux_transfer H ψ ω O _ (fun _ _ ↦ Or.inl rfl)
  let r := fun O ↦ (H.YAfter ψ ω O).rank
  let b := b₀ G q
  have descend (n : ℕ) (O : Set (Object E R)) (hr : r O ≤ n) :
      ∃ P : Set (Object E R), P.ncard ≤ O.ncard + n * b ∧
        ∀ D : Set (Object E R), Disjoint D P → D.ncard ≤ b → r (P ∪ D) = r P := by
    induction n generalizing O with
    | zero =>
      refine ⟨O,by simp,fun D _ _ ↦ le_antisymm
        (rankStableGraph_aux_mono H ψ ω Set.subset_union_left) (hr.trans (Nat.zero_le _))⟩
    | succ n ih =>
      by_cases hs : ∀ D : Set (Object E R), Disjoint D O → D.ncard ≤ b → r (O ∪ D) = r O
      · exact ⟨O,Nat.le_add_right ..,hs⟩
      push Not at hs
      obtain ⟨D,_,hd,hne⟩ := hs
      have lt : r (O ∪ D) < r O :=
        lt_of_le_of_ne (rankStableGraph_aux_mono H ψ ω Set.subset_union_left) hne
      obtain ⟨P,hp,stable⟩ := ih (O ∪ D) (by omega)
      refine ⟨P,hp.trans ?_,stable⟩
      rw [Nat.succ_mul]
      have card := Set.ncard_union_le O D
      omega
  obtain ⟨P,hp,h⟩ := descend (4 * c G) ∅ ((first ∅).trans hY)
  refine ⟨P,by simpa using hp,fun D hd hc ↦ ?_⟩
  refine Eq.trans ?_ (h D hd hc)
  dsimp only [r]
  exact congrArg (fun inst ↦ @Matrix.rank _ _ _ inst _ (H.YAfter ψ ω (P ∪ D)))
    (Subsingleton.elim _ _)

end GroupOptimization.DeltaModularIP.Cut
end
