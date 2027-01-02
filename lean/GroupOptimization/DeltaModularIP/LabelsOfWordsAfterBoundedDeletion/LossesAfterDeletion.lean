import GroupOptimization.DeltaModularIP.LabelsOfWordsAfterBoundedDeletion.LinkingMarksHelpers

noncomputable section

namespace GroupOptimization.DeltaModularIP.Words

open SignedGraph
open scoped Classical

variable {V E U G : Type} {H : SignedGraph V E} {a b n k : ℕ}

variable {Ψ : Subgraph H}

variable {q d b₀ r₀ : ℕ} {η : ℝ}

/-! ## Statements -/

section

variable [Fintype V] [Fintype E] [AddCommGroup G] [Fintype G]

variable {A : Finset V} {Ω : Finset V → Set (State V)} {M : Path (cover H)}

open private LinkedFence.join LinkedFence.join_start LinkedFence.join_finish from GroupOptimization.EP.WellLinkedFence

private def lossesAfterDeletion_aux_hits (P : Fin b → Path Ψ) (X : Finset V) :=
  {i | ¬ Disjoint (P i).vertices (X : Set V)}

omit [Fintype V] [Fintype E] in
private lemma lossesAfterDeletion_aux_count (P : Fin b → Path Ψ) {c : ℕ}
    (bound : ∀ v, {i | v ∈ (P i).vertices}.ncard ≤ c) (X : Finset V) :
    (lossesAfterDeletion_aux_hits P X).ncard ≤ c * X.card := by
  induction X using Finset.induction_on with
  | empty => simp [lossesAfterDeletion_aux_hits]
  | @insert v X hv ih =>
    have sub : lossesAfterDeletion_aux_hits P (insert v X) ⊆
        {i | v ∈ (P i).vertices} ∪ lossesAfterDeletion_aux_hits P X := by
      intro i hi
      obtain ⟨w,hw,hw'⟩ := Set.not_disjoint_iff.mp hi
      rcases Finset.mem_insert.mp hw' with rfl | hx
      · exact Or.inl hw
      · exact Or.inr (Set.not_disjoint_iff.mpr ⟨w,hw,hx⟩)
    rw [Finset.card_insert_of_notMem hv, Nat.mul_succ, Nat.add_comm]
    exact (Set.ncard_le_ncard sub).trans ((Set.ncard_union_le _ _).trans
      (Nat.add_le_add (bound v) ih))

omit [Fintype V] [Fintype E] in
private lemma lossesAfterDeletion_aux_congested (P : Fin b → Path Ψ) {c : ℕ}
    (hc : CongestionAtMost P c) (X : Finset V) :
    (lossesAfterDeletion_aux_hits P X).ncard ≤ c * X.card := by
  apply lossesAfterDeletion_aux_count
  intro v
  let visits := {p : Σ i, Fin ((P i).length + 1) | ((P p.1).vertex p.2).1 = v}
  have sub : {i | v ∈ (P i).vertices} ⊆ Sigma.fst '' visits := by
    rintro i ⟨_, ⟨j,rfl⟩, h⟩
    exact ⟨⟨i,j⟩, h, rfl⟩
  exact (Set.ncard_le_ncard sub).trans ((Set.ncard_image_le (s := visits) (f := Sigma.fst)).trans (hc v))

omit [Fintype V] [Fintype E] in
private lemma lossesAfterDeletion_aux_avoids {X : Finset V} (P : Path (cover H))
    (h : Disjoint P.vertices (X : Set V)) :
    linkingMarks_aux_reach (delete H X) P.first P.last := by
  have hv : P.states ⊆ (delete H X).states :=
    fun x hx ↦ Set.disjoint_left.mp h (Set.mem_image_of_mem Prod.fst hx)
  exact ⟨P.toWalk, ⟨hv, fun i ↦ ⟨hv (Set.mem_range_self _), hv (Set.mem_range_self _),
    P.inside.2 i⟩⟩, rfl, rfl⟩

/-- Lemma K.3 (Losses after deletion). Under (M), let the columns be disjoint over H
with anchoring congestion at most ten. For |X| < d, all but at most 41|X| columns
survive deletion of X and communicate at both ends with every state of Ω_X. -/
theorem lossesAfterDeletion (hM : MarkedPath H q d A Ω M) (F : Fence (cover H) a b)
    (hcols : Pairwise fun i j ↦ DisjointOver (F.col i).states (F.col j).states)
    (hheads : Anchored A F.col 10) (X : Finset V) (hX : X.card < d) :
    losses F X (Ω X) ≤ 41 * X.card := by
  obtain ⟨heads, tails, ends, hh, ht⟩ := hheads
  let B := A.filter fun v ↦ ¬ Good H X (Ω X) v
  have hb : B.card ≤ X.card := linkingMarks_aux_bad hM hX
  let Z := X ∪ B
  have hz : Z.card ≤ X.card + X.card :=
    (Finset.card_union_le X B).trans (Nat.add_le_add_left hb _)
  have col : (lossesAfterDeletion_aux_hits F.col X).ncard ≤ 1 * X.card := by
    apply lossesAfterDeletion_aux_count
    intro v
    apply Set.ncard_le_one_iff_subsingleton.mpr
    intro i hi j hj
    exact Classical.byContradiction fun hn ↦ Set.disjoint_left.mp (hcols hn) hi hj
  have head := lossesAfterDeletion_aux_congested heads hh Z
  have tail := lossesAfterDeletion_aux_congested tails ht Z
  refine le_trans (b := (lossesAfterDeletion_aux_hits F.col X ∪
    (lossesAfterDeletion_aux_hits heads Z ∪ lossesAfterDeletion_aux_hits tails Z)).ncard)
    (Set.ncard_le_ncard ?_) ?_
  · intro i hi
    by_contra hu
    simp only [Set.mem_union, lossesAfterDeletion_aux_hits, Set.mem_ofPred_eq, not_or,
      not_not] at hu
    obtain ⟨hc,hd,he⟩ := hu
    obtain ⟨ha,hb',hc',ha'⟩ := ends i
    have good (v : V) (hv : v ∈ A) (hn : v ∉ Z) : Good H X (Ω X) v :=
      Classical.byContradiction fun bad ↦ hn (Finset.mem_union.mpr
        (Or.inr (Finset.mem_filter.mpr ⟨hv,bad⟩)))
    have hg := good _ ha (Set.disjoint_left.mp hd
      ⟨_, Set.mem_range_self 0, rfl⟩)
    have hg' := good _ ha' (Set.disjoint_left.mp he
      ⟨_, Set.mem_range_self (Fin.last _), rfl⟩)
    have sub : (X : Set V) ⊆ (Z : Set V) := Finset.subset_union_left
    have p := lossesAfterDeletion_aux_avoids _ (hd.mono_right sub)
    have r := lossesAfterDeletion_aux_avoids _ (he.mono_right sub)
    have t := lossesAfterDeletion_aux_avoids _ hc
    rw [hb'] at p
    rw [hc'] at r
    apply hi
    refine ⟨hc, fun y hy ↦ ?_⟩
    have l : linkingMarks_aux_reach (delete H X) y (heads i).first :=
      (hg.2 _ y hy).2
    have u : linkingMarks_aux_reach (delete H X) (tails i).last y :=
      (hg'.2 _ y hy).1
    have a := linkingMarks_aux_trans l p
    have b' := linkingMarks_aux_trans r u
    exact ⟨⟨linkingMarks_aux_trans t b', a⟩, ⟨b', linkingMarks_aux_trans a t⟩⟩
  · refine (Set.ncard_union_le _ _).trans ?_
    refine (Nat.add_le_add col ((Set.ncard_union_le _ _).trans
      (Nat.add_le_add head tail))).trans ?_
    omega

end
end GroupOptimization.DeltaModularIP.Words
end
