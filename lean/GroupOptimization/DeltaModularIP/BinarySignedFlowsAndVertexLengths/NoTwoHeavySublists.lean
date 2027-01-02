import GroupOptimization.DeltaModularIP.BinarySignedFlowsAndVertexLengths.Definitions

noncomputable section

namespace GroupOptimization.DeltaModularIP

open Matrix GroupSFM.Machine GainGraphs
open scoped Classical

variable {n m : ℕ}

open SignedFlows
open Filter Topology Finset
open Shared.Flow
open VertexLengths

/-- Equation (M.1) (Two disjoint heavy parts), in the proof of Lemma M.7.
Under the lemma's hypotheses with s ≥ 2 and induction at s − 1 on sublists,
either the conclusion already holds or no two sublists with disjoint vertex
unions both have mass at least P_{s−1}. The latter is the standing assumption
in the return-path argument. -/
theorem noTwoHeavySublists {V E G : Type} [Fintype V] [Fintype E]
    [AddCommGroup G] [Fintype G] (Γ : GainMultidigraph V E G) (hΓ : Γ.Loopless)
    (g cdl : ℕ) (hg : 2 ≤ g) (hG : Fintype.card G ≤ g) (hdl : 1 ≤ cdl)
    (w : E → ℝ) (hw : 0 ≤ w) (a₀ : ℝ) (s : ℕ) (hs : 2 ≤ s) (hs' : s ≤ cdl + 1)
    (L : CycleList Γ) (hcheap : ∀ i, ((L.C i).arcs.map w).sum < a₀)
    (hmass : (P g cdl s : ℝ) ≤ ∑ i, L.mass i) (hload : ∀ v, L.load v ≤ 1)
    (ih : ∀ S : CycleList Γ, S.Sublist L → (P g cdl (s - 1) : ℝ) ≤ ∑ i, S.mass i →
      S.ContainsDisjoint (s - 1) ∨ SurvivingSubgraph Γ w a₀ g cdl) :
    (L.ContainsDisjoint s ∨ SurvivingSubgraph Γ w a₀ g cdl) ∨
    ¬ ∃ A B : CycleList Γ, A.Sublist L ∧ B.Sublist L ∧ Disjoint A.vertices B.vertices ∧
      (P g cdl (s - 1) : ℝ) ≤ (∑ i, A.mass i) ∧ (P g cdl (s - 1) : ℝ) ≤ ∑ i, B.mass i := by
  clear hΓ hg hG hdl hw hs' hcheap hmass hload
  by_cases h : L.ContainsDisjoint s ∨ SurvivingSubgraph Γ w a₀ g cdl
  · exact .inl h
  right
  rintro ⟨A,B,hA,hB,hd,ha,hb⟩
  obtain ⟨a,pa⟩ := (ih A hA ha).resolve_right (fun t ↦ h (.inr t))
  obtain ⟨b,pb⟩ := (ih B hB hb).resolve_right (fun t ↦ h (.inr t))
  obtain ⟨f,hf⟩ := hA
  obtain ⟨g,hg'⟩ := hB
  let j : Fin (s-1) ⊕ Fin (s-1) → Fin L.count :=
    Sum.elim (fun i ↦ f (a i)) (fun i ↦ g (b i))
  have cross (i k) : Disjoint (L.C (f (a i))).verts (L.C (g (b k))).verts := by
    rw [← (hf _).1, ← (hg' _).1]
    exact Finset.disjoint_left.mpr fun v ha hb ↦
      Set.disjoint_left.mp hd (show v ∈ A.vertices from ⟨_,ha⟩) ⟨_,hb⟩
  have pw : Pairwise fun i k ↦ Disjoint (L.C (j i)).verts (L.C (j k)).verts := by
    rintro (i|i) (k|k) ne <;> simp only [j,Sum.elim_inl,Sum.elim_inr]
    · rw [← (hf _).1, ← (hf _).1]
      exact pa (fun e ↦ ne (congrArg Sum.inl e))
    · exact cross i k
    · exact (cross k i).symm
    · rw [← (hg' _).1, ← (hg' _).1]
      exact pb (fun e ↦ ne (congrArg Sum.inr e))
  have inj : Function.Injective j := by
    intro i k he
    by_contra ne
    have d : Disjoint (L.C (j i)).verts (L.C (j k)).verts := pw ne
    rw [he] at d
    have := (Finset.disjoint_self_iff_empty _).mp d
    exact (L.C (j k)).nonempty (by simpa [SimpleCycle.verts] using this)
  obtain ⟨t⟩ := Function.Embedding.nonempty_of_card_le
    (α := Fin s) (β := Fin (s-1) ⊕ Fin (s-1)) (by simp; omega)
  exact h (.inl ⟨t.trans ⟨j,inj⟩, fun _ _ n ↦ pw (t.injective.ne n)⟩)

end GroupOptimization.DeltaModularIP
end
