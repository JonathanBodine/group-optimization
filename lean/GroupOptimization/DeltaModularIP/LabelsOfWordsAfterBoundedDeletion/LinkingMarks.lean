import GroupOptimization.DeltaModularIP.DirectedGridTheorem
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

/-- Lemma K.2 (Linking marks). Under (M), let m ≤ d. Any two sets each choosing one
state over each of m distinct marks admit a linkage of order m in the double cover. -/
theorem linkingMarks (hM : MarkedPath H q d A Ω M) (m : ℕ) (hm : m ≤ d)
    (S T : Set (State V)) (hS : OverMarks A S m) (hT : OverMarks A T m) :
    ∃ P : Fin m → Path (cover H), Linkage P S T := by
  let D := linkingMarks_aux_graph (cover H)
  have avoid (Z : Finset (State V)) (hz : Z.card < m) :
      ∃ s ∈ S.toFinset, ∃ t ∈ T.toFinset, DirectedPaths.WalkAvoiding D s t Z := by
    let X := Z.image Prod.fst
    have hx : X.card < m := Finset.card_image_le.trans_lt hz
    have hxd := hx.trans_le hm
    obtain ⟨w,hw⟩ := (hM.afterDeletion X hxd).1
    have good (U : Set (State V)) (hu : OverMarks A U m) :
        ∃ x ∈ U.toFinset, Communicate (delete H X) x w := by
      by_contra! h
      let B := A.filter fun v ↦ ¬ Good H X (Ω X) v
      have le : U.ncard ≤ (B : Set V).ncard := by
        apply Set.ncard_le_ncard_of_injOn Prod.fst _ hu.1
        intro x hx
        exact Finset.mem_filter.mpr ⟨hu.2.2 x hx, fun hg ↦
          h x (Set.mem_toFinset.mpr hx) (hg.2 x.2 w hw)⟩
      rw [Set.ncard_coe_finset, hu.2.1] at le
      exact hx.not_ge (le.trans (linkingMarks_aux_bad hM hxd))
    obtain ⟨s,hs,hsw⟩ := good S hS
    obtain ⟨t,ht,htw⟩ := good T hT
    obtain ⟨L,hl,hr,hv⟩ := linkingMarks_aux_list
      (linkingMarks_aux_trans (Ψ := delete H X) (x := s) (y := w) (z := t) hsw.1 htw.2)
    have hc : L.verts.IsChain D.Adj :=
      L.chain.imp fun _ _ ⟨e,he⟩ ↦ ⟨e,he.2.2⟩
    exact ⟨s,hs,t,ht,⟨L.verts,L.nonempty,hc⟩,hl,hr,
      fun x hmem hZ ↦ hv x hmem (Finset.mem_image_of_mem Prod.fst hZ)⟩
  obtain ⟨L,hs,ht⟩ := mengersTheorem D S.toFinset T.toFinset m avoid
  choose P hf hl hv using fun i ↦ linkingMarks_aux_path (L.paths i) (fun _ _ ↦ Set.mem_univ _)
  refine ⟨P, fun i ↦ ⟨?_, ?_⟩, ?_⟩
  · rw [hf]
    exact Set.mem_toFinset.mp (hs (Finset.mem_image_of_mem _ (Finset.mem_univ i)))
  · rw [hl]
    exact Set.mem_toFinset.mp (ht (Finset.mem_image_of_mem _ (Finset.mem_univ i)))
  · intro i j hij
    exact Set.disjoint_left.mpr fun x a b ↦
      L.disjoint hij ((hv i x).mp a) ((hv j x).mp b)

end
end GroupOptimization.DeltaModularIP.Words
end
