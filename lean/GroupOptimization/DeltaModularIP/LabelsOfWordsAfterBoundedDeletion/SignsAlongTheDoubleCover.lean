import GroupOptimization.DeltaModularIP.CutTheoremForSignedGraphs.UnbalancedClosedWalks
import GroupOptimization.DeltaModularIP.LabelsOfWordsAfterBoundedDeletion.Definitions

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

omit [Fintype E] [Fintype V] in
private lemma signsAlongTheDoubleCover_aux_inj (C : DirectedCycle H) (hf : MateFree C.states) :
    Function.Injective C.edge := by
  have conflict (i j : Fin C.length) (he : C.state i = mate (C.state j)) : False := by
    have h := hf (Set.mem_range_self i) (Set.mem_range_self j) (by rw [he]; rfl)
    exact signsAlongTheDoubleCover_aux_distinct _ (h.symm.trans he)
  intro i j h
  have a := C.follows i
  rw [h] at a
  rcases a with ⟨a,b⟩ | ⟨a,b⟩ <;> rcases C.follows j with ⟨c,d⟩ | ⟨c,d⟩
  · exact C.state.injective (a.trans c.symm)
  · exact (conflict _ _ (b.trans (congrArg mate c.symm))).elim
  · exact (conflict _ _ (b.trans (congrArg mate c.symm))).elim
  · exact C.state.injective (a.trans c.symm)

private def signsAlongTheDoubleCover_aux_ports (H : SignedGraph V E) (hH : Loopless H) :
    Cut.PortGraph V E Empty (ZMod 2) :=
  ⟨H, hH, Empty.elim, Empty.elim, ∅, 0, 0⟩

/-- Lemma K.1 (Signs along the double cover). Projection gives the product of the
endpoint signs. A negative closed walk contains an unbalanced cycle, and a mate-free
directed cycle projects to a cycle whose edge set is a word of the same label. -/
theorem signsAlongTheDoubleCover (H : SignedGraph V E) (hH : Loopless H)
    (hq : H.PackingAtMost q) (γ : E → G) :
    (∀ W : Walk (State V) E, W.InCover (cover H) →
      W.project.InGraph H ∧ W.project.first = W.first.1 ∧ W.project.last = W.last.1 ∧
        W.project.sign H = W.first.2 * W.last.2) ∧
    (∀ W : Walk V E, W.InGraph H → W.first = W.last → W.sign H = -1 →
      ∃ C : H.Cycle, C.Unbalanced ∧ Set.range C.vertex ⊆ Set.range W.vertex ∧
        Set.range C.edge ⊆ Set.range W.edge) ∧
    ∀ C : DirectedCycle H, MateFree C.states → C.ProjectsToWord γ := by
  refine ⟨?_, ?_, ?_⟩
  · intro W h
    have ha (i : Fin W.length) := signsAlongTheDoubleCover_aux_join (H := H) (h.2 i)
    refine ⟨fun i ↦ (ha i).1, rfl, rfl, ?_⟩
    let f := fun i ↦ (W.vertex i).2
    have ht := (Fin.prod_univ_succ f).symm.trans (Fin.prod_univ_castSucc f)
    change (∏ i, H.σ (W.edge i)) = f 0 * f (Fin.last _)
    simp_rw [fun i ↦ (ha i).2]
    rw [Finset.prod_mul_distrib]
    change (∏ i : Fin W.length, f i.castSucc) * (∏ i : Fin W.length, f i.succ) = _
    calc
      _ = ((∏ i : Fin W.length, f i.castSucc) * f (Fin.last _)) *
          (∏ i : Fin W.length, f i.succ) * f (Fin.last _) := by
            rw [mul_right_comm _ (f (Fin.last _)), mul_assoc, Int.units_mul_self, mul_one]
      _ = _ := by rw [← ht, mul_assoc (f 0), Int.units_mul_self, mul_one]
  · intro W hw hc hn
    obtain ⟨C, hC, sub⟩ :=
      (Cut.unbalancedClosedWalks (signsAlongTheDoubleCover_aux_ports H hH)).1
        W.length W.vertex W.edge hc hw hn
    refine ⟨C, hC, ?_, sub⟩
    rintro _ ⟨i,rfl⟩
    obtain ⟨j,hj⟩ := sub (Set.mem_range_self i)
    have he := hw j
    rw [hj] at he
    have h' : H.Joins (C.edge i) (C.vertex i) (C.vertex (SignedGraph.next i)) := C.follows i
    rcases he with ⟨e,f⟩ | ⟨e,f⟩ <;> rcases h' with ⟨a,b⟩ | ⟨a,b⟩ <;>
      first | exact ⟨_, e.symm.trans a⟩ | exact ⟨_, f.symm.trans b⟩
  · intro C hf
    have inj := signsAlongTheDoubleCover_aux_inj C hf
    let D : H.Cycle := ⟨C.length, C.positive,
      ⟨fun i ↦ (C.state i).1, fun i j e ↦ C.state.injective
        (hf (Set.mem_range_self i) (Set.mem_range_self j) e)⟩,
      ⟨C.edge, inj⟩, fun i ↦ (signsAlongTheDoubleCover_aux_join (C.follows i)).1⟩
    refine ⟨D, rfl, rfl, ⟨⟨_, Finset.mem_image_of_mem C.edge
      (Finset.mem_univ (⟨0, C.positive⟩ : Fin C.length))⟩, ?_⟩, Finset.sum_image inj.injOn⟩
    intro v
    let f := fun x : State V ↦ if v = x.1 then (x.2 : ℤ) else 0
    have inc (e : E) (x y : State V) (a : H.CoverArc e x y) :
        H.incidence v e = f x - f y := by
      rcases a with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;>
        simp [incidence, mate, f] <;> split_ifs <;> ring
    rw [Finset.sum_image inj.injOn]
    simp_rw [fun i ↦ inc _ _ _ (C.follows i), signsAlongTheDoubleCover_aux_next]
    rw [Finset.sum_sub_distrib, Equiv.sum_comp (finRotate C.length) (fun i ↦ f (C.state i)),
      sub_self]

end
end GroupOptimization.DeltaModularIP.Words
end
