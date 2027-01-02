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

def linkingMarks_aux_graph (Ψ : Subgraph H) : Digraph (State V) :=
  ⟨fun x y ↦ ∃ e, Ψ.arc e x y⟩

def linkingMarks_aux_reach (Ψ : Subgraph H) (x y : State V) :=
  ∃ W : Walk (State V) E, W.InCover Ψ ∧ W.first = x ∧ W.last = y

omit [Fintype V] [Fintype E] in
lemma linkingMarks_aux_list {x y : State V} (h : linkingMarks_aux_reach Ψ x y) :
    ∃ L : DirectedPaths.DirWalk (linkingMarks_aux_graph Ψ), L.start = x ∧ L.finish = y ∧
      ∀ z ∈ L.verts, z ∈ Ψ.states := by
  obtain ⟨W, hw, rfl, rfl⟩ := h
  have hn : List.ofFn W.vertex ≠ [] := by simp
  have hc : (List.ofFn W.vertex).IsChain (linkingMarks_aux_graph Ψ).Adj := by
    apply List.isChain_ofFn.mpr
    intro i hi
    exact ⟨_, hw.2 ⟨i,by omega⟩⟩
  refine ⟨⟨List.ofFn W.vertex, hn, hc⟩, List.head_ofFn hn, List.getLast_ofFn hn, ?_⟩
  intro z hz
  exact hw.1 (List.mem_ofFn.mp hz)

omit [Fintype V] [Fintype E] in
lemma linkingMarks_aux_walk (L : DirectedPaths.DirWalk (linkingMarks_aux_graph Ψ))
    (hs : ∀ z ∈ L.verts, z ∈ Ψ.states) :
    ∃ W : Walk (State V) E, W.InCover Ψ ∧ W.first = L.start ∧ W.last = L.finish ∧
      List.ofFn W.vertex = L.verts := by
  have pos := List.length_pos_iff.mpr L.nonempty
  let m := L.verts.length - 1
  have he : m + 1 = L.verts.length := by dsimp [m]; omega
  let v := fun i : Fin (m + 1) ↦ L.verts[i.val]'(by omega)
  have hv : List.ofFn v = L.verts := by
    apply List.ext_getElem
    · simpa using he
    intro i hi hi'
    rw [List.getElem_ofFn]
  have a : ∀ i : Fin m, ∃ e, Ψ.arc e (v i.castSucc) (v i.succ) :=
    fun i ↦ List.isChain_iff_getElem.mp L.chain i.val (by omega)
  choose e ha using a
  refine ⟨⟨m,v,e⟩, ⟨?_,ha⟩, ?_, ?_, hv⟩
  · rintro _ ⟨i,rfl⟩
    exact hs _ (List.getElem_mem _)
  · exact (List.head_eq_getElem L.nonempty).symm
  · exact (List.getLast_eq_getElem L.nonempty).symm

omit [Fintype V] [Fintype E] in
lemma linkingMarks_aux_path (L : DirectedPaths.DirPath (linkingMarks_aux_graph Ψ))
    (hs : ∀ z ∈ L.verts, z ∈ Ψ.states) :
    ∃ P : Path Ψ, P.first = L.start ∧ P.last = L.finish ∧
      ∀ z, z ∈ P.states ↔ z ∈ L.verts := by
  obtain ⟨W, hw, hf, hl, he⟩ := linkingMarks_aux_walk L.toDirWalk hs
  have hi : Function.Injective W.vertex := List.nodup_ofFn.mp (he.symm ▸ L.nodup)
  refine ⟨⟨W,hw,hi⟩,hf,hl,fun z ↦ ?_⟩
  change z ∈ Set.range W.vertex ↔ z ∈ L.verts
  rw [← he, List.mem_ofFn]
  rfl

open private LinkedFence.join LinkedFence.join_start LinkedFence.join_finish from GroupOptimization.EP.WellLinkedFence

omit [Fintype V] [Fintype E] in
lemma linkingMarks_aux_trans {x y z : State V}
    (p : linkingMarks_aux_reach Ψ x y) (q : linkingMarks_aux_reach Ψ y z) :
    linkingMarks_aux_reach Ψ x z := by
  obtain ⟨P, hx, hy, hp⟩ := linkingMarks_aux_list p
  obtain ⟨Q, hy', hz, hq⟩ := linkingMarks_aux_list q
  have e := hy.trans hy'.symm
  obtain ⟨W, hw, hf, hl, _⟩ := linkingMarks_aux_walk (LinkedFence.join P Q e)
    (fun t ht ↦ (List.mem_append.mp ht).elim (hp t) (fun h ↦ hq t (List.mem_of_mem_tail h)))
  exact ⟨W, hw, hf.trans ((LinkedFence.join_start e).trans hx),
    hl.trans ((LinkedFence.join_finish e).trans hz)⟩

omit [Fintype V] [Fintype E] in
lemma linkingMarks_aux_bad (hM : MarkedPath H q d A Ω M) {X : Finset V}
    (hX : X.card < d) :
    (A.filter fun v ↦ ¬ Good H X (Ω X) v).card ≤ X.card := by
  have a := hM.size
  have b := (hM.afterDeletion X hX).2.2
  have c := Finset.card_filter_add_card_filter_not (s := A) (Good H X (Ω X))
  omega

end
end GroupOptimization.DeltaModularIP.Words
end
