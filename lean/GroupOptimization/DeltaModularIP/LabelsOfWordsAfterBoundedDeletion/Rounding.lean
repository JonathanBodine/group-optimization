import GroupOptimization.DeltaModularIP.LabelsOfWordsAfterBoundedDeletion.LinkingMarksHelpers
import GroupOptimization.DeltaModularIP.LabelsOfWordsAfterBoundedDeletion.RoundingHelpers
import GroupOptimization.DeltaModularIP.Shared.Flow.PureOrder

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
open Shared

private def rounding_aux_graph (Ψ : Subgraph H) : Digraph (Flow.State V) :=
  ⟨fun x y ↦ ∃ e, Ψ.arc e (rounding_aux_code.symm x) (rounding_aux_code.symm y)⟩

omit [Fintype E] [Fintype V] in
private lemma rounding_aux_display (hH : Loopless H) (hΨ : Ψ.MateClosed) :
    Flow.Displays (rounding_aux_dart hH) (rounding_aux_graph Ψ) := by
  constructor
  · intro x y h
    obtain ⟨e,he⟩ := h
    exact ⟨e,(rounding_aux_goes hH _ _ _).mpr (Ψ.valid he).2.2⟩
  · rintro x y ⟨e,h⟩
    refine ⟨e,?_⟩
    rw [rounding_aux_back, rounding_aux_back]
    exact (hΨ.2 _ _ _).mp h

omit [Fintype E] in
private lemma rounding_aux_joins {P : Fin n → Path Ψ} {S : Set (State V)}
    (h : Linkage P S (mates S)) :
    Flow.Joins (rounding_aux_graph Ψ) (rounding_aux_set S)
      ((rounding_aux_set S).image Flow.mate) n := by
  let v := fun i j ↦ rounding_aux_code ((P i).vertex j)
  have hc (i) : (List.ofFn (v i)).IsChain (rounding_aux_graph Ψ).Adj := by
    apply List.isChain_ofFn.mpr
    intro j hj
    refine ⟨(P i).edge ⟨j,by omega⟩,?_⟩
    simp only [v, Equiv.symm_apply_apply]
    exact (P i).inside.2 ⟨j,by omega⟩
  let Q : Fin n → DirectedPaths.DirPath (rounding_aux_graph Ψ) :=
    fun i ↦ ⟨⟨List.ofFn (v i), by simp, hc i⟩,
      List.nodup_ofFn.mpr (rounding_aux_code.injective.comp (P i).simple)⟩
  have dis : Pairwise fun i j ↦ (Q i).verts.Disjoint (Q j).verts := by
    intro i j hij x hx hy
    obtain ⟨l,rfl⟩ := List.mem_ofFn.mp hx
    obtain ⟨m,he⟩ := List.mem_ofFn.mp hy
    exact Set.disjoint_left.mp (h.2 hij) (Set.mem_range_self l)
      ⟨m,rounding_aux_code.injective he⟩
  refine ⟨⟨Q,dis⟩,?_,?_⟩
  · intro x hx
    simp only [DirectedPaths.Linkage.starts, Finset.mem_image] at hx
    obtain ⟨i,_,rfl⟩ := hx
    have eq : (Q i).start = rounding_aux_code (P i).first := List.head_ofFn (Q i).nonempty
    change (Q i).start ∈ _
    rw [eq]
    exact Finset.mem_image_of_mem _ (Set.mem_toFinset.mpr (h.1 i).1)
  · intro x hx
    simp only [DirectedPaths.Linkage.ends, Finset.mem_image] at hx
    obtain ⟨i,_,rfl⟩ := hx
    have eq : (Q i).finish = rounding_aux_code (P i).last := List.getLast_ofFn (Q i).nonempty
    change (Q i).finish ∈ _
    obtain ⟨s,hs,he⟩ := (h.1 i).2
    rw [eq, ← he, rounding_aux_mate]
    exact Finset.mem_image_of_mem _ (Finset.mem_image_of_mem _ (Set.mem_toFinset.mpr hs))

omit [Fintype E] in
private lemma rounding_aux_path {S : Set (State V)} (hS : S ⊆ Ψ.states)
    {T : Finset (Flow.State V)} (sub : T ⊆ rounding_aux_set S)
    (L : List (Flow.State V)) (hl : Flow.RegularPath (rounding_aux_graph Ψ) T L) :
    ∃ P : Path Ψ, Representative P S ∧ P.vertices ⊆ (Flow.used L : Set V) := by
  obtain ⟨chain,nd,ne,hs,ht⟩ := hl
  have inside (z) (hz : z ∈ L) : rounding_aux_code.symm z ∈ Ψ.states := by
    obtain ⟨j,hj,rfl⟩ := List.mem_iff_getElem.mp hz
    cases j with
    | zero =>
      rw [← List.head_eq_getElem ne]
      exact hS ((rounding_aux_mem S _).mp (sub hs))
    | succ j =>
      obtain ⟨e,he⟩ := List.isChain_iff_getElem.mp chain j hj
      exact (Ψ.valid he).2.1
  let l := L.map rounding_aux_code.symm
  have hn : l ≠ [] := by simpa [l] using ne
  have hc : l.IsChain (linkingMarks_aux_graph Ψ).Adj := (List.isChain_map _).mpr chain
  have hd : (l.map Prod.fst).Nodup := by
    unfold l
    rw [List.map_map]
    exact nd
  let Q : DirectedPaths.DirPath (linkingMarks_aux_graph Ψ) :=
    ⟨⟨l, hn, hc⟩, hd.of_map _⟩
  have mem (z) (hz : z ∈ Q.verts) : z ∈ Ψ.states := by
    obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hz
    exact inside _ hw
  obtain ⟨P,hf,he,hv⟩ := linkingMarks_aux_path Q mem
  refine ⟨P, ⟨?_,?_,?_⟩,?_⟩
  · intro x hx y hy
    exact List.inj_on_of_nodup_map hd ((hv x).mp hx) ((hv y).mp hy)
  · rw [hf, show Q.start = rounding_aux_code.symm (L.head ne) from List.head_map hn]
    exact (rounding_aux_mem _ _).mp (sub hs)
  · have a := (rounding_aux_mem _ _).mp (sub ht)
    rw [rounding_aux_back] at a
    rw [he, show Q.finish = rounding_aux_code.symm (L.getLast ne) from List.getLast_map hn]
    exact ⟨_,a,signsAlongTheDoubleCover_aux_mate _⟩
  · rintro _ ⟨x,hx,rfl⟩
    obtain ⟨w,hw,rfl⟩ := List.mem_map.mp ((hv x).mp hx)
    exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨w,hw,rfl⟩)

/-- Lemma K.4 (Rounding). With the standing assumptions through Section K.7, round
a linkage in a mate-closed subgraph to at least (n − q)/2 mate-free paths disjoint
over H. The inequality counts paths without rounding down half-integers. -/
theorem rounding (hM : MarkedPath H q d A Ω M) (Ψ : Subgraph H) (hΨ : Ψ.MateClosed)
    (S : Set (State V)) (hS : S ⊆ Ψ.states) (hfree : MateFree S)
    (hlink : ∃ P : Fin n → Path Ψ, Linkage P S (mates S)) :
    ∃ (m : ℕ) (T : Fin m → Path Ψ), n ≤ 2 * m + q ∧
      (∀ i, Representative (T i) S) ∧
      Pairwise fun i j ↦ DisjointOver (T i).states (T j).states := by
  obtain ⟨L,hL⟩ := hlink
  obtain ⟨T,sub,card,m,P,count,paths,dis⟩ :=
    Flow.looseLinkage _ _ (rounding_aux_display hM.loopless hΨ) q
      (rounding_aux_pack hM.loopless hM.packing) _ n
      (rounding_aux_sheet hfree) (rounding_aux_joins hL)
  choose Q good used using fun i ↦ rounding_aux_path hS sub (P i) (paths i)
  refine ⟨m,Q,card.trans count,good,fun i j hij ↦ ?_⟩
  exact Set.disjoint_left.mpr fun _ x y ↦
    Finset.disjoint_left.mp (dis hij) (used i x) (used j y)

end
end GroupOptimization.DeltaModularIP.Words
end
