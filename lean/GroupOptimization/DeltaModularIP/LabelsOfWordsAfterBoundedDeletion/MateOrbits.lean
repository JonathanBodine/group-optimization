import GroupOptimization.DeltaModularIP.LabelsOfWordsAfterBoundedDeletion.MateOrbitsHelpers
import GroupOptimization.DeltaModularIP.LabelsOfWordsAfterBoundedDeletion.UnbalancedCyclesFromReturnsHelpers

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

private lemma mateOrbits_aux_free {U : Set (State V)} (h : StrongComponent (cover H) U)
    (ne : U ≠ mates U) : MateFree U := by
  intro x hx y hy e
  rcases mateOrbits_aux_pair e with a | rfl
  · exact a
  exact (ne (mateOrbits_aux_eq h (mateOrbits_aux_comp h) hx ⟨_,hy,rfl⟩)).elim

private lemma mateOrbits_aux_local {O : Set (Set (State V))} (ho : O ∈ orbits H ∅)
    (C : DirectedCycle H) (hc : Set.range C.edge ⊆ orbitEdges H O) :
    ∃ U ∈ O, C.states ⊆ U := by
  obtain ⟨U,h,hc'⟩ := mateOrbits_aux_cycle C
  have h' : orbit U ∈ orbits H ∅ := mateOrbits_aux_mem.mpr ⟨U,h,rfl⟩
  have sub := mateOrbits_aux_edges (O := orbit U) (Or.inl rfl) C hc'
  have eq : O = orbit U := by
    by_contra ne
    let i : Fin C.length := ⟨0,C.positive⟩
    exact Set.disjoint_left.mp (mateOrbits_aux_dis ho h' ne)
      (mateOrbits_aux_ends (hc (Set.mem_range_self i))).1
      (mateOrbits_aux_ends (sub (Set.mem_range_self i))).1
  exact ⟨U,eq.symm ▸ (show U ∈ orbit U from Or.inl rfl),hc'⟩

omit [Fintype V] [Fintype E] in
private lemma mateOrbits_aux_lift {X : Finset V} {x y}
    (h : linkingMarks_aux_reach (delete H X) x y) :
    linkingMarks_aux_reach (cover H) x y := by
  obtain ⟨W,hw,a,b⟩ := h
  exact ⟨W,⟨Set.subset_univ _,fun i ↦ (hw.2 i).2.2⟩,a,b⟩

open scoped Pointwise in
/-- Lemma K.9 (Mate orbits). The orbits partition the underlying vertices. After deletion,
both label sets are pointwise sums over the original orbits, and components refine in mate
pairs. Each self-mate component yields an unbalanced cycle, so a packing bound of q allows
at most q self-mate orbits. Paired components are mate-free and their cycles give words of
the same label. If all word labels of a paired orbit are zero, its cycle subgroup is trivial. -/
theorem mateOrbits (H : SignedGraph V E) (hH : Loopless H) (γ : E → G) :
    -- (i) Both states belong to the same orbit, and distinct orbits are disjoint over H.
    ((∀ v : V, ∃ O ∈ orbits H ∅, ∀ ε : ℤˣ, (v, ε) ∈ ⋃₀ O) ∧
      ∀ O ∈ orbits H ∅, ∀ O' ∈ orbits H ∅, O ≠ O' →
        Disjoint (orbitVertices O) (orbitVertices O')) ∧
    -- (ii) Delete Y in the graphs H_O of the original orbits.
    ((∀ Y : Finset V,
      𝓢 H γ (surviving H Y) = ∑ O ∈ orbits H ∅, 𝓢 H γ (orbitEdges H O ∩ surviving H Y) ∧
      (𝓗 H γ (surviving H Y) : Set G) =
        ∑ O ∈ orbits H ∅, (𝓗 H γ (orbitEdges H O ∩ surviving H Y) : Set G)) ∧
      ∀ O ∈ orbits H ∅, 𝓗 H γ (orbitEdges H O) =
        AddSubgroup.closure {g | ∃ Ω ∈ O, ∃ C : DirectedCycle H, C.states ⊆ Ω ∧ C.label γ = g}) ∧
    -- (iii) Containment of components respects mates.
    (∀ X Ω', StrongComponent (delete H X) Ω' →
      ∃ Ω, StrongComponent (cover H) Ω ∧ Ω' ⊆ Ω ∧ mates Ω' ⊆ mates Ω) ∧
    -- (iv) A self-mate component contains a path between mates.
    ((∀ Ω, StrongComponent (cover H) Ω → Ω = mates Ω →
      (∃ x ∈ Ω, ∃ P : Path (cover H), P.states ⊆ Ω ∧ P.first = x ∧ P.last = mate x) ∧
      ∃ C : H.Cycle, C.Unbalanced ∧ Set.range C.vertex ⊆ orbitVertices {Ω} ∧
        Set.range C.edge ⊆ orbitEdges H {Ω}) ∧
      ∀ q, H.PackingAtMost q → ((orbits H ∅).filter fun O ↦ O.ncard = 1).card ≤ q) ∧
    -- (v) Directed cycles in paired components give words of the same label.
    ∀ Ω, StrongComponent (cover H) Ω → Ω ≠ mates Ω →
      MateFree Ω ∧
      (∀ C : DirectedCycle H, C.states ⊆ Ω → C.WordWithLabel γ) ∧
      (𝓢 H γ (orbitEdges H (orbit Ω)) = {0} → 𝓗 H γ (orbitEdges H (orbit Ω)) = ⊥) := by
  have signs := signsAlongTheDoubleCover H hH (mateOrbits_aux_pack H) γ
  have self (Ω) (h : StrongComponent (cover H) Ω) (e : Ω = mates Ω) :
      (∃ x ∈ Ω, ∃ P : Path (cover H), P.states ⊆ Ω ∧ P.first = x ∧ P.last = mate x) ∧
      ∃ C : H.Cycle, C.Unbalanced ∧ Set.range C.vertex ⊆ orbitVertices {Ω} ∧
        Set.range C.edge ⊆ orbitEdges H {Ω} := by
    obtain ⟨x,hx⟩ : Ω.Nonempty := by
      obtain ⟨x,hx,rfl⟩ := h
      exact ⟨x,hx⟩
    have hm : mate x ∈ Ω := e.symm ▸ (show mate x ∈ mates Ω from ⟨_,hx,rfl⟩)
    obtain ⟨P,hp,a,b⟩ := mateOrbits_aux_path h hx hm
    refine ⟨⟨x,hx,P,hp,a,b⟩,?_⟩
    obtain ⟨hw,hf,hl,hs⟩ := signs.1 P.toWalk P.inside
    rw [a] at hf
    rw [b] at hl
    rw [a,b] at hs
    obtain ⟨C,hc,hv,he⟩ := signs.2.1 _ hw (hf.trans hl.symm)
      (by simpa [mate,Int.units_mul_self] using hs)
    refine ⟨C,hc,fun v h ↦ ?_,fun e h ↦ ?_⟩
    · obtain ⟨i,rfl⟩ := hv h
      exact ⟨P.vertex i,Set.mem_sUnion.mpr ⟨_,rfl,hp (Set.mem_range_self i)⟩,rfl⟩
    · obtain ⟨i,rfl⟩ := he h
      exact ⟨_,rfl,_,hp (Set.mem_range_self i.castSucc),_,hp (Set.mem_range_self i.succ),
        P.inside.2 i⟩
  refine ⟨⟨?_,fun _ h _ h' ↦ mateOrbits_aux_dis h h'⟩,
    ⟨fun Y ↦ ⟨mateOrbits_aux_words hH γ _,mateOrbits_aux_groups H γ _⟩,?_⟩,
    ?_,⟨self,?_⟩,?_⟩
  · intro v
    let U := {z | Communicate (cover H) (v,1) z}
    have ho : orbit U ∈ orbits H ∅ := mateOrbits_aux_mem.mpr ⟨_,mateOrbits_aux_root _ _,rfl⟩
    refine ⟨_,ho,fun ε ↦ mateOrbits_aux_all ho _ ?_⟩
    exact ⟨(v,1),Set.mem_sUnion.mpr ⟨U,Or.inl rfl,mateOrbits_aux_refl _ _⟩,rfl⟩
  · intro O ho
    apply congrArg AddSubgroup.closure
    ext g
    constructor
    · rintro ⟨C,hc,rfl⟩
      obtain ⟨U,hu,h⟩ := mateOrbits_aux_local ho C hc
      exact ⟨U,hu,C,h,rfl⟩
    · rintro ⟨U,hu,C,h,rfl⟩
      exact ⟨C,mateOrbits_aux_edges hu C h,rfl⟩
  · rintro X _ ⟨x,hx,rfl⟩
    have sub : {z | Communicate (delete H X) x z} ⊆ {z | Communicate (cover H) x z} :=
      fun _ h ↦ ⟨mateOrbits_aux_lift h.1,mateOrbits_aux_lift h.2⟩
    exact ⟨_,mateOrbits_aux_root H x,sub,Set.image_mono sub⟩
  · intro q hq
    by_contra! hn
    obtain ⟨f,hf'⟩ := Function.Embedding.exists_of_card_le_finset
      (α := Fin (q+1)) (s := (orbits H ∅).filter fun O ↦ O.ncard = 1) (by simpa using hn)
    have hf (i) := Finset.mem_filter.mp (hf' (Set.mem_range_self i))
    have ex (i) : ∃ C : H.Cycle, C.Unbalanced ∧ Set.range C.vertex ⊆ orbitVertices (f i) := by
      obtain ⟨U,hu,eq⟩ := mateOrbits_aux_mem.mp (hf i).1
      have sub := (Set.ncard_le_one_iff_subsingleton (s := f i)).mp (hf i).2.le
      rw [← eq] at sub ⊢
      have e : U = mates U := sub (Or.inl rfl) (Or.inr rfl)
      obtain ⟨C,hc,hv,_⟩ := (self U hu e).2
      exact ⟨C,hc,by simpa [orbit,← e] using hv⟩
    choose C hc hv using ex
    exact hq ⟨C,hc,fun i j ne ↦ (mateOrbits_aux_dis (hf i).1 (hf j).1
      (f.injective.ne ne)).mono (hv i) (hv j)⟩
  · intro U hu ne
    have free := mateOrbits_aux_free hu ne
    have words (W) (hw : MateFree W) (C : DirectedCycle H) (hc : C.states ⊆ W) :
        C.WordWithLabel γ := by
      obtain ⟨_,_,_,h⟩ := signs.2.2 C (hw.mono hc)
      exact h
    refine ⟨free,words _ free,fun hz ↦ le_bot_iff.mp ?_⟩
    rw [𝓗,AddSubgroup.closure_le]
    rintro _ ⟨C,hc,rfl⟩
    have ho : orbit U ∈ orbits H ∅ := mateOrbits_aux_mem.mpr ⟨_,hu,rfl⟩
    obtain ⟨W,hw,h⟩ := mateOrbits_aux_local ho C hc
    have fw : MateFree W := by
      rcases (show W = U ∨ W = mates U from hw) with rfl | rfl
      · exact free
      · exact mateOrbits_aux_free (mateOrbits_aux_comp hu) (by rw [mateOrbits_aux_mates]; exact ne.symm)
    have hw := words W fw C h
    apply AddSubgroup.mem_bot.mpr
    change C.label γ ∈ ({0} : Set G)
    rw [← hz]
    refine Or.inr ⟨_,?_,hw.1,hw.2⟩
    intro e he
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp he
    exact hc (Set.mem_range_self i)

end
end GroupOptimization.DeltaModularIP.Words
end
