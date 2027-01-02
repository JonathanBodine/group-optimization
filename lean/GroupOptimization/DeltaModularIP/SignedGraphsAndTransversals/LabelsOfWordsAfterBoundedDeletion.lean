import GroupOptimization.DeltaModularIP.LabelsOfWordsAfterBoundedDeletion.MovingLabelsIntoSubgroup
import GroupOptimization.DeltaModularIP.LabelsOfWordsAfterBoundedDeletion.PairedOrbitsHelpers
import GroupOptimization.DeltaModularIP.LabelsOfWordsAfterBoundedDeletion.WordLabelsAfterDeletionHelpers
import GroupOptimization.DeltaModularIP.Shared.Flow.EqualityGeometryLayout
import GroupOptimization.DeltaModularIP.SignedGraphsAndTransversals.Definitions

noncomputable section

namespace GroupOptimization.DeltaModularIP

open Matrix GroupSFM.Machine ResiduePatterns GainGraphs
open scoped Classical
open SignedCycles

namespace labelsOfWordsAfterBoundedDeletion_aux_labels

open Shared PackingTransversals Words

variable {V E G : Type} [AddCommGroup G]

private lemma directed [Fintype V] [Fintype E] [Fintype G]
    {g d : ℕ} (confine : Wall.PackingGainsAfterDeletion.{0,0,0} g d)
    (hg : Fintype.card G ≤ g) (D : GainMultidigraph V E G) : PackingEquality D d := by
  have found : ∃ (X : Finset V) (K : AddSubgroup G), X.card ≤ d ∧
      packingGains (D.deleteVerts X) = K := by
    by_cases full : packingGains D = Set.univ
    · refine ⟨∅,⊤,by simp,?_⟩
      change GainGraphs.gainSpectrum (D.deleteVerts ∅) = Set.univ
      rw [IP.Spectrum.deletion_eq, Finset.sdiff_empty, spectrumOn_univ]
      exact full
    have two : 2 ≤ Fintype.card G := by
      by_contra! ht
      have : Subsingleton G := Fintype.card_le_one_iff_subsingleton.mp (by omega)
      exact full (Set.eq_univ_of_forall fun x ↦
        ⟨⟨[],.nil⟩,Subsingleton.elim _ x⟩)
    obtain ⟨X,K,hx,_,he⟩ := confine _ two hg _ _ D full
    exact ⟨X,K,hx,he⟩
  obtain ⟨X,K,hx,he⟩ := found
  refine ⟨X,hx,?_⟩
  let R := D.deleteVerts X
  change packingGains R = (WallAccess.cycleGroup R : Set G)
  rw [cycleGroup_eq]
  change packingGains R = (AddSubgroup.closure (packingGains R) : Set G)
  change packingGains R = K at he
  rw [he,AddSubgroup.closure_eq]

private lemma avoids {H : SignedGraph V E} {X : Finset V} (C : DirectedCycle H)
    (sub : Set.range C.edge ⊆ surviving H X) (i : Fin C.length) :
    (C.state i).1 ∉ X := by
  have h := sub (Set.mem_range_self i)
  rcases C.follows i with ⟨a,_⟩ | ⟨a,_⟩
  · rw [a]; exact h.1
  rw [a]; exact h.2

private lemma cycle {H : SignedGraph V E} (γ : E → G) (X : Finset V)
    (C : DirectedCycle H) (sub : Set.range C.edge ⊆ surviving H X) :
    C.label γ ∈ coverGroup H γ X := by
  let : DecidableEq (V × ℤˣ) := Classical.typeDecidableEq _
  let D := SignedCycles.cover H γ
  have arc (i) : ∃ b : Bool, D.tail (C.edge i,b) = C.state i ∧
      D.head (C.edge i,b) = C.state (SignedGraph.next i) := by
    rcases C.follows i with ⟨a,b⟩ | ⟨a,b⟩
    · exact ⟨true,a.symm,b.symm⟩
    exact ⟨false,a.symm,b.symm⟩
  choose b a h using arc
  let v := fun i : Fin (C.length+1) ↦ C.state ⟨i.val % C.length, Nat.mod_lt _ C.positive⟩
  let e := fun i ↦ (C.edge i,b i)
  have tail (i : Fin C.length) : D.tail (e i) = v i.castSucc := by
    simpa [e,v,Nat.mod_eq_of_lt i.isLt] using a i
  have cl : v (Fin.last C.length) = v 0 := by simp [v]
  let W : GainGraphs.Walk D := ⟨_,_,_,Words.pairedOrbits_aux_follows _ v e tail h⟩
  have eq : W.arcs.map D.tail = List.ofFn C.state := by
    change (List.ofFn e).map _ = _
    rw [List.map_ofFn]
    exact congrArg List.ofFn (funext a)
  have ne : W.arcs ≠ [] := by
    change List.ofFn e ≠ []
    simp [C.positive.ne']
  have nd : (W.arcs.map D.tail).Nodup :=
    eq.symm ▸ List.nodup_ofFn.mpr C.state.injective
  apply AddSubgroup.subset_closure
  refine ⟨⟨W,cl,ne,nd⟩,?_,?_⟩
  · intro z hz
    have hz' : z ∈ W.arcs.map D.tail := List.mem_toFinset.mp hz
    rw [eq,List.mem_ofFn] at hz'
    obtain ⟨i,rfl⟩ := hz'
    exact avoids C sub i
  change ((List.ofFn e).map D.gain).sum = _
  rw [List.map_ofFn,List.sum_ofFn]
  rfl

private lemma cover_eq (H : SignedGraph V E) (γ : E → G) (X : Finset V) :
    coverGroup H γ X = 𝓗 H γ (surviving H X) := by
  apply le_antisymm
  · apply (AddSubgroup.closure_le _).mpr
    rintro _ ⟨C,hc,rfl⟩
    let : DecidableEq (V × ℤˣ) := Classical.typeDecidableEq _
    let D := SignedCycles.cover H γ
    let L := C.arcs
    have pos : 0 < L.length := List.length_pos_iff.mpr C.nonempty
    let v := fun i : Fin L.length ↦ D.tail (L.get i)
    have inj : Function.Injective v := by
      intro i j eq
      exact List.nodup_iff_injective_get.mp (List.Nodup.of_map _ C.nodupVerts)
        (List.inj_on_of_nodup_map C.nodupVerts (List.get_mem _ _) (List.get_mem _ _) eq)
    have adj (i : Fin L.length) : D.head (L.get i) = v (SignedGraph.next i) := by
      have spec := WalkIndices.endpoints C.follows
      by_cases lt : i.val + 1 < L.length
      · exact (spec i).2.1 _ (Nat.mod_eq_of_lt lt).symm
      have eq : i.val + 1 = L.length := by omega
      exact ((spec i).2.2 eq).trans (C.closed.trans
        ((spec (SignedGraph.next i)).1 (by simp [SignedGraph.next,eq,L])).symm)
    let f := fun i : Fin L.length ↦ (L.get i).1
    have step (i) : H.CoverArc (f i) (v i) (v (SignedGraph.next i)) := by
      rw [← adj]
      unfold f v
      rcases L.get i with ⟨e,_|_⟩
      · exact Or.inr ⟨rfl,rfl⟩
      exact Or.inl ⟨rfl,rfl⟩
    have out (i) : (v i).1 ∉ X :=
      hc _ (List.mem_toFinset.mpr (List.mem_map_of_mem (L.get_mem i)))
    apply AddSubgroup.subset_closure
    refine ⟨⟨L.length,pos,⟨v,inj⟩,f,step⟩,?_,?_⟩
    · rintro _ ⟨i,rfl⟩
      change f i ∈ surviving H X
      have l := out i
      have r := out (SignedGraph.next i)
      rcases step i with ⟨a,b⟩ | ⟨a,b⟩ <;> rw [a] at l <;> rw [b] at r
      · exact ⟨l,r⟩
      exact ⟨r,l⟩
    change (∑ i, D.gain (L.get i)) = (L.map D.gain).sum
    rw [← List.sum_ofFn]
    exact congrArg List.sum ((List.map_ofFn (f := L.get) (g := D.gain)).symm.trans
      (congrArg (List.map D.gain) (List.ofFn_get L)))
  apply (AddSubgroup.closure_le _).mpr
  rintro _ ⟨C,sub,rfl⟩
  exact cycle γ X C sub

private lemma word_eq [dec : DecidableEq V] (H : SignedGraph V E) (γ : E → G) (X : Finset V) :
    wordLabels H γ X = 𝓢 H γ (surviving H X) := by
  rw [Subsingleton.elim dec (Classical.typeDecidableEq V)]
  ext a
  constructor
  · rintro (rfl|⟨F,hF,sub,h⟩)
    · exact Or.inl rfl
    exact Or.inr ⟨F,fun _ h ↦ sub _ h,hF,h⟩
  rintro (rfl|⟨F,sub,hF,h⟩)
  · exact Or.inl rfl
  exact Or.inr ⟨F,hF,fun _ h ↦ sub h,h⟩

/-- Confinement of the cycle gains allows a descent in the group order.
After restricting the edges one must move the labels before descending.
This preserves both label sets through all subsequent deletions. -/
private lemma signed (q g : ℕ) :
    ∃ c : ℕ, ∀ {G : Type} [AddCommGroup G] [Fintype G], Fintype.card G ≤ g →
      ∀ {V E : Type} [Fintype V] [Fintype E]
        (H : SignedGraph V E) (γ : E → G), Loopless H → H.PackingAtMost q →
        ∃ X : Finset V, X.card ≤ c ∧
          𝓢 H γ (surviving H X) = (𝓗 H γ (surviving H X) : Set G) := by
  induction g with
  | zero =>
    refine ⟨0,?_⟩
    intro G _ _ size
    exact (not_lt_of_ge size (Fintype.card_pos (α := G))).elim
  | succ g ih =>
    obtain ⟨c,reduce⟩ := ih
    obtain ⟨d,confine⟩ := Flow.flowEquality q (g+1)
    refine ⟨d+c,?_⟩
    intro G _ _ size V E _ _ H γ hH hp
    by_cases full : 𝓢 H γ Set.univ = Set.univ
    · refine ⟨∅,by simp,?_⟩
      rw [Words.wordLabelsAfterDeletion_aux_empty]
      apply Set.Subset.antisymm _ (by rw [full]; exact Set.subset_univ _)
      rintro _ (rfl | ⟨F,_,hw,rfl⟩)
      · exact (𝓗 H γ Set.univ).zero_mem
      exact Words.mateOrbits_aux_word hH γ F hw
    obtain ⟨a,ha⟩ : ∃ a, a ∉ 𝓢 H γ Set.univ := by
      by_contra! no
      exact full (Set.eq_univ_of_forall no)
    obtain ⟨X,L,hx,proper,cycles⟩ := confine (Words.rounding_aux_dart hH) γ size
      (Words.rounding_aux_pack hH hp) ⟨a,fun S bal eq ↦ ha
        (Words.pairedOrbits_aux_realized hH (R := Finset.univ)
          ⟨S,bal,eq,fun _ _ ↦ ⟨Finset.mem_univ _,Finset.mem_univ _⟩⟩)⟩
    let D := surviving H X
    let H' := restrictEdges H D
    let γ' := γ ∘ (Subtype.val : D → E)
    let K := 𝓗 H' γ' Set.univ
    have hk : K = 𝓗 H γ D := by
      simpa only [Words.wordLabelsAfterDeletion_aux_empty,Finset.union_empty] using
        (Words.wordLabelsAfterDeletion_aux_delete H γ X ∅).2
    have le : K ≤ L := by
      rw [hk]
      apply (AddSubgroup.closure_le _).mpr
      rintro _ ⟨C,sub,rfl⟩
      obtain ⟨P,eq,inside⟩ := Words.pairedOrbits_aux_cycle hH γ C
      rw [← eq]
      apply cycles
      refine Finset.disjoint_left.mpr fun x hP hX ↦ ?_
      obtain ⟨i,hi⟩ := inside x hP
      have hv := avoids C sub i
      rw [hi] at hv
      exact hv (Finset.mem_product.mp hX).1
    have small : Fintype.card K ≤ g :=
      Nat.le_of_lt_succ ((subgroup_smaller (show K ≠ ⊤ from
        fun eq ↦ proper (top_unique (eq ▸ le)))).trans_le size)
    have loop : Loopless H' := fun e ↦ hH e.val
    let U := ⋃ O ∈ orbits H' ∅, orbitEdges H' O
    let H'' := restrictEdges H' U
    obtain ⟨δ,hd⟩ := movingLabelsIntoSubgroup H' loop γ'
    obtain ⟨Y,hy,eq⟩ := reduce small H'' δ (fun e ↦ loop e.val)
      (Words.wordLabelsAfterDeletion_aux_pack H' U (Words.wordLabelsAfterDeletion_aux_pack H D hp))
    refine ⟨X ∪ Y,(Finset.card_union_le _ _).trans (Nat.add_le_add hx hy),?_⟩
    obtain ⟨a,b⟩ := Words.wordLabelsAfterDeletion_aux_delete H γ X Y
    rw [← a,← b,← (hd Y).1,← (hd Y).2,AddSubgroup.coe_map,eq]

private lemma conclude [DecidableEq V] (H : SignedGraph V E) (γ : E → G)
    {X : Finset V} {c : ℕ} (hx : X.card ≤ c)
    (eq : 𝓢 H γ (surviving H X) = (𝓗 H γ (surviving H X) : Set G)) :
    WordEquality H γ c := by
  have same : wordLabels H γ X = (coverGroup H γ X : Set G) := by
    rw [word_eq,cover_eq,eq]
  refine ⟨X,hx,same,fun miss ↦ ⟨coverGroup H γ X,?_,?_⟩⟩
  · intro top
    apply miss
    apply Set.eq_univ_of_forall
    intro g
    have mem : g ∈ wordLabels H γ X := by rw [same,top]; exact AddSubgroup.mem_top _
    rcases mem with rfl | ⟨F,hF,_,hs⟩
    · exact Or.inl rfl
    exact Or.inr ⟨F,hF,by simp,hs⟩
  exact fun C h ↦ AddSubgroup.subset_closure ⟨C,h,rfl⟩

end labelsOfWordsAfterBoundedDeletion_aux_labels

/-- Theorem 13.4 (Labels of words after bounded deletion). A common bound
depending only on q and g suffices for equality with the cycle-generated
subgroup, for signed words and for packings in directed multigraphs. -/
theorem labelsOfWordsAfterBoundedDeletion (q g : ℕ) (hg : 2 ≤ g) :
    ∃ cdel : ℕ, ∀ {G : Type} [AddCommGroup G] [Fintype G], Fintype.card G ≤ g →
      (∀ {V E : Type} [Fintype V] [Fintype E] [DecidableEq V]
        (H : SignedGraph V E) (γ : E → G), Loopless H → H.PackingAtMost q →
        WordEquality H γ cdel) ∧
      (∀ {V E : Type} [Fintype V] [Fintype E] (Γ : GainMultidigraph V E G),
        PackingEquality Γ cdel) := by
  obtain ⟨c,words⟩ := labelsOfWordsAfterBoundedDeletion_aux_labels.signed q g
  obtain ⟨κ,_,_,pack⟩ := GroupConstrainedIP.confiningPackingGains.{0,0,0}
  refine ⟨max c (κ g),?_⟩
  intro G _ _ size
  constructor
  · intro V E _ _ _ H γ loop hp
    obtain ⟨X,hx,eq⟩ := words size H γ loop hp
    exact labelsOfWordsAfterBoundedDeletion_aux_labels.conclude H γ
      (hx.trans (le_max_left _ _)) eq
  intro V E _ _ D
  obtain ⟨X,hx,eq⟩ := labelsOfWordsAfterBoundedDeletion_aux_labels.directed (pack g hg) size D
  exact ⟨X,hx.trans (le_max_right _ _),eq⟩

end GroupOptimization.DeltaModularIP
end
