import GroupOptimization.DeltaModularIP.LabelsOfWordsAfterBoundedDeletion.MateOrbits
import GroupOptimization.DeltaModularIP.LabelsOfWordsAfterBoundedDeletion.MovingLabelsIntoSubgroupHelpers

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

omit [AddCommGroup G] [Fintype G] [Fintype E] [Fintype V] in
private lemma movingLabelsIntoSubgroup_aux_arc (hH : Loopless H) (γ : E → G)
    {x y} {e} (ha : H.CoverArc e x y) :
    let D := Flow.gainLift (rounding_aux_dart hH) γ
    ∃ b : Bool, D.tail (e,b) = rounding_aux_code x ∧ D.head (e,b) = rounding_aux_code y := by
  have a := (rounding_aux_goes hH e (rounding_aux_code x) (rounding_aux_code y)).mpr
    (by simp only [Equiv.symm_apply_apply]; exact ha)
  rcases a with ⟨a,b⟩ | ⟨a,b⟩
  · exact ⟨true,a.symm,b.symm⟩
  · exact ⟨false,a.symm,b.symm⟩

omit [AddCommGroup G] [Fintype G] [Fintype E] in
private lemma movingLabelsIntoSubgroup_aux_reach (hH : Loopless H) (γ : E → G)
    {x y} (h : linkingMarks_aux_reach (cover H) x y) :
    Relation.ReflTransGen (Flow.gainLift (rounding_aux_dart hH) γ).digraph.Adj
      (rounding_aux_code x) (rounding_aux_code y) := by
  obtain ⟨W,hw,rfl,rfl⟩ := h
  suffices ∀ i, Relation.ReflTransGen (Flow.gainLift (rounding_aux_dart hH) γ).digraph.Adj
      (rounding_aux_code W.first) (rounding_aux_code (W.vertex i)) from this _
  intro i
  induction i using Fin.induction with
  | zero => exact .refl
  | succ j ih =>
    obtain ⟨b,l,r⟩ := movingLabelsIntoSubgroup_aux_arc hH γ (hw.2 j)
    exact ih.tail ⟨(W.edge j,b),l,r⟩

omit [Fintype G] [Fintype E] in
private lemma movingLabelsIntoSubgroup_aux_potential (hH : Loopless H) (γ : E → G) :
    ∃ f : State V → G, ∀ e x y, H.CoverArc e x y → Communicate (cover H) x y →
      γ e + f x - f y ∈ 𝓗 H γ Set.univ ∧ f x + f (mate x) = f y + f (mate y) := by
  let K := 𝓗 H γ Set.univ
  let π := QuotientAddGroup.mk' K
  let D := Flow.gainLift (rounding_aux_dart hH) γ
  obtain ⟨h,hh⟩ := (GainGraphs.switchingLaw (D := D)).2 K (mateOrbits_aux_gain hH γ)
  let g := h ∘ (rounding_aux_code : State V ≃ _)
  have edge (e x y) (ha : H.CoverArc e x y) (hc : Communicate (cover H) x y) :
      π (γ e) + π (g x) = π (g y) := by
    obtain ⟨b,l,r⟩ := movingLabelsIntoSubgroup_aux_arc hH γ ha
    have m : D.tail (e,b) ∈ DirectedPaths.scc D.digraph (D.head (e,b)) := by
      rw [l,r]
      exact ⟨movingLabelsIntoSubgroup_aux_reach hH γ hc.2,
        movingLabelsIntoSubgroup_aux_reach hH γ hc.1⟩
    have a : γ e + h (D.tail (e,b)) - h (D.head (e,b)) ∈ K := hh _ m
    rw [l,r] at a
    apply sub_eq_zero.mp
    rw [← map_add,← map_sub]
    exact (QuotientAddGroup.eq_zero_iff _).mpr a
  choose rep hr using QuotientAddGroup.mk'_surjective K
  let c := fun x ↦ rep (π (g x + g (mate x)))
  let f := fun x : State V ↦ if x.2 = 1 then g x else c x - g (mate x)
  have lift (x) : π (f x) = π (g x) := by
    unfold f
    split
    · rfl
    · rw [map_sub,show π (c x) = π (g x + g (mate x)) from hr _,map_add,add_sub_cancel_right]
  have total (x) : f x + f (mate x) = c x := by
    have eq : c (mate x) = c x := by simp [c,signsAlongTheDoubleCover_aux_mate,add_comm]
    have s : (mate x).2 = -x.2 := rfl
    rcases Int.units_eq_one_or x.2 with he | he <;>
      norm_num [f,eq,signsAlongTheDoubleCover_aux_mate,s,he]
  refine ⟨f,fun e x y ha hc ↦ ⟨?_,?_⟩⟩
  · apply (QuotientAddGroup.eq_zero_iff _).mp
    change π (_ + _ - _) = 0
    rw [map_sub,map_add,lift,lift,edge e x y ha hc,sub_self]
  · have a := edge e x y ha hc
    have b := edge e _ _ (simultaneousRepresentatives_aux_flip ha)
      (mateOrbits_aux_symm (mateOrbits_aux_mcomm hc))
    rw [total,total]
    unfold c
    congr 1
    rw [map_add,map_add,← b,← a]
    abel

omit [Fintype G] in
private lemma movingLabelsIntoSubgroup_aux_change (hH : Loopless H) (γ : E → G) :
    ∃ δ : E → G, (∀ O ∈ orbits H ∅, ∀ e ∈ orbitEdges H O, δ e ∈ 𝓗 H γ Set.univ) ∧
      ∀ C : DirectedCycle H, C.label δ = C.label γ := by
  obtain ⟨f,hf⟩ := movingLabelsIntoSubgroup_aux_potential hH γ
  let δ := fun e ↦ γ e + f (H.left e,H.ε e) - f (mate (H.right e,H.ε' e))
  have eq (e x y) (ha : H.CoverArc e x y) (hc : Communicate (cover H) x y) :
      δ e = γ e + f x - f y := by
    have h := (hf e x y ha hc).2
    rcases ha with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · rfl
    rw [signsAlongTheDoubleCover_aux_mate] at h
    unfold δ
    rw [show f (H.left e,H.ε e) = f (H.right e,H.ε' e) + f (mate (H.right e,H.ε' e)) -
      f (mate (H.left e,H.ε e)) by rw [h]; abel]
    abel
  refine ⟨δ,?_,?_⟩
  · rintro O ho e ⟨U,hu,x,hx,y,hy,a⟩
    have h := (mateOrbits_aux_class (mateOrbits_aux_one ho hu).1 hx _).mp hy
    rw [eq e x y a h]
    exact (hf e x y a h).1
  · intro C
    obtain ⟨U,h,hc⟩ := mateOrbits_aux_cycle C
    have he (i) := eq _ _ _ (C.follows i) ((mateOrbits_aux_class h
      (hc (Set.mem_range_self i)) _).mp (hc (Set.mem_range_self _)))
    unfold DirectedCycle.label
    simp_rw [he,signsAlongTheDoubleCover_aux_next]
    rw [Finset.sum_sub_distrib,Finset.sum_add_distrib,
      Equiv.sum_comp (finRotate C.length) (fun i ↦ f (C.state i)),add_sub_cancel_right]

omit [Fintype V] [Fintype E] [Fintype G] in
private lemma movingLabelsIntoSubgroup_aux_map {A : Type} [AddCommGroup A]
    (H : SignedGraph V E) (γ : E → A) (f : A →+ G) (D : Set E) :
    f '' 𝓢 H γ D = 𝓢 H (f ∘ γ) D ∧ (𝓗 H γ D).map f = 𝓗 H (f ∘ γ) D := by
  constructor
  · ext g
    constructor
    · rintro ⟨_,rfl | ⟨W,sub,hw,rfl⟩,rfl⟩
      · exact Or.inl (map_zero f)
      exact Or.inr ⟨W,sub,hw,(map_sum f γ W).symm⟩
    · rintro (rfl | ⟨W,sub,hw,rfl⟩)
      · exact ⟨0,Or.inl rfl,map_zero f⟩
      exact ⟨_,Or.inr ⟨W,sub,hw,rfl⟩,map_sum f γ W⟩
  · rw [𝓗, AddMonoidHom.map_closure, 𝓗]
    congr 1
    ext g
    constructor
    · rintro ⟨_,⟨C,hc,rfl⟩,rfl⟩
      exact ⟨C,hc,(map_sum f (fun i ↦ γ (C.edge i)) Finset.univ).symm⟩
    · rintro ⟨C,hc,rfl⟩
      exact ⟨_,⟨C,hc,rfl⟩,map_sum f (fun i ↦ γ (C.edge i)) Finset.univ⟩

omit [Fintype G] in
private lemma movingLabelsIntoSubgroup_aux_equal (hH : Loopless H) (γ δ : E → G)
    (eq : ∀ C : DirectedCycle H, C.label δ = C.label γ) (D : Set E) :
    𝓢 H δ D = 𝓢 H γ D ∧ 𝓗 H δ D = 𝓗 H γ D := by
  have le : 𝓗 H (δ - γ) Set.univ ≤ ⊥ := by
    rw [𝓗,AddSubgroup.closure_le]
    rintro _ ⟨C,_,rfl⟩
    apply AddSubgroup.mem_bot.mpr
    simp only [DirectedCycle.label,Pi.sub_apply,Finset.sum_sub_distrib]
    exact sub_eq_zero.mpr (eq C)
  have same (W) (hw : H.Word W) : ∑ e ∈ W, δ e = ∑ e ∈ W, γ e := by
    have h := AddSubgroup.mem_bot.mp (le (mateOrbits_aux_word hH (δ - γ) W hw))
    simpa only [Pi.sub_apply,Finset.sum_sub_distrib,sub_eq_zero] using h
  constructor
  · ext g
    apply or_congr_right
    constructor
    · rintro ⟨W,hw,h,rfl⟩
      exact ⟨W,hw,h,(same W h).symm⟩
    · rintro ⟨W,hw,h,rfl⟩
      exact ⟨W,hw,h,same W h⟩
  · simp only [𝓗,eq]

open scoped Pointwise in
/-- Lemma K.10 (Moving the labels into 𝓗(H)). Keep just the edges of the orbit graphs
with their original signs. A single labelling in G₀ = 𝓗(H) preserves both label sets
after every deletion, compared in G via the subgroup inclusion. -/
theorem movingLabelsIntoSubgroup (H : SignedGraph V E) (hH : Loopless H) (γ : E → G) :
    let G₀ := 𝓗 H γ Set.univ
    let D := ⋃ O ∈ orbits H ∅, orbitEdges H O
    let H' := restrictEdges H D
    ∃ γ' : D → G₀, ∀ Y : Finset V,
      G₀.subtype '' 𝓢 H' γ' (surviving H' Y) = 𝓢 H γ (surviving H Y) ∧
      (𝓗 H' γ' (surviving H' Y)).map G₀.subtype = 𝓗 H γ (surviving H Y) := by
  intro K D H'
  obtain ⟨δ,hδ,eq⟩ := movingLabelsIntoSubgroup_aux_change hH γ
  have mem (e : D) : δ e.val ∈ K := by
    obtain ⟨O,ho,he⟩ := Set.mem_iUnion₂.mp e.property
    exact hδ O ho _ he
  let δ' : D → K := fun e ↦ ⟨δ e.val,mem e⟩
  refine ⟨δ',fun Y ↦ ?_⟩
  obtain ⟨sw,sg⟩ := movingLabelsIntoSubgroup_aux_map H' δ' K.subtype (surviving H' Y)
  rw [sw,sg,show K.subtype ∘ δ' = δ ∘ Subtype.val from rfl]
  let T := Subtype.val '' surviving H' Y
  rw [wordLabelsAfterDeletion_aux_word,wordLabelsAfterDeletion_aux_cycles,
    (movingLabelsIntoSubgroup_aux_equal hH γ δ eq T).1,
    (movingLabelsIntoSubgroup_aux_equal hH γ δ eq T).2]
  have inter (O) (ho : O ∈ orbits H ∅) :
      orbitEdges H O ∩ T = orbitEdges H O ∩ surviving H Y := by
    ext e
    constructor
    · rintro ⟨a,d,h,rfl⟩
      exact ⟨a,h⟩
    · rintro ⟨a,h⟩
      exact ⟨a,⟨e,Set.mem_iUnion₂.mpr ⟨O,ho,a⟩⟩,h,rfl⟩
  obtain ⟨w,g⟩ := (mateOrbits H hH γ).2.1.1 Y
  constructor
  · rw [mateOrbits_aux_words hH γ T,w]
    exact Finset.sum_congr rfl fun O ho ↦ by rw [inter O ho]
  · apply SetLike.coe_injective
    rw [mateOrbits_aux_groups H γ T,g]
    exact Finset.sum_congr rfl fun O ho ↦ by rw [inter O ho]

end
end GroupOptimization.DeltaModularIP.Words
end
