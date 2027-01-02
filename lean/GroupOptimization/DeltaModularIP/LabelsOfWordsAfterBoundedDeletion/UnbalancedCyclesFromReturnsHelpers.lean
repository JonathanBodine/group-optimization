import GroupOptimization.DeltaModularIP.LabelsOfWordsAfterBoundedDeletion.AnchoredFenceFromDenseContactsHelpers
import GroupOptimization.DeltaModularIP.LabelsOfWordsAfterBoundedDeletion.RoundingHelpers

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

/-! ## K.6. A fence from segments of marks -/

def anchoredFenceFromMarkedPathExplicit_aux_exterior (H : SignedGraph V E)
    (W : Set (State V)) : Subgraph H where
  states := Set.univ
  arc e x y := H.CoverArc e x y ∧ mate x ∉ W ∧ y ∉ W
  valid h := ⟨Set.mem_univ _,Set.mem_univ _,h.1⟩

omit [Fintype E] [Fintype V] in
lemma anchoredFenceFromMarkedPathExplicit_aux_closed (H : SignedGraph V E)
    (W : Set (State V)) : (anchoredFenceFromMarkedPathExplicit_aux_exterior H W).MateClosed := by
  constructor
  · ext x
    exact ⟨fun _ ↦ Set.mem_univ _,fun _ ↦ ⟨mate x,Set.mem_univ _,signsAlongTheDoubleCover_aux_mate _⟩⟩
  · intro e x y
    change (_ ∧ _ ∧ _) ↔ (_ ∧ _ ∧ _)
    simp only [signsAlongTheDoubleCover_aux_mate]
    exact ⟨fun h ↦ ⟨simultaneousRepresentatives_aux_flip h.1,h.2.2,h.2.1⟩,
      fun h ↦ ⟨by simpa only [signsAlongTheDoubleCover_aux_mate] using
        simultaneousRepresentatives_aux_flip h.1,h.2.2,h.2.1⟩⟩

omit [Fintype V] [Fintype E] in
lemma anchoredFenceFromMarkedPathExplicit_aux_slice (P : Path (cover H))
    (a b : Fin (P.length+1)) (le : a ≤ b) (G : Subgraph H) (all : G.states = Set.univ)
    (arcs : ∀ i : Fin P.length, a ≤ i.castSucc → i.succ ≤ b →
      G.arc (P.edge i) (P.vertex i.castSucc) (P.vertex i.succ)) :
    ∃ Q : Path G, Q.first = P.vertex a ∧ Q.last = P.vertex b ∧ Q.states ⊆ P.states := by
  let l := b.val - a.val
  let v := fun i : Fin (l+1) ↦ (⟨a.val+i.val,by dsimp [l] at *; omega⟩ : Fin (P.length+1))
  let f := fun i : Fin l ↦ (⟨a.val+i.val,by dsimp [l] at *; omega⟩ : Fin P.length)
  have inj : Function.Injective v := fun i j e ↦ Fin.ext
    (Nat.add_left_cancel (show a.val+i.val = a.val+j.val from congrArg Fin.val e))
  have ha (i : Fin l) := arcs (f i) (by simp [f,Fin.le_def]) (by change a.val + i.val + 1 ≤ b.val; dsimp [l] at i; omega)
  let Q : Path G := ⟨⟨l,P.vertex ∘ v,P.edge ∘ f⟩,⟨by rw [all]; exact Set.subset_univ _,ha⟩,
    P.simple.comp inj⟩
  exact ⟨Q,congrArg P.vertex (show v 0 = a by ext; simp [v]),
    congrArg P.vertex (show v (Fin.last l) = b by ext; simp [v,l, Nat.add_sub_of_le (Fin.le_def.mp le)]),
    Set.range_comp_subset_range v P.vertex⟩

omit [Fintype E] [Fintype V] in
private lemma anchoredFenceFromMarkedPathExplicit_aux_trim (P : Path (cover H))
    {W : Set (State V)} (hw : MateFree W) (hs : P.first ∈ W) (ht : mate P.last ∈ W) :
    ∃ (Q : Path (anchoredFenceFromMarkedPathExplicit_aux_exterior H W))
      (L R : Path (cover H)), Q.states ⊆ P.states ∧ Q.first ∈ W ∧ mate Q.last ∈ W ∧
      L.first = P.first ∧ L.last = Q.first ∧ L.states ⊆ P.states ∧
      R.first = mate P.last ∧ R.last = mate Q.last ∧ R.states ⊆ mates P.states := by
  let B := Finset.univ.filter fun i ↦ mate (P.vertex i) ∈ W
  have nb : B.Nonempty := ⟨Fin.last _,Finset.mem_filter.mpr ⟨Finset.mem_univ _,ht⟩⟩
  let b := B.min' nb
  have mb := (Finset.mem_filter.mp (B.min'_mem nb)).2
  have off (i) (hi : P.vertex i ∈ W) : mate (P.vertex i) ∉ W :=
    fun h ↦ signsAlongTheDoubleCover_aux_distinct _ (hw hi h rfl)
  have pos : 0 < b := lt_of_le_of_ne (Fin.zero_le _) (fun e ↦ off 0 hs (e.symm ▸ mb))
  let C := Finset.univ.filter fun i ↦ i < b ∧ P.vertex i ∈ W
  have nc : C.Nonempty := ⟨0,Finset.mem_filter.mpr ⟨Finset.mem_univ _,pos,hs⟩⟩
  let a := C.max' nc
  obtain ⟨ab,ma⟩ := (Finset.mem_filter.mp (C.max'_mem nc)).2
  have arc (i : Fin P.length) (l : a ≤ i.castSucc) (r : i.succ ≤ b) :
      (anchoredFenceFromMarkedPathExplicit_aux_exterior H W).arc (P.edge i)
        (P.vertex i.castSucc) (P.vertex i.succ) := by
    refine ⟨P.inside.2 i,fun h ↦ ?_,fun h ↦ ?_⟩
    · have st : i.castSucc < i.succ := Fin.castSucc_lt_succ
      have le : b ≤ i.castSucc := B.min'_le _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)
      omega
    · have st : i.castSucc < i.succ := Fin.castSucc_lt_succ
      have lt : i.succ < b := lt_of_le_of_ne r (fun e ↦ off _ h (e.symm ▸ mb))
      have le : i.succ ≤ a := C.le_max' _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,lt,h⟩)
      omega
  obtain ⟨Q,qf,ql,qs⟩ := anchoredFenceFromMarkedPathExplicit_aux_slice P a b ab.le
    (anchoredFenceFromMarkedPathExplicit_aux_exterior H W) rfl arc
  obtain ⟨L,lf,ll,ls⟩ := anchoredFenceFromMarkedPathExplicit_aux_slice P 0 a (Fin.zero_le _)
    (cover H) rfl (fun i _ _ ↦ P.inside.2 i)
  obtain ⟨T,tf,tl,ts⟩ := anchoredFenceFromMarkedPathExplicit_aux_slice P b (Fin.last _)
    (Fin.le_last _) (cover H) rfl (fun i _ _ ↦ P.inside.2 i)
  refine ⟨Q,L,simultaneousRepresentatives_aux_reverse T,qs,qf.symm ▸ ma,by rw [ql]; exact mb,
    lf,ll.trans qf.symm,ls,?_,?_,?_⟩
  · change mate (T.vertex (Fin.rev 0)) = _
    rw [Fin.rev_zero]
    exact congrArg mate tl
  · change mate (T.vertex (Fin.last _).rev) = _
    rw [Fin.rev_last]
    exact congrArg mate (tf.trans ql.symm)
  · rintro _ ⟨i,rfl⟩
    exact ⟨_,ts (Set.mem_range_self i.rev),rfl⟩

omit [Fintype E] in
private lemma anchoredFenceFromMarkedPathExplicit_aux_heads
    (L R : Fin n → Path (cover H))
    (hl : ∀ i, (L i).first.1 ∈ A) (hr : ∀ i, (R i).first.1 ∈ A)
    (dl : Pairwise fun i j ↦ Disjoint (L i).states (L j).states)
    (dr : Pairwise fun i j ↦ Disjoint (R i).states (R j).states) :
    HasHeads H A (Set.range (fun i ↦ (L i).last) ∪ Set.range (fun i ↦ (R i).last)) := by
  let S := Set.range (fun i ↦ (L i).last) ∪ Set.range (fun i ↦ (R i).last)
  let P : Bool × Fin n → Path (cover H) := fun p ↦ if p.1 then L p.2 else R p.2
  have select (x : S) : ∃ i, (P i).last = x.val := by
    rcases x.property with ⟨i,e⟩ | ⟨i,e⟩
    · exact ⟨(true,i),e⟩
    · exact ⟨(false,i),e⟩
  choose f hf using select
  have inj : Function.Injective f := by
    intro x y e
    exact Subtype.ext (by rw [← hf x,e,hf y])
  refine ⟨fun x ↦ P (f x),fun x ↦ ⟨?_,hf x⟩,simultaneousRepresentatives_aux_cong ?_ inj⟩
  · dsimp only [P]
    split
    · exact hl _
    · exact hr _
  intro v
  let code := fun p : Σ i, Fin ((P i).length + 1) ↦
    (p.1.1,(rounding_aux_code ((P p.1).vertex p.2)).2)
  refine le_trans (Set.ncard_le_ncard_of_injOn code (Set.mapsTo_univ _ _) ?_)
    (by simp [Nat.card_eq_fintype_card])
  rintro ⟨⟨b,i⟩,j⟩ hx ⟨⟨c,k⟩,l⟩ hy he
  obtain rfl : b = c := congrArg Prod.fst he
  have eq : (P (b,i)).vertex j = (P (b,k)).vertex l :=
    rounding_aux_code.injective (Prod.ext ((show ((P (b,i)).vertex j).1 = v from hx).trans
      (show ((P (b,k)).vertex l).1 = v from hy).symm) (congrArg (@Prod.snd Bool Bool) he))
  obtain rfl : i = k := by
    by_contra ne
    have hd : Disjoint (P (b,i)).states (P (b,k)).states := by
      cases b
      · exact dr ne
      · exact dl ne
    exact Set.disjoint_left.mp hd (Set.mem_range_self j) ⟨l,eq.symm⟩
  exact congrArg (Sigma.mk (b,i)) ((P (b,i)).simple eq)

omit [Fintype E] in
lemma anchoredFenceFromMarkedPathExplicit_aux_request {W U S : Set (State V)}
    (hw : MateFree W) (hs : S ⊆ W) (hm : ∀ x ∈ S, x.1 ∈ A)
    {P : Fin n → Path (cover H)} (hl : Linkage P S (mates S))
    (home : ∀ i, ∀ x ∈ W, x.1 ∈ (P i).vertices → x ∈ U) :
    ∃ T ⊆ U, HasHeads H A T ∧ ∃ Q : Fin n → Path (anchoredFenceFromMarkedPathExplicit_aux_exterior H W),
      Linkage Q T (mates T) := by
  have ht (i) : mate (P i).last ∈ S := by
    obtain ⟨x,hx,e⟩ := (hl.1 i).2
    rw [← e,signsAlongTheDoubleCover_aux_mate]
    exact hx
  choose Q L R sub fs ls lf ll sl rf rl sr using fun i ↦
    anchoredFenceFromMarkedPathExplicit_aux_trim (P i) hw (hs (hl.1 i).1) (hs (ht i))
  refine ⟨Set.range (fun i ↦ (L i).last) ∪ Set.range (fun i ↦ (R i).last),?_,?_,Q,?_,?_⟩
  · rintro _ (⟨i,rfl⟩ | ⟨i,rfl⟩)
    · dsimp only
      rw [ll]
      exact home i _ (fs i) ⟨_,sub i (Set.mem_range_self 0),rfl⟩
    · dsimp only
      rw [rl]
      exact home i _ (ls i) ⟨_,sub i (Set.mem_range_self (Fin.last _)),rfl⟩
  · refine anchoredFenceFromMarkedPathExplicit_aux_heads L R ?_ ?_ ?_ ?_
    · intro i
      rw [lf]
      exact hm _ (hl.1 i).1
    · intro i
      rw [rf]
      exact hm _ (ht i)
    · exact fun i j ne ↦ (hl.2 ne).mono (sl i) (sl j)
    · intro i j ne
      apply Disjoint.mono (sr i) (sr j)
      apply Set.disjoint_left.mpr
      rintro _ ⟨x,hx,rfl⟩ ⟨y,hy,e⟩
      exact Set.disjoint_left.mp (hl.2 ne) hx
        ((Function.Involutive.injective (signsAlongTheDoubleCover_aux_mate (V := V)) e) ▸ hy)
  · intro i
    exact ⟨Or.inl ⟨i,ll i⟩,_,Or.inr ⟨i,rl i⟩,signsAlongTheDoubleCover_aux_mate _⟩
  · exact fun i j ne ↦ (hl.2 ne).mono (sub i) (sub j)

def anchoredFenceFromMarkedPathExplicit_aux_list (P : Path Ψ) :=
  List.ofFn (fun i ↦ rounding_aux_code (P.vertex i))

omit [Fintype V] [Fintype E] in
lemma anchoredFenceFromMarkedPathExplicit_aux_mem (P : Path Ψ) (x : State V) :
    rounding_aux_code x ∈ anchoredFenceFromMarkedPathExplicit_aux_list P ↔ x ∈ P.states := by
  simp only [anchoredFenceFromMarkedPathExplicit_aux_list,List.mem_ofFn,Equiv.apply_eq_iff_eq,
    Path.states,Set.mem_range]

omit [Fintype V] [Fintype E] in
lemma anchoredFenceFromMarkedPathExplicit_aux_used (P : Path Ψ) {v : V} :
    v ∈ Flow.used (anchoredFenceFromMarkedPathExplicit_aux_list P) ↔ v ∈ P.vertices := by
  simp only [Flow.used, List.mem_toFinset,List.mem_map,Path.vertices,Set.mem_image]
  constructor
  · rintro ⟨x,h,rfl⟩
    refine ⟨rounding_aux_code.symm x,
      (anchoredFenceFromMarkedPathExplicit_aux_mem _ _).mp ?_,rfl⟩
    rwa [Equiv.apply_symm_apply]
  · rintro ⟨x,h,rfl⟩
    exact ⟨_,(anchoredFenceFromMarkedPathExplicit_aux_mem _ _).mpr h,rfl⟩

omit [Fintype E] in
lemma anchoredFenceFromMarkedPathExplicit_aux_trail (hH : Loopless H)
    (P : Path Ψ) (h : MateFree P.states) :
    Flow.Trail (rounding_aux_dart hH) Finset.univ (anchoredFenceFromMarkedPathExplicit_aux_list P) := by
  refine ⟨List.isChain_ofFn.mpr ?_,?_,fun _ _ ↦ Finset.mem_univ _⟩
  · intro j hj
    let i : Fin P.length := ⟨j,by omega⟩
    refine ⟨P.edge i,(rounding_aux_goes hH _ _ _).mpr ?_⟩
    simp only [Equiv.symm_apply_apply]
    exact (Ψ.valid (P.inside.2 i)).2.2
  · rw [anchoredFenceFromMarkedPathExplicit_aux_list,List.map_ofFn]
    exact List.nodup_ofFn.mpr (fun i j e ↦ P.simple (h (Set.mem_range_self i)
      (Set.mem_range_self j) e))

omit [Fintype E] in
lemma mateOrbits_aux_pack (H : SignedGraph V E) :
    H.PackingAtMost (Fintype.card V) := by
  rintro ⟨C,_,dis⟩
  let v := fun i ↦ (C i).vertex ⟨0,(C i).positive⟩
  have inj : Function.Injective v := by
    intro i j e
    by_contra ne
    exact Set.disjoint_left.mp (dis ne) (Set.mem_range_self _)
      ⟨⟨0,(C j).positive⟩,e.symm⟩
  simpa using Fintype.card_le_of_injective v inj

end
end GroupOptimization.DeltaModularIP.Words
end
