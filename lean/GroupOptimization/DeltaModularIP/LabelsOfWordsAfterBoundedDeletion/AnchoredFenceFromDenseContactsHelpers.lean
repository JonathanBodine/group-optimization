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
open Shared

omit [Fintype E] [Fintype V] in
lemma simultaneousRepresentatives_aux_flip {x y : State V} {e : E}
    (h : H.CoverArc e x y) : H.CoverArc e (mate y) (mate x) := by
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact Or.inr ⟨signsAlongTheDoubleCover_aux_mate _,rfl⟩
  · exact Or.inl ⟨signsAlongTheDoubleCover_aux_mate _,rfl⟩

def simultaneousRepresentatives_aux_reverse (P : Path (cover H)) : Path (cover H) where
  length := P.length
  vertex i := mate (P.vertex i.rev)
  edge i := P.edge i.rev
  inside := by
    refine ⟨Set.subset_univ _,fun i ↦ ?_⟩
    simp only [Fin.rev_castSucc, Fin.rev_succ]
    exact simultaneousRepresentatives_aux_flip (H := H) (P.inside.2 i.rev)
  simple := fun _ _ h ↦ Fin.rev_injective (P.simple
    ((Function.Involutive.injective (signsAlongTheDoubleCover_aux_mate (V := V))) h))

omit [Fintype V] [Fintype E] in
lemma simultaneousRepresentatives_aux_cong {ι κ : Type} [Finite ι] [Finite κ]
    {P : κ → Path (cover H)} {c : ℕ} (hp : CongestionAtMost P c)
    {f : ι → κ} (hf : Function.Injective f) :
    CongestionAtMost (fun i ↦ P (f i)) c := by
  intro v
  refine le_trans ?_ (hp v)
  refine Set.ncard_le_ncard_of_injOn (fun p ↦ ⟨f p.1,p.2⟩) (fun _ h ↦ h) ?_
  rintro ⟨i,j⟩ _ ⟨i',j'⟩ _ eq
  obtain rfl : i = i' := hf (congrArg Sigma.fst eq)
  exact congrArg (Sigma.mk i) (eq_of_heq (Sigma.mk.inj eq).2)

omit [Fintype E] [Fintype V] in
lemma simultaneousRepresentatives_aux_revCong {ι : Type} [Finite ι]
    {P : ι → Path (cover H)} {c : ℕ} (hp : CongestionAtMost P c) :
    CongestionAtMost (fun i ↦ simultaneousRepresentatives_aux_reverse (P i)) c := by
  intro v
  refine le_trans ?_ (hp v)
  refine Set.ncard_le_ncard_of_injOn (fun p ↦ ⟨p.1,p.2.rev⟩) (fun _ h ↦ h) ?_
  rintro ⟨i,j⟩ _ ⟨i',j'⟩ _ eq
  obtain rfl : i = i' := congrArg Sigma.fst eq
  exact congrArg (Sigma.mk i) (Fin.rev_injective (eq_of_heq (Sigma.mk.inj eq).2))

omit [Fintype E] in
lemma simultaneousRepresentatives_aux_refs {S : Set (State V)}
    (heads : HasHeads H A S) {R : Fin k → Path Ψ} (rep : ∀ i, Representative (R i) S)
    (dis : Pairwise fun i j ↦ DisjointOver (R i).states (R j).states) :
    References A R := by
  obtain ⟨P,hp,hc⟩ := heads
  let f : Fin k → S := fun i ↦ ⟨(R i).first,(rep i).2.1⟩
  choose g hg he using fun i ↦ (rep i).2.2
  let l : Fin k → S := fun i ↦ ⟨g i,hg i⟩
  have fi : Function.Injective f := by
    intro i j eq
    by_contra h
    have e : (R i).first = (R j).first := congrArg Subtype.val eq
    exact Set.disjoint_left.mp (dis h)
      ⟨_,Set.mem_range_self 0,congrArg Prod.fst e⟩ ⟨_,Set.mem_range_self 0,rfl⟩
  have li : Function.Injective l := by
    intro i j eq
    by_contra h
    have e := (he i).symm.trans ((congrArg mate (show g i = g j from congrArg Subtype.val eq)).trans (he j))
    exact Set.disjoint_left.mp (dis h) ⟨_,Set.mem_range_self (Fin.last _),congrArg Prod.fst e⟩
      ⟨_,Set.mem_range_self (Fin.last _),rfl⟩
  refine ⟨fun i ↦ (rep i).1,dis,fun i ↦ P (f i),
    fun i ↦ simultaneousRepresentatives_aux_reverse (P (l i)), fun i ↦ ?_,
    simultaneousRepresentatives_aux_cong hc fi, simultaneousRepresentatives_aux_revCong
      (simultaneousRepresentatives_aux_cong hc li)⟩
  refine ⟨(hp _).1,(hp _).2,?_,?_⟩
  · change mate ((P (l i)).vertex (Fin.rev 0)) = _
    rw [Fin.rev_zero]
    exact (congrArg mate (hp (l i)).2).trans (he i)
  · change ((P (l i)).vertex (Fin.last _).rev).1 ∈ _
    rw [Fin.rev_last]
    exact (hp _).1

def simultaneousRepresentatives_aux_full (P : Path Ψ) : Path (cover H) :=
  ⟨P.toWalk, ⟨Set.subset_univ _,fun i ↦ (Ψ.valid (P.inside.2 i)).2.2⟩,P.simple⟩

omit [Fintype V] in
lemma mateOrbits_aux_pair {x y : State V} (he : x.1 = y.1) :
    x = y ∨ x = mate y := by
  rcases x with ⟨x,a⟩
  rcases y with ⟨y,b⟩
  change x = y at he
  subst y
  rcases Int.units_eq_one_or a with rfl | rfl <;>
    rcases Int.units_eq_one_or b with rfl | rfl <;> simp [mate]

section

open DirectedPaths
open private FenceTraversals.pos FenceTraversals.infix_offset FenceTraversals.pos_get
  FenceTraversals.start_mem FenceTraversals.finish_mem FenceTraversals.lookup
  from GroupOptimization.Digraph.OrderedTraversalFence

open private LinkageWall.Stable LinkageWall.ConvexOn LinkageWall.clip_exists
  LinkageWall.MonotoneOnPath LinkageWall.ofPieces LinkageWall.Traversals
  LinkageWall.colsNeeded LinkageWall.reserveCount LinkageWall.Traversals.L LinkageWall.Traversals.C
  from GroupOptimization.EP.MinimalLinkageWall

def anchoredFenceFromDenseContacts_aux_dir (P : Path Ψ) :
    DirPath (linkingMarks_aux_graph Ψ) :=
  ⟨⟨List.ofFn P.vertex,by simp,List.isChain_ofFn.mpr fun i h ↦
    ⟨_,P.inside.2 ⟨i,by omega⟩⟩⟩, List.nodup_ofFn.mpr P.simple⟩

end
end
end GroupOptimization.DeltaModularIP.Words
end
