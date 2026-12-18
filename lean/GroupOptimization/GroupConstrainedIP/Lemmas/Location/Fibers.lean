import GroupOptimization.GroupConstrainedIP.Lemmas.Location.Bundle

/-!
# Expanding the clusters with the prescribed ends of the joining paths
-/

noncomputable section
namespace GroupOptimization.GroupConstrainedIP.Location

open GainGraphs DirectedPaths Residual Finset
open scoped Classical

variable {V E U F : Type} {D : GainMultidigraph V E Unit} {H : GainMultidigraph U F Unit}
    {π : V → U} {r w l : ℕ}

theorem startCard (L : ArcLinkage D r) : L.starts.card = r := by
  rw [ArcLinkage.starts,card_image_of_injective _ (injectStart L),card_univ,Fintype.card_fin]

theorem endCard (L : ArcLinkage D r) : L.ends.card = r := by
  rw [ArcLinkage.ends,card_image_of_injective _ (injectFinish L),card_univ,Fintype.card_fin]

variable [Fintype V] (h : Bundle D H π)
include h

theorem internalPaths (L : ArcLinkage H r) {A B : Finset V} (hs : L.starts = A.image π)
    (ht : L.ends = B.image π) (ca : A.card = r) (cb : B.card = r) :
    ∃ M : ArcLinkage D r, M.starts = A ∧ M.ends = B ∧
      ∀ z, M.UsesVertex z → L.UsesVertex (π z) := by
  choose x hx ex using fun i ↦ mem_image.mp (show (L.path i).start ∈ A.image π from hs ▸ initial L i)
  choose y hy ey using fun i ↦ mem_image.mp (show (L.path i).finish ∈ B.image π from ht ▸ terminal L i)
  choose q hq hr hv using fun i ↦ h.expand (L.path i) _ _ (ex i) (ey i)
  let M : ArcLinkage D r := ⟨q,Bundle.makeLinkage π L q hv⟩
  refine ⟨M,eq_of_subset_of_card_le ?_ (ca.trans (startCard M).symm).le,
    eq_of_subset_of_card_le ?_ (cb.trans (endCard M).symm).le,?_⟩
  · intro v ha
    obtain ⟨i,_,rfl⟩ := mem_image.mp ha
    exact (hq i).symm ▸ hx i
  · intro v hb
    obtain ⟨i,_,rfl⟩ := mem_image.mp hb
    exact (hr i).symm ▸ hy i
  · rintro z ⟨i,hi⟩
    exact ⟨i,hv i z hi⟩

def expandCluster (C : Cluster H w) (I O : Finset V) (hi : I.image π = C.I) (ho : O.image π = C.O)
    (ci : I.card = w) (co : O.card = w) : Cluster D w := by
  let nodes := π ⁻¹' C.part.nodes
  let part : Region V E := ⟨nodes,{a | D.tail a ∈ nodes ∧ D.head a ∈ nodes}⟩
  refine ⟨part,I,O,⟨ci,co⟩,?_,fun _ h ↦ h,?_⟩
  · apply disjoint_left.mpr
    intro v hv hv'
    exact disjoint_left.mp C.apart (hi ▸ mem_image_of_mem π hv) (ho ▸ mem_image_of_mem π hv')
  · intro A B ha hb eq
    have inj : Set.InjOn π (↑I : Set V) :=
      card_image_iff.mp (by rw [hi,C.size.1,ci])
    have inj' : Set.InjOn π (↑O : Set V) :=
      card_image_iff.mp (by rw [ho,C.size.2,co])
    have ca : (A.image π).card = A.card := card_image_iff.mpr (inj.mono ha)
    have cb : (B.image π).card = B.card := card_image_iff.mpr (inj'.mono hb)
    have l : ∃ L : ArcLinkage H A.card, L.starts = A.image π ∧ L.ends = B.image π ∧
        (track L).inside C.part := by
      have t := C.link (A.image π) (B.image π) (hi ▸ image_mono π ha) (ho ▸ image_mono π hb)
        (ca.trans (eq.trans cb.symm))
      rwa [ca] at t
    obtain ⟨L,hs,ht,hl⟩ := l
    obtain ⟨M,hm,hm',hv⟩ := internalPaths h L hs ht rfl eq.symm
    have sub : (track M).nodes ⊆ nodes := fun z hz ↦ hl.1 (hv z hz)
    refine ⟨M,hm,hm',sub,?_⟩
    rintro a ⟨i,he⟩
    exact ⟨sub ⟨i,tail_mem_verts _ he⟩,sub ⟨i,head_mem_verts _ he⟩⟩

theorem expandCycle (C : Chain H w l true) (hl : 2 ≤ l) :
    ∃ T : Chain D w l true, ∀ i, (T.cluster i).I.image π = (C.cluster i).I := by
  choose L hL using links C
  have ends (i) := C.ends i (L i) (hL i)
  have hd (i) : Disjoint (L i).starts (L i).ends := by
    rw [(ends i).1,(ends i).2]
    exact disjoint_left.mpr fun _ ha hb ↦ Set.disjoint_left.mp
      (C.apart (different hl i)) (terminals (C := C.cluster i) (.inr ha))
        (terminals (C := C.cluster (finRotate l i)) (.inl hb))
  choose M ms mt mv mm using fun i ↦ h.bridges (L i) (hd i)
  let prev := (finRotate l).symm
  have ins (i) : (M (prev i)).ends.image π = (C.cluster i).I :=
    (mt _).trans (by rw [(ends _).2,Equiv.apply_symm_apply])
  let T := fun i ↦ expandCluster h (C.cluster i) (M (prev i)).ends (M i).starts
    (ins i) ((ms i).trans (ends i).1) (endCard _) (startCard _)
  have dis : Pairwise fun i j ↦ Disjoint (T i).part.nodes (T j).part.nodes :=
    fun i j ne ↦ Set.disjoint_left.mpr fun _ hi hj ↦ Set.disjoint_left.mp (C.apart ne) hi hj
  let R : Chain D w l true := {
    pos := C.pos
    cluster := T
    apart := dis
    join := fun i ↦ some (M i)
    existsJoin := by simp
    ends := by
      rintro i _ he
      cases he
      refine ⟨rfl,?_⟩
      change _ = (M ((finRotate l).symm (finRotate l i))).ends
      rw [Equiv.symm_apply_apply]
    separate := by
      rintro i j _ _ ne ha hb
      cases ha
      cases hb
      exact Set.disjoint_left.mpr fun z hi hj ↦ Set.disjoint_left.mp
        (C.separate i j _ _ ne (hL _) (hL _)) (mv i z hi) (mv j z hj)
    interiors := by
      rintro i _ he
      cases he
      exact fun a j z hz hh ↦ C.interiors i _ (hL _) a j (π z) (mm i a z hz) hh }
  exact ⟨R,ins⟩

end GroupOptimization.GroupConstrainedIP.Location
