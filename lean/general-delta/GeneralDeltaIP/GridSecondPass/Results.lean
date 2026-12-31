import GeneralDeltaIP.GridPass.Basic
import GeneralDeltaIP.GridBegin.Results
import GeneralDeltaIP.GridDirect.Results
import GeneralDeltaIP.GridLoop.Results

/-! # Converting serial linkages to linkages after pinning all other picks -/

namespace GroupOptimization.GeneralDeltaIP.Grid

open Relations Mark Block
open scoped Classical

variable {E : Type} [Fintype E] {U : Space E} {A B C : Set E} {P Q : Set (Set E)}

/-- The first strand can be pinned before any later test. When restricting
the family, unpin the other predecessors that are no longer needed. -/
theorem SerialLinks.first (s : SerialLinks U P A) (ne : P.Nonempty) :
    ∃ C ∈ P, Connects U C A A.ncard ∧
      ∀ Q ⊆ P \ {C}, ∀ B ⊆ A, SerialLinks (center U C) Q B := by
  obtain ⟨off,f,inj,links⟩ := s
  obtain ⟨C,c,first⟩ := Set.exists_min_image P f P.toFinite ne
  refine ⟨C,c,(links C c).unpin,?_⟩
  intro Q sub B small
  have qp : Q ⊆ P := sub.trans Set.sdiff_subset
  refine ⟨off.mono (Set.sUnion_mono qp) small,f,inj.mono qp,?_⟩
  intro D d
  have dp := qp d
  have lt : f C < f D :=
    lt_of_le_of_ne (first D dp) fun eq ↦ (sub d).2 (inj dp c eq.symm)
  have inc : C ∪ ⋃₀ {R ∈ Q | f R < f D} ⊆ ⋃₀ {R ∈ P | f R < f D} :=
    Set.union_subset (Set.subset_sUnion_of_mem ⟨c,lt⟩)
      (Set.sUnion_mono fun _ h ↦ ⟨qp h.1,h.2⟩)
  rw [← center_union]
  exact ((links D dp).fewer inc).restrict_full
    (off.mono_left (Set.subset_sUnion_of_mem dp)) small

theorem AllLinks.prepend (h : AllLinks (center U C) Q B) (dis : Disjoint C B)
    (ready : Connects (center U (⋃₀ Q)) C B B.ncard) :
    AllLinks U (insert C Q) B := by
  refine ⟨by rw [Set.sUnion_insert]; exact Set.disjoint_union_left.mpr ⟨dis,h.1⟩,?_⟩
  rintro D (rfl|d)
  · apply ready.fewer (Set.sUnion_mono _)
    rintro R ⟨mem,ne⟩
    exact mem.resolve_left ne
  have old := h.2 D d
  rw [← center_union] at old
  apply old.fewer
  rintro i ⟨R,⟨(rfl|r),ne⟩,hi⟩
  · exact .inl hi
  exact .inr ⟨R,⟨r,ne⟩,hi⟩

theorem secondPass_of_step (step : SelectionStep) : SecondPass := by
  intro n b l hn hb
  induction l with
  | zero =>
    refine ⟨b,3,le_rfl,le_rfl,?_⟩
    intro E _ U A P _ size dir _ _
    exact ⟨∅,Set.empty_subset _,A,Set.Subset.rfl,Set.ncard_empty _,size,
      dir.subset (Set.empty_subset _),by simp [AllLinks]⟩
  | succ l ih =>
    obtain ⟨t,r,bt,hr,finish⟩ := ih
    obtain ⟨t',r',tt,rr,choose⟩ := step n t r hn (hb.trans bt) hr
    refine ⟨t',r'+1,bt.trans tt,by omega,?_⟩
    intro E _ U A P exc size dir many serial
    obtain ⟨C,c,linked,keep⟩ := serial.first ((Set.ncard_pos P.toFinite).mp (by omega))
    have dis := serial.1.mono_left (Set.subset_sUnion_of_mem c)
    have off : Disjoint (C ∪ A) (⋃₀ (P \ {C})) :=
      Set.disjoint_union_left.mpr ⟨dir.toPieces.rest c,
        serial.1.symm.mono_right (Set.sUnion_mono Set.sdiff_subset)⟩
    have enough : r' ≤ (P \ {C}).ncard := by
      rw [Set.ncard_sdiff_singleton_of_mem c]
      omega
    rw [size] at linked
    obtain ⟨R,sub,B,small,num,len,ready⟩ := choose U C A (P \ {C}) exc dis size linked
      (dir.bundle.subset Set.sdiff_subset) off enough
    have after : Direct (center U C) R := (oneReserve U P C dir.bundle c).subset sub
    obtain ⟨Q,qr,Y,yb,count,card,_,all⟩ := finish (center U C) B R
      (paddedExclusion n U C exc).1 len after num.ge (keep R sub B small)
    have left := qr.trans sub
    have inside := Set.insert_subset c (left.trans Set.sdiff_subset)
    have fresh : C ∉ Q := fun hit ↦ (left hit).2 rfl
    refine ⟨insert C Q,inside,Y,yb.trans small,by rw [Set.ncard_insert_of_notMem fresh,count],
      card,dir.subset inside,all.prepend (dis.mono_right (yb.trans small)) ?_⟩
    exact (ready.fewer (Set.sUnion_mono qr)).restrict_full (dis.mono_right small) yb

end GroupOptimization.GeneralDeltaIP.Grid
