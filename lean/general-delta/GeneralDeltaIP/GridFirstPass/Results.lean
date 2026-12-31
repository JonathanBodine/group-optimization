import GeneralDeltaIP.GridPass.Basic
import GeneralDeltaIP.GridBegin.Results
import GeneralDeltaIP.GridDirect.Results

/-! # First selection of linked strands

Set a strand aside before each recursive choice. Its linkage survives
pinning the smaller bundle, hence also pinning the eventual reserve
and all earlier strands of the serial ordering.
-/

namespace GroupOptimization.GeneralDeltaIP.Grid

open Relations Block
open scoped Classical

private theorem restrict_common {E : Type} [Fintype E] {U : Space E}
    {A B : Set E} {P Q : Set (Set E)} (links : CommonLinks U P A)
    (sub : Q ⊆ P) (inside : B ⊆ A) : CommonLinks U Q B := by
  refine ⟨links.1.mono (Set.sUnion_mono sub) inside,fun C c ↦ ?_⟩
  exact (links.2 C (sub c)).restrict_full
    (links.1.mono_left (Set.subset_sUnion_of_mem (sub c))) inside

theorem firstPass_of_step (step : SelectionStep) : FirstPass := by
  intro n b l hn hb
  induction l with
  | zero =>
    refine ⟨b,3,le_rfl,le_rfl,?_⟩
    intro E _ U A P _ size p many _
    obtain ⟨R,r⟩ := (Set.ncard_pos P.toFinite).mp (by omega)
    refine ⟨R,r,∅,Set.empty_subset _,A,Set.Subset.rfl,Set.ncard_empty _,size,
      (oneReserve U P R p r).subset (Set.empty_subset _),?_⟩
    exact ⟨by simp,fun _ ↦ 0,by simp,by simp⟩
  | succ l ih =>
    obtain ⟨a,d,ba,hd,prev⟩ := ih
    obtain ⟨t,r,at',dr,choose⟩ := step n a d hn (hb.trans ba) hd
    refine ⟨t,r+1,ba.trans at',by omega,?_⟩
    intro E _ U A P exc size p many links
    obtain ⟨C,c⟩ := (Set.ncard_pos P.toFinite).mp (by omega)
    have off := links.1.mono_left (Set.subset_sUnion_of_mem c)
    have rest : Disjoint (C ∪ A) (⋃₀ (P \ {C})) :=
      Set.disjoint_union_left.mpr ⟨p.toPieces.rest c,
        links.1.symm.mono_right (Set.sUnion_mono Set.sdiff_subset)⟩
    have left : r ≤ (P \ {C}).ncard := by
      rw [Set.ncard_sdiff_singleton_of_mem c]
      omega
    obtain ⟨T,ts,H,ha,num,numH,survive⟩ := choose U C A (P \ {C}) exc off size
      (by rw [← size]; exact links.2 C c) (p.subset Set.sdiff_subset) rest left
    have tp := ts.trans Set.sdiff_subset
    obtain ⟨R,res,Q,sub,B,bh,count,term,_,serial⟩ := prev U H T exc numH
      (p.subset tp) num.ge (restrict_common links tp ha)
    have fresh : C ∉ Q := fun cq ↦ (ts (sub cq).1).2 rfl
    have inc : insert C Q ⊆ P \ {R} := by
      refine Set.insert_subset ⟨c,?_⟩ fun _ m ↦ ⟨tp (sub m).1,(sub m).2⟩
      exact fun eq ↦ (ts res).2 (Eq.symm eq)
    refine ⟨R,tp res,insert C Q,inc,B,bh.trans ha,?_,term,
      (oneReserve U P R p (tp res)).subset inc,
      serial.append fresh (off.mono_right (bh.trans ha)) ?_⟩
    · rw [Set.ncard_insert_of_notMem fresh,count]
    rw [← center_union]
    exact (survive.restrict_full (off.mono_right ha) bh).fewer
      (Set.union_subset (Set.subset_sUnion_of_mem res) (Set.sUnion_mono (sub.trans Set.sdiff_subset)))

end GroupOptimization.GeneralDeltaIP.Grid
