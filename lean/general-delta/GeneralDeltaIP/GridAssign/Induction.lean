import GeneralDeltaIP.GridAssign.Basic
import GeneralDeltaIP.GridProtectMany.Results
import GeneralDeltaIP.GridPairLink.Results
import GeneralDeltaIP.GridChoose.Results

/-! # Reserving disjoint lists of columns while maintaining all remaining tests -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Grid

open Finset Matrix Module Binary Function Relations Mark Block
open scoped Classical

theorem assignPairs_of_links (many : PreserveMany) (make : MakeLink)
    (chooseCols : ChooseColumns) (keep : KeepColumns) : AssignPairs := by
  intro n c p s hn hc
  induction p generalizing s with
  | zero =>
    refine ⟨1,le_rfl,?_⟩
    intro E _ U P K D _ _ _ size _ _
    have empty : K = ∅ := Set.eq_empty_of_forall_notMem fun q m ↦
      ((Set.ncard_pos K.toFinite).mpr ⟨q,m⟩).ne' size
    subst K
    refine ⟨∅,fun _ ↦ ∅,?_,⟨by simp,by simp,by simp⟩,by simp⟩
    simp [overlap,rank_empty]
  | succ p ih =>
    obtain ⟨b,hb,next⟩ := ih (s+c)
    obtain ⟨t,bt,threshold⟩ := many n b hn hb
    obtain ⟨k,ck,protect⟩ := threshold p c hc
    refine ⟨t+k+s,by omega,?_⟩
    intro E _ U P K D exc dir pairs count budget test
    let Y := ⋃₀ P
    obtain ⟨q,qk⟩ := (Set.ncard_pos K.toFinite).mp (by omega)
    let R := K \ {q}
    have sub : R ⊆ K := Set.sdiff_subset
    have size : R.ncard = p := by
      rw [show R = K \ {q} from rfl,Set.ncard_sdiff_singleton_of_mem qk,count]
      omega
    obtain ⟨J,off,num,left,right⟩ := make _ _ q.1 q.2 _ dir (pairs qk) (test q qk)
    have enough : k ≤ nullity (center U Y) (J \ D) := by
      have drop := avoid_nullity (center U Y) J D
      change t + k + s ≤ nullity (center U Y) J at num
      omega
    obtain ⟨S,inside,large,ok⟩ := protect U P R (J \ D) exc dir (sub.trans pairs) size
      (off.mono_right Set.sdiff_subset) (fun r m ↦ (test r (sub m)).lower (by omega)) enough
    have sj := inside.trans Set.sdiff_subset
    obtain ⟨B,bs,L,ls,price,cl,col⟩ := chooseCols U Y q.1 q.2 S c
      (off.mono_right sj) large (Capacity.sub_ind left sj) (Capacity.sub_ind right sj)
    have cut := (paddedExclusion n U B exc).1
    have after := (keep U P B dir price).1
    have cost := (Set.ncard_union_le D L).trans (Nat.add_le_add budget cl.le)
    obtain ⟨B',M,price',rest,dis⟩ := next (center U B) P R (D ∪ L) cut after
      (sub.trans pairs) size cost (fun r m ↦ (ok r m).fewer bs)
    have new := (keep _ _ _ after price').2 q.1 q.2 L col
    have sep : Disjoint L D := Set.disjoint_left.mpr fun _ i ↦ (inside (ls i)).2
    obtain ⟨N,assigned,avoid⟩ := Assigned.insert (K := K) (p := q) rest new cl sep dis
    refine ⟨B ∪ B',N,?_,by rwa [center_union],avoid⟩
    rw [← overlap_pin,price,price',zero_add]

end GroupOptimization.GeneralDeltaIP.Grid
