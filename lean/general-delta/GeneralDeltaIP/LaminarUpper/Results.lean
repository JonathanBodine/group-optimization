import GeneralDeltaChallenges.LaminarStair
import GeneralDeltaIP.RepairTable.Results

/-! # Removing the two upper patterns of an ordered obstruction -/

namespace GroupOptimization.GeneralDeltaIP.Laminar

open Relations PairRepair Binary Module Function
open scoped Classical

/-- Subtract a common vector for each of the two row types. The diagonal
blocks become the prescribed triples and all blocks above them vanish. -/
theorem eraseUpper : EraseUpper := by
  rintro I J _ _ f n ⟨u,v,T,_,_,inj,diag,upper,_⟩
  let t (a : Bool) : Bits I := extend (uncurry v) (fun p ↦ T a p.2) 0
  have val (a i b) : t a (v i b) = T a b :=
    inj.extend_apply (fun p ↦ T a p.2) 0 (i,b)
  let q (i) (a) := f (u i a) - t a
  refine ⟨Set.range (uncurry u),q,v,inj,⟨?_,?_⟩,?_⟩
  · intro i a b
    simp only [q,Pi.sub_apply,val,diag,add_sub_cancel_left]
  · intro i j lt a b
    simp only [q,Pi.sub_apply,val,upper i j lt,sub_self]
  let F := rows t Set.univ
  have rank : finrank (ZMod 2) F ≤ 2 := by
    unfold F rows
    exact (finrank_span_le_ncard _ (Set.toFinite _)).trans
      (le_trans Set.ncard_image_le (by simp))
  have eq : rows (f ∘ uncurry u) Set.univ = rows f (Set.range (uncurry u)) := by
    rw [rows,rows,Set.image_univ,Set.range_comp]
  rw [equations,← eq]
  refine (spanDistance _ _ _ F ?_).trans rank
  rintro ⟨i,a⟩ _
  have mem : t a ∈ F := Submodule.subset_span ⟨a,Set.mem_univ _,rfl⟩
  change f (u i a) - t a - f (u i a) ∈ F
  rw [sub_right_comm,sub_self,zero_sub]
  exact F.neg_mem mem

end GroupOptimization.GeneralDeltaIP.Laminar
