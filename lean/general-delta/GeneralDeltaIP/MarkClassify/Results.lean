import GeneralDeltaIP.MarkClassify.Structure
import GeneralDeltaIP.MarkClassify.Labels
import GeneralDeltaIP.Triangular.Pairing

/-! # Classification of large internally four-connected regular spaces -/

namespace GroupOptimization.GeneralDeltaIP.Mark

open Classification BinaryMatroids

theorem classify : Classify := by
  intro ι _ U reg conn large
  obtain ⟨r,T,tu,rfl⟩ := reg
  let A := T.map (Int.castRingHom (ZMod 2))
  obtain ⟨M,⟨ground,rep⟩,_⟩ := exists_column_matroid A Set.univ
  have regular : BinaryMatroids.Regular M := ⟨r,T,tu,(tuReduction r T tu M).mpr rep⟩
  rcases alternatives ground rep regular conn large with h | h
  · obtain ⟨v,G,D,hd,eq⟩ := endpoint_matrix ground h
    have rows : Binary.rowSpace T = LinearMap.range A.vecMulLinear :=
      SetLike.ext fun _ ↦ Triangular.mem_rowSpace_iff
    exact ⟨v,G,.inl (rows.trans ((same_rows ground rep hd).trans eq))⟩
  have hg : M.dual.E = Set.univ := ground
  obtain ⟨v,G,D,hd,eq⟩ := endpoint_matrix hg h
  have cycles : Binary.dual (Binary.rowSpace T) = LinearMap.ker A.mulVecLin :=
    SetLike.ext fun _ ↦ Triangular.cycle_iff
  have opp : Represents A M.dual.dual := by rwa [Matroid.dual_dual]
  exact ⟨v,G,.inr (cycles.trans ((cut_eq_kernel hg hd opp).symm.trans eq))⟩

end GroupOptimization.GeneralDeltaIP.Mark
