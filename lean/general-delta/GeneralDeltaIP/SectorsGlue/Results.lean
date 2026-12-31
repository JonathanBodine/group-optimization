import GeneralDeltaChallenges.Sectors

/-! # Labelling cyclic walks and concatenating disjoint rows -/

namespace GroupOptimization.GeneralDeltaIP.Sectors

theorem label : Label := by
  intro E V n a b H z large inj step
  choose e sub join using step
  have turn (i : Fin (n+1)) :
      (finRotate _ i).val = i.val+1 ∨ (i.val = n ∧ (finRotate _ i).val = 0) := by
    cases i using Fin.lastCases <;> simp
  have noReverse (i j : Fin (n+1)) (x : z i = z (finRotate _ j))
      (y : z (finRotate _ i) = z j) : False := by
    have u := turn i
    have v := turn j
    rw [inj y] at u
    rw [← inj x] at v
    omega
  refine ⟨e,inj,?_,Set.range_subset_iff.mpr sub,join⟩
  intro i j eq
  have left := join i
  rw [eq] at left
  rcases left with ⟨l,r⟩|⟨l,r⟩ <;> rcases join j with ⟨x,y⟩|⟨x,y⟩
  · exact inj (l.symm.trans x)
  · exact (noReverse i j (l.symm.trans x) (r.symm.trans y)).elim
  · exact (noReverse i j (r.symm.trans y) (l.symm.trans x)).elim
  exact inj (r.symm.trans y)

theorem glue : Glue := by
  intro E V n m a b H s t w v l r left right dis edge
  have apart (i j) : l i ≠ r j := fun eq ↦
    Set.disjoint_left.mp dis (Set.mem_range_self i) ⟨j,eq.symm⟩
  have ln := left.pos
  have rm := right.pos
  refine ⟨by omega,?_,?_,?_,?_⟩
  · intro i j
    cases i using Fin.addCases <;> cases j using Fin.addCases <;>
      simp only [Fin.append_left,Fin.append_right] <;> intro eq
    · rw [left.inj eq]
    · exact (apart _ _ eq).elim
    · exact (apart _ _ eq.symm).elim
    rw [right.inj eq]
  · intro i j
    cases i using Fin.addCases <;> cases j using Fin.addCases <;>
      simp only [Fin.append_left,Fin.append_right,Fin.val_castAdd,Fin.val_natAdd] <;> intro eq
    · exact left.steps _ _ eq
    · rw [left.last _ (by omega),right.start _ (by omega)]
      exact edge
    · omega
    exact right.steps _ _ (by omega)
  · intro i
    cases i using Fin.addCases <;>
      simp only [Fin.append_left,Fin.append_right,Fin.val_castAdd,Fin.val_natAdd] <;> intro eq
    · exact left.start _ eq
    omega
  intro i
  cases i using Fin.addCases <;>
    simp only [Fin.append_left,Fin.append_right,Fin.val_castAdd,Fin.val_natAdd] <;> intro eq
  · omega
  exact right.last _ (by omega)

end GroupOptimization.GeneralDeltaIP.Sectors
