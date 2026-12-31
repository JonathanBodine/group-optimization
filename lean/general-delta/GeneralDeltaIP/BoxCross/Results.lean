import GeneralDeltaChallenges.BoxRead

/-! # Placing a subcubic face graph across the edges of a box -/

namespace GroupOptimization.GeneralDeltaIP.BoxGrid

open Grid Interior Function

theorem crossings : Crossings := by
  intro n m B
  refine ⟨?_,?_,⟨?_,?_⟩,?_⟩
  · rintro (⟨i,j⟩|⟨i,j⟩) (⟨k,l⟩|⟨k,l⟩) <;>
      simp [Box.cross,Box.rowMap,Box.colMap,Fin.ext_iff]
  · rintro ⟨i,j⟩ ⟨k,l⟩
    simp [Box.place,Box.rowMap,Box.colMap,Fin.ext_iff]
  · rintro i j ⟨(⟨u,v⟩|⟨u,v⟩),eq⟩
    · simp [Box.cross] at eq
    simp [Box.cross,Box.colMap,Fin.ext_iff] at eq
    omega
  · rintro i j ⟨(⟨u,v⟩|⟨u,v⟩),eq⟩
    · simp [Box.cross,Box.rowMap,Fin.ext_iff] at eq
      omega
    simp [Box.cross] at eq
  rintro (⟨u,v⟩|⟨u,v⟩) i j hit <;>
    simp [Box.cross,Box.place,left,right,sides,Box.rowMap,Box.colMap,Fin.ext_iff] at hit ⊢ <;>
    omega

private theorem four_sides {n : ℕ} (i j : Fin n) : (sides i j).ncard = 4 := by
  rw [sides,Set.ncard_insert_of_notMem (by simp [Fin.castSucc_lt_succ.ne]),
    Set.ncard_insert_of_notMem (by simp),Set.ncard_pair (by simp [Fin.castSucc_lt_succ.ne])]

theorem sparsity : Sparsity := by
  intro I _ n m B g thin i j full
  obtain ⟨_,inj,_,ends⟩ := crossings B
  let v := invFun B.place (i,j)
  have locate (w) (eq : B.place w = (i,j)) : w = v :=
    (leftInverse_invFun inj w).symm.trans (congrArg (invFun B.place) eq)
  let T := {k | (left ∘ g) k = v ∨ (right ∘ g) k = v}
  have sub : sides i j ⊆ (B.cross ∘ g) '' T := by
    intro e he
    obtain ⟨k,rfl⟩ := full he
    exact ⟨k,(ends (g k) i j he).imp (locate _) (locate _),rfl⟩
  have bound := ((Set.ncard_le_ncard sub).trans Set.ncard_image_le).trans (thin.2 v)
  rw [four_sides] at bound
  omega

end GroupOptimization.GeneralDeltaIP.BoxGrid
