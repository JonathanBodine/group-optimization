import GeneralDeltaIP.Grid.Forms

/-! # A mixed face has a vertex detecting the cut -/

namespace GroupOptimization.GeneralDeltaIP.Grid

open Binary

variable {n : ℕ} {S : Set (Edge n)} {i j : Fin n}

theorem witness (h : Mixed S i j) :
    ∃ v, touches i j v ∧
      boundary S i j (restrictCoords _ S (difference n (Pi.single v 1))) = 1 := by
  classical
  by_contra! hf
  have hz (v) (hv : touches i j v) :
      boundary S i j (restrictCoords _ S (difference n (Pi.single v 1))) = 0 :=
    (by decide : ∀ x : ZMod 2, x ≠ 1 → x = 0) _ (hf v hv)
  have h₁ := hz (i.castSucc,j.castSucc) (by simp [touches])
  have h₂ := hz (i.succ,j.castSucc) (by simp [touches])
  have h₃ := hz (i.castSucc,j.succ) (by simp [touches])
  have hi : i.castSucc ≠ i.succ := by simp [Fin.ext_iff]
  have hj : j.castSucc ≠ j.succ := by simp [Fin.ext_iff]
  simp [boundary,read_coordinate,difference,Pi.single_apply,hi,hj,hi.symm,hj.symm] at h₁ h₂ h₃
  have hw (e) (he : e ∈ sides i j) : weight S e = weight S (.inl (i,j.castSucc)) := by
    simp only [sides,Set.mem_insert_iff,Set.mem_singleton_iff] at he
    rcases he with rfl|rfl|rfl|rfl <;> grind
  obtain ⟨⟨a,ha,ha'⟩,b,hb,hb'⟩ := h
  have := (hw a ha).trans (hw b hb).symm
  simp [weight,ha',hb'] at this

end GroupOptimization.GeneralDeltaIP.Grid
