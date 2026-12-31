import GeneralDeltaChallenges.RuralStrip

/-! # Rotation preserves the absence of alternating disjoint connections -/

namespace GroupOptimization.GeneralDeltaIP.Rural

open Torso

private theorem wrap {n : ℕ} (x i : Fin (n+1)) :
    ((x+i).val = x.val+i.val ∧ x.val+i.val < n+1) ∨ (x+i).val + (n+1) = x.val+i.val := by
  rw [Fin.val_add]
  rcases lt_or_ge (x.val+i.val) (n+1) with small | big
  · exact Or.inl ⟨Nat.mod_eq_of_lt small,small⟩
  right
  rw [Nat.mod_eq_sub_mod big,Nat.mod_eq_of_lt (by omega)]
  omega

theorem rotate : Rotate := by
  intro E V n a b H A p i inj unc
  refine ⟨fun _ _ eq ↦ add_right_cancel (inj eq),?_,?_⟩
  · apply Set.Subset.antisymm
    · rintro _ ⟨j,rfl⟩
      exact ⟨j+i,rfl⟩
    rintro _ ⟨j,rfl⟩
    exact ⟨j-i,congrArg p (sub_add_cancel j i)⟩
  intro S sub T sub' left right dis u v x y uv vx xy hu hv hx hy
  have low (j : Fin (n+1)) (h : j.val+i.val < n+1) : (j+i).val = j.val+i.val := by
    rw [Fin.val_add,Nat.mod_eq_of_lt h]
  rcases wrap y i with ⟨wy,top⟩ | wy
  · have wu := low u (by omega)
    have wv := low v (by omega)
    have wx := low x (by omega)
    exact unc S sub T sub' left right dis (u+i) (v+i) (x+i) (y+i)
      (by omega) (by omega) (by omega) hu hv hx hy
  rcases wrap x i with ⟨wx,third⟩ | wx
  · have wu := low u (by omega)
    have wv := low v (by omega)
    exact unc T sub' S sub right left dis.symm (y+i) (u+i) (v+i) (x+i)
      (by omega) (by omega) (by omega) hy hu hv hx
  rcases wrap v i with ⟨wv,second⟩ | wv
  · have wu := low u (by omega)
    exact unc S sub T sub' left right dis (x+i) (y+i) (u+i) (v+i)
      (by omega) (by omega) (by omega) hx hy hu hv
  rcases wrap u i with ⟨wu,_⟩ | wu
  · exact unc T sub' S sub right left dis.symm (v+i) (x+i) (y+i) (u+i)
      (by omega) (by omega) (by omega) hv hx hy hu
  exact unc S sub T sub' left right dis (u+i) (v+i) (x+i) (y+i)
    (by omega) (by omega) (by omega) hu hv hx hy

end GroupOptimization.GeneralDeltaIP.Rural
