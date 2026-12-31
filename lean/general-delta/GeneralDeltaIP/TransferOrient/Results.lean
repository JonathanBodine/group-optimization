import GeneralDeltaChallenges.TransferOrient

/-! # Choosing the long side and the storage pair at a terminal -/

namespace GroupOptimization.GeneralDeltaIP.Transfer

open Wiring

private theorem adjacentChanges {n : ℕ} {h : State (n+1)} (close : tight h)
    {a b c d : Fin (n+1)} (ab : a.val + 1 = b.val) (cd : c.val + 1 = d.val)
    (ha : h a ≠ h b) (hc : h c ≠ h d) : c.val ≤ a.val + 1 := by
  let i : Fin n := ⟨a.val,by omega⟩
  let j : Fin n := ⟨c.val,by omega⟩
  apply (close i j ?_ ?_).2
  · rw [show i.castSucc = a from Fin.ext rfl, show i.succ = b from Fin.ext ab]
    exact ha
  · rw [show j.castSucc = c from Fin.ext rfl, show j.succ = d from Fin.ext cd]
    exact hc

theorem orient : Orient := by
  intro n h i l r li ir close unflanked
  let a : Fin (n+1) := ⟨l.val+1,by omega⟩
  let b : Fin (n+1) := ⟨l.val+2,by omega⟩
  let c : Fin (n+1) := ⟨l.val+3,by omega⟩
  let x : Fin (n+1) := ⟨i.val+1,by omega⟩
  let y : Fin (n+1) := ⟨i.val+2,by omega⟩
  let z : Fin (n+1) := ⟨i.val+3,by omega⟩
  have ci : c.val+1 = i.val := li
  have zr : z.val+1 = r.val := ir
  have order : l < a ∧ a < b ∧ b < c ∧ c < i ∧ i < x ∧ x < y ∧ y < z ∧ z < r := by
    simp only [Fin.lt_def,a,b,c,x,y,z]
    omega
  by_cases left : h a = h b ∧ h b = h c ∧ h c = h i
  · by_cases store : h x = h y
    · exact ⟨⟨a,b,c,i,x,y⟩,rfl,.inl (by dsimp; omega),left.1,left.2.1,left.2.2,store⟩
    have outer : h z = h r := by
      by_contra change
      have := adjacentChanges close (show x.val + 1 = y.val from rfl) zr store change
      omega
    exact ⟨⟨a,b,c,i,z,r⟩,rfl,.inl (by dsimp; omega),left.1,left.2.1,left.2.2,outer⟩
  have right : h i = h x ∧ h x = h y ∧ h y = h z := by
    by_contra fail
    simp only [not_and_or] at left fail
    have ab : a.val + 1 = b.val := rfl
    have bc : b.val + 1 = c.val := rfl
    have ix : i.val + 1 = x.val := rfl
    have xy : x.val + 1 = y.val := rfl
    have yz : y.val + 1 = z.val := rfl
    rcases left with first | second | third <;> rcases fail with fourth | fifth | sixth
    · have := adjacentChanges close ab ix first fourth
      omega
    · have := adjacentChanges close ab xy first fifth
      omega
    · have := adjacentChanges close ab yz first sixth
      omega
    · have := adjacentChanges close bc ix second fourth
      omega
    · have := adjacentChanges close bc xy second fifth
      omega
    · have := adjacentChanges close bc yz second sixth
      omega
    · apply unflanked
      rintro j (eq | eq)
      · have pos : j.val = i.val := congrArg Fin.val eq
        rw [eq,show j.succ = x from Fin.ext ((congrArg Nat.succ pos).trans ix)]
        exact fourth
      · have pos : j.val+1 = i.val := congrArg Fin.val eq
        rw [eq,show j.castSucc = c from Fin.ext (Nat.add_right_cancel (pos.trans ci.symm))]
        exact third
    · have := adjacentChanges close ci xy third fifth
      omega
    · have := adjacentChanges close ci yz third sixth
      omega
  obtain ⟨ix,xy,yz⟩ := right
  by_cases pair : h b = h c
  · exact ⟨⟨z,y,x,i,c,b⟩,rfl,.inr (by dsimp; omega),yz.symm,xy.symm,ix.symm,pair.symm⟩
  have outer : h l = h a := by
    by_contra change
    have := adjacentChanges close (show l.val + 1 = a.val from rfl)
      (show b.val + 1 = c.val from rfl) change pair
    omega
  exact ⟨⟨z,y,x,i,a,l⟩,rfl,.inr (by dsimp; omega),yz.symm,xy.symm,ix.symm,outer.symm⟩

end GroupOptimization.GeneralDeltaIP.Transfer
