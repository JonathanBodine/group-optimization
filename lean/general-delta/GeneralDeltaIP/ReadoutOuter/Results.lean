import GeneralDeltaChallenges.ReadoutSeven

/-! # Seven readings from a ladder with an outer sum attachment -/

namespace GroupOptimization.GeneralDeltaIP.Readout

open Relations

private theorem rail (a b : Fin 3) (ne : a ≠ b) (mid : a = 1 ∨ b = 1) :
    ∃ j : Fin 2, (j.castSucc = a ∧ j.succ = b) ∨ (j.castSucc = b ∧ j.succ = a) := by
  fin_cases a <;> fin_cases b <;> first | decide | contradiction

private def pins (a b e : Fin 3) : Set LadderLabel :=
  {.inl 2, .inr (.inl (true,0)), .inr (.inl (true,1)), .inr (.inr (.inl e)),
    .inr (.inr (.inr (false,a))), .inr (.inr (.inr (false,b)))}

private def labels (a b e : Fin 3) (j : Fin 2) : Fin 7 → LadderLabel :=
  ![.inr (.inr (.inr (true,1))), .inl 0, .inl 1, .inr (.inr (.inl a)),
    .inr (.inl (false,j)), .inr (.inr (.inl b)), .inr (.inr (.inr (false,e)))]

private theorem outerRead (p : Equiv.Perm (Fin 3)) (a b e : Fin 3)
    (ha : p a = 0) (hb : p b = 1) (he : p e = 2) (j : Fin 2)
    (edge : (j.castSucc = a ∧ j.succ = b) ∨ (j.castSucc = b ∧ j.succ = a))
    (w : LadderInput) (h : zeroAt (ladder p) (pins a b e) w) :
    ladder p w ∘ labels a b e j = seven ![w.2 (true,1),w.1 0,w.1 1] := by
  have cancel : ∀ x y : ZMod 2, x+y = 0 → x = y := by decide
  have l : w.2 (true,0) = w.2 (true,1) :=
    cancel _ _ (h (.inr (.inl (true,0))) (by simp [pins]))
  have r : w.2 (true,1) = w.2 (true,2) :=
    cancel _ _ (h (.inr (.inl (true,1))) (by simp [pins]))
  have flat (i : Fin 3) : w.2 (true,i) = w.2 (true,1) := by
    fin_cases i
    · exact l
    · rfl
    · exact r.symm
  have x : w.2 (false,e) = w.2 (true,1) :=
    (cancel _ _ (h (.inr (.inr (.inl e))) (by simp [pins]))).trans (flat e)
  have y : w.2 (false,a) = w.1 0 := by
    have val : w.2 (false,a) + top w.1 (p a) = 0 :=
      h (.inr (.inr (.inr (false,a)))) (by simp [pins])
    rw [ha] at val
    exact cancel _ _ val
  have z : w.2 (false,b) = w.1 1 := by
    have val : w.2 (false,b) + top w.1 (p b) = 0 :=
      h (.inr (.inr (.inr (false,b)))) (by simp [pins])
    rw [hb] at val
    exact cancel _ _ val
  funext i
  fin_cases i
  · exact add_zero _
  · rfl
  · rfl
  · change w.2 (false,a) + w.2 (true,a) = w.2 (true,1) + w.1 0
    rw [y, flat, add_comm]
  · change w.2 (false,j.castSucc) + w.2 (false,j.succ) = w.1 0 + w.1 1
    rcases edge with ⟨u,v⟩ | ⟨u,v⟩
    · rw [u,v,y,z]
    · rw [u,v,y,z,add_comm]
  · change w.2 (false,b) + w.2 (true,b) = w.2 (true,1) + w.1 1
    rw [z, flat, add_comm]
  · change w.2 (false,e) + top w.1 (p e) = w.2 (true,1) + w.1 0 + w.1 1
    rw [x, he, add_assoc]
    rfl

theorem outer : Outer := by
  intro p notMid
  let a := p.symm 0
  let b := p.symm 1
  let e := p.symm 2
  have ha : p a = 0 := p.apply_symm_apply _
  have hb : p b = 1 := p.apply_symm_apply _
  have he : p e = 2 := p.apply_symm_apply _
  have mid : a = 1 ∨ b = 1 := by
    have which : p 1 = 0 ∨ p 1 = 1 := by omega
    exact which.imp (fun h ↦ p.injective (ha.trans h.symm))
      (fun h ↦ p.injective (hb.trans h.symm))
  obtain ⟨j, edge⟩ := rail a b (fun h ↦ by rw [h, hb] at ha; contradiction) mid
  have read := outerRead p a b e ha hb he j edge
  refine ⟨pins a b e, labels a b e j, fun w h ↦ ⟨_, read w h⟩, ?_⟩
  intro v
  let m : Bits (Fin 3) := ![v 1,v 2,0]
  let u : LadderInput := (m, fun t ↦ if t.1 ∨ t.2 = e then v 0 else top m (p t.2))
  have ae : a ≠ e := by intro eq; rw [eq, he] at ha; contradiction
  have be : b ≠ e := by intro eq; rw [eq, he] at hb; contradiction
  have fits : zeroAt (ladder p) (pins a b e) u := by
    intro i hi
    simp only [pins, Set.mem_insert_iff, Set.mem_singleton_iff] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [ladder,u,m,ae,be,CharTwo.add_self_eq_zero]
  refine ⟨u, fits, (read u fits).trans (congrArg seven ?_)⟩
  funext i
  fin_cases i <;> rfl

end GroupOptimization.GeneralDeltaIP.Readout
