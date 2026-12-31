import GeneralDeltaChallenges.GridLayers

/-! # Distinguishing grid edges by their vertex readings -/

namespace GroupOptimization.GeneralDeltaIP.Grid.GridBasis

variable {n : ℕ}

def start : Edge n → Vertex n :=
  Sum.elim (fun a ↦ (a.1.castSucc,a.2)) (fun a ↦ (a.1,a.2.castSucc))

def finish : Edge n → Vertex n :=
  Sum.elim (fun a ↦ (a.1.succ,a.2)) (fun a ↦ (a.1,a.2.succ))

def level (a : Vertex n) := a.1.val + a.2.val

theorem rise (e : Edge n) : level (start e) < level (finish e) := by
  cases e <;> simp [start,finish,level]

theorem different (e : Edge n) : start e ≠ finish e :=
  fun h ↦ (rise e).ne (congrArg level h)

theorem value (p : Vertex n → ZMod 2) (e : Edge n) :
    difference n p e = p (start e) + p (finish e) := by
  have eq : ∀ a b : ZMod 2, a-b = a+b := by decide
  cases e <;> exact eq _ _

private theorem endpoints {e f : Edge n} (a : start e = start f) (b : finish e = finish f) :
    e = f := by
  have ne (x : Fin n) : x.castSucc ≠ x.succ :=
    (show x.castSucc < x.succ from Nat.lt_succ_self x.val).ne
  rcases e with ⟨i,j⟩|⟨i,j⟩ <;> rcases f with ⟨k,l⟩|⟨k,l⟩ <;>
    simp [start,finish] at a b ⊢
  · exact a
  · exact (ne i (a.1.trans b.1.symm)).elim
  · exact (ne k (a.1.symm.trans b.1)).elim
  exact a

theorem distinguish {e f : Edge n}
    (same : ∀ p : Vertex n → ZMod 2, difference n p e = difference n p f) :
    e = f := by
  have test (p) := same p
  simp only [value] at test
  have swap {u v : Edge n} (ne : start u ≠ start v)
      (eq : ∀ p : Vertex n → ZMod 2, p (start u) + p (finish u) =
        p (start v) + p (finish v)) : start u = finish v := by
    by_contra miss
    have h := eq (Pi.single (start u) 1)
    simp [(different u).symm,ne.symm,Ne.symm miss] at h
  have first : start e = start f := by
    by_contra miss
    have a := rise e
    have b := rise f
    rw [swap miss test] at a
    rw [swap (Ne.symm miss) (fun p ↦ (test p).symm)] at b
    exact (lt_asymm a b)
  apply endpoints first
  by_contra miss
  have h := test (Pi.single (finish e) 1)
  rw [first] at h
  simpa [Ne.symm miss] using add_left_cancel h

end GroupOptimization.GeneralDeltaIP.Grid.GridBasis
