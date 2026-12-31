import GeneralDeltaChallenges.ExchangeMoves
import GeneralDeltaIP.ConsoleKit.Results

/-! # Exchanging two site values by reading the same column twice -/

namespace GroupOptimization.GeneralDeltaIP.Exchange

open Console

theorem tripleOf (read : Reread) (slide : Slide) : Triple := by
  intro n C S T _ P q path c i j k ij jk hi hj hk gap
  apply Console.weaken (Console.seq (program P (start P q) (.inl k) c hk)
    (Console.seq (slide P q path i j ij.le) (program P (start P q) (.inl j) c hj)))
  rintro x z a b ⟨w,⟨save,first⟩,v,⟨moved,fixed⟩,finish,last⟩
  have before (t) (ne : t ≠ k) : sites w t = sites a t := save (.inl t) (by simp [ne])
  have after (t) (ne : t ≠ j) : sites b t = sites v t := finish (.inl t) (by simp [ne])
  have off (t) (ne : t ≠ j) (out : t < i ∨ j ≤ t) : sites b t = sites w t :=
    (after t ne).trans (fixed t out)
  have eq : sites w i + sites b i = sites w j + sites b j := by
    apply read P (start P q) x z w b c (.inl i) (.inl j) (by simp [ij.ne]) hi hj first last
    rintro (t | e) contact ni nj
    · simp only [ne_eq, Sum.inl.injEq] at ni nj
      apply off t nj
      by_contra! inside
      exact gap t (lt_of_le_of_ne inside.1 (Ne.symm ni)) inside.2 contact
    · exact e.elim
  have put : sites b i = sites w j := (after i ij.ne).trans moved
  rw [put, add_comm (sites w i)] at eq
  refine ⟨Subsingleton.elim _ _,fun _ ↦ ⟨put.trans (before j jk.ne),?_,?_⟩⟩
  · exact (add_left_cancel eq).symm.trans (before i (ij.trans jk).ne)
  · intro t outside
    exact (off t (by omega) (by omega)).trans (before t (by omega))

theorem pairOf (read : Reread) (slide : Slide) : Pair := by
  intro n C S T _ P q path c l i j k li ij jk hi hk gap
  apply Console.weaken (Console.seq (program P (start P q) (.inl k) c hk)
    (Console.seq (slide P q path l j (li.trans ij).le) (program P (start P q) (.inl i) c hi)))
  rintro x z a b ⟨w,⟨save,first⟩,v,⟨moved,fixed⟩,finish,last⟩
  have before (t) (ne : t ≠ k) : sites w t = sites a t := save (.inl t) (by simp [ne])
  have after (t) (ne : t ≠ i) : sites b t = sites v t := finish (.inl t) (by simp [ne])
  have off (t) (ne : t ≠ i) (out : t < l ∨ j ≤ t) : sites b t = sites w t :=
    (after t ne).trans (fixed t out)
  have eq : sites w i + sites b i = sites w k + sites b k := by
    apply read P (start P q) x z w b c (.inl i) (.inl k) (by simp [(ij.trans jk).ne])
      hi hk first last
    rintro (t | e) contact ni nk
    · simp only [ne_eq, Sum.inl.injEq] at ni
      apply off t ni
      by_contra! inside
      exact gap t inside.1 inside.2.le ni contact
    · exact e.elim
  rw [off k (ij.trans jk).ne' (.inr jk.le), CharTwo.add_self_eq_zero] at eq
  have get : sites b i = sites w i :=
    (by decide : ∀ a b : ZMod 2, a+b = 0 → b = a) _ _ eq
  refine ⟨Subsingleton.elim _ _,fun _ ↦ ⟨?_,get.trans (before i (ij.trans jk).ne),?_⟩⟩
  · exact ((after l li.ne).trans moved).trans (before j jk.ne)
  · intro t outside
    exact (off t (by omega) (by omega)).trans (before t (by omega))

end GroupOptimization.GeneralDeltaIP.Exchange
