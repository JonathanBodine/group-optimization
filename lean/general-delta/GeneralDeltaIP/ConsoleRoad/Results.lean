import GeneralDeltaChallenges.ConsoleRoad
import GeneralDeltaIP.SignalEnds.Results

/-! # Incidence readings on the road and contributions of the extra rows -/

namespace GroupOptimization.GeneralDeltaIP.Console

open Relations Border Timed Signal Wiring

private theorem splitEval {n : ℕ} {E C : Type} [Fintype E]
    (f : Rows n E → Bits C) (a : Bits (Rows n E)) (c : C) :
    evaluate f a c = evaluate (f ∘ Sum.inl) (sites a) c +
      evaluate (f ∘ Sum.inr) (extras a) c := by
  rw [evaluate, Fintype.sum_sum_type]
  rfl

theorem onRoad : OnRoad := by
  intro n E C S T _ _ P q pathP x z a j
  let v := fun i ↦ evaluate P.base x (q i) + (z ⬝ᵥ P.feed (q i))
  have first : sites (a + start P q x z) = sites a + integrate v := rfl
  have other : extras (a + start P q x z) = extras a := by
    funext e
    simp [extras,start]
  have pathEval (w) : evaluate (P.jump ∘ Sum.inl) w (q j) = w j.castSucc + w j.succ :=
    incidence (road P q) pathP w j
  rw [value, splitEval P.jump, first, other, pathEval,
    Pi.add_apply, Pi.add_apply, add_add_add_comm (sites a j.castSucc), (integrateStep v).2 j]
  change v j + (sites a j.castSucc + sites a j.succ + v j + _) = _
  rw [← add_assoc, add_left_comm, CharTwo.add_self_eq_zero, add_zero]

theorem roadLinks : Links := by
  intro n E C S T _ _ P q pathP i j adj
  let e : Fin n := ⟨i.val,by omega⟩
  have left : e.castSucc = i := Fin.ext rfl
  have right : e.succ = j := Fin.ext adj
  have jump (t) : P.jump (.inl t) (q e) = if t = e.castSucc ∨ t = e.succ then 1 else 0 :=
    pathP t e
  refine ⟨q e,by simp [jump,left],by simp [jump,right],?_⟩
  intro x z a zero
  rw [onRoad P q pathP, left, right, zero]
  simp only [evaluate, Pi.zero_apply, zero_mul, Finset.sum_const_zero, add_zero]
  exact (by decide : ∀ a b : ZMod 2, a+b = 0 ↔ a = b) _ _

theorem endpoints : Endpoints := by
  intro n E C S T _ _ P q x z zero
  have reduce {I : Type} (f : Rows (n+1) E → Bits I) (i : I) :
      evaluate f x i = evaluate (f ∘ Sum.inl) (sites x) i := by
    rw [splitEval,zero]
    simp [evaluate]
  have base : sites (start P q x z) = offset (road P q) (sites x) z := by
    change integrate _ = integrate _
    congr 1
    funext i
    rw [reduce P.base]
    rfl
  constructor
  · have sum : sites (start P q x z + x) = sites (start P q x z) + sites x := rfl
    rw [sum,base]
    funext ⟨i,b⟩
    cases b <;> simp [together,ends]
  exact funext (reduce P.out)

end GroupOptimization.GeneralDeltaIP.Console
