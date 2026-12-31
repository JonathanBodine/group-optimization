import GeneralDeltaChallenges.TransferTerminal
import GeneralDeltaIP.ConsoleKit.Results

/-! # Reading and writing the auxiliary value at a singleton column -/

namespace GroupOptimization.GeneralDeltaIP.Transfer

open Finset Border Signal Console

theorem singletonReading : SingletonReading := by
  intro n C S T _ P o c i hit x z a
  have change := valueChange P o x z 0 a c
  rw [zero_add] at change
  have eval : evaluate P.jump a c = sites a i + auxValue a := by
    unfold evaluate
    rw [Fintype.sum_sum_type, sum_eq_single i]
    · simp [hit.1,(hit.2 i).mpr rfl,sites,auxValue]
    · intro j _ ne
      have zero : P.jump (.inl j) c = 0 :=
        (by decide : ∀ v : ZMod 2, v ≠ 1 → v = 0) _ (fun h ↦ ne ((hit.2 j).mp h))
      rw [zero,mul_zero]
    · simp
  rw [eval] at change
  exact (by decide : ∀ u v w t : ZMod 2,
    u + v = w + t → (v = 0 ↔ w = u + t)) _ _ _ _ change

theorem node : Node := by
  intro n C S T _ P o c i hit
  have test := singletonReading P o c i hit
  constructor
  · apply weaken (program P o (.inr ()) c hit.1)
    rintro x z a b ⟨keep,zero⟩
    have same : sites b = sites a := funext fun t ↦ keep (.inl t) (by simp)
    have eq := (test x z b).mp zero
    rw [same] at eq
    exact ⟨(by decide : ∀ u v w : ZMod 2, u = v + w → w = u + v) _ _ _ eq, same⟩
  · apply weaken (program P o (.inl i) c ((hit.2 i).mpr rfl))
    rintro x z a b ⟨keep,zero⟩
    have same : auxValue b = auxValue a := keep (.inr ()) (by simp)
    have eq := (test x z b).mp zero
    rw [same] at eq
    exact ⟨same,eq,fun t ne ↦ keep (.inl t) (by simp [ne])⟩

end GroupOptimization.GeneralDeltaIP.Transfer
