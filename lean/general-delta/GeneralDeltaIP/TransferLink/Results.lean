import GeneralDeltaChallenges.TransferRelay
import GeneralDeltaIP.ConsoleKit.Results
import GeneralDeltaIP.ConsoleRoad.Results

/-! # A relay along a single road link -/

namespace GroupOptimization.GeneralDeltaIP.Transfer

open Console Border

theorem linkMove : LinkMove := by
  intro n C S T _ P q h path parity i j adj
  have ne : i ≠ j := by omega
  have ends : ∃ t : Fin n, (t.castSucc = i ∧ t.succ = j) ∨
      (t.castSucc = j ∧ t.succ = i) := by
    rcases adj with ij | ji
    · exact ⟨⟨i.val, by omega⟩, .inl ⟨Fin.ext rfl, Fin.ext ij⟩⟩
    · exact ⟨⟨j.val, by omega⟩, .inr ⟨Fin.ext rfl, Fin.ext ji⟩⟩
  obtain ⟨t, ends⟩ := ends
  have hit : P.jump (.inl j) (q t) = 1 := by
    change (road P q).jump j t = 1
    rw [path, ite_eq_left (ends.elim (fun e ↦ .inr e.2.symm) (fun e ↦ .inl e.1.symm))]
  apply weaken (program P (start P q) (.inl j) (q t) hit)
  rintro x z a b ⟨same, zero⟩
  have ext : auxValue b = auxValue a := same (.inr ()) (by simp)
  have other (r) (diff : r ≠ j) : sites b r = sites a r := same (.inl r) (by simp [diff])
  refine ⟨ext, other i ne, ?_, ?_⟩
  · rw [onRoad P q path] at zero
    have extra : evaluate (P.jump ∘ Sum.inr) (extras b) (q t) =
        auxValue b * P.jump (.inr ()) (q t) := by
      simp [evaluate, auxValue, extras]
    rw [extra, ← parity t, ext] at zero
    have rule : ∀ x y p q z : ZMod 2, x + y + z * (p + q) = 0 →
        y = x + (p + q) * z ∧ x = y + (q + p) * z := by decide
    rcases ends with e | e
    · rw [e.1, e.2, other i ne] at zero
      exact (rule _ _ _ _ _ zero).1
    · rw [e.1, e.2, other i ne] at zero
      exact (rule _ _ _ _ _ zero).2
  · intro r off
    apply other
    unfold betweenSites at off
    omega

end GroupOptimization.GeneralDeltaIP.Transfer
