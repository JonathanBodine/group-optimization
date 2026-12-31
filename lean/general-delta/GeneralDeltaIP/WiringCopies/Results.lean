import GeneralDeltaChallenges.WiringKit

/-! # Copying a site in either direction without changing its source -/

namespace GroupOptimization.GeneralDeltaIP.Wiring

open Function Signal

theorem Kit.compose {n : ℕ} (U : Kit n) {f g : Fin n → Fin n}
    (hf : U.moves (fun a b ↦ b = a ∘ f)) (hg : U.moves (fun a b ↦ b = a ∘ g)) :
    U.moves (fun a b ↦ b = a ∘ (f ∘ g)) := by
  apply U.weak (U.chain hf hg)
  rintro a b ⟨c,rfl,rfl⟩
  rfl

theorem copies : Copies := by
  intro n U i j
  have dist : ∃ d : ℕ, i.val + d = j.val ∨ j.val + d = i.val :=
    ⟨j.val - i.val + (i.val - j.val), by omega⟩
  obtain ⟨d,h⟩ := dist
  induction d generalizing i with
  | zero =>
    have eq : i = j := Fin.ext (by omega)
    exact ⟨id,U.same,eq,fun _ _ ↦ rfl⟩
  | succ d ih =>
    have step : ∃ a : Fin n, (i.val + 1 = a.val ∨ a.val + 1 = i.val) ∧
        (a.val + d = j.val ∨ j.val + d = a.val) := by
      rcases h with h | h
      · exact ⟨⟨i.val+1,by omega⟩,.inl rfl,.inl (by dsimp; omega)⟩
      · exact ⟨⟨i.val-1,by omega⟩,.inr (by dsimp; omega),.inr (by dsimp; omega)⟩
    obtain ⟨a,adj,closer⟩ := step
    obtain ⟨f,move,hit,off⟩ := ih a closer
    refine ⟨f ∘ overwrite i a,U.compose move (U.copy i a adj),?_,?_⟩
    · simp [overwrite,hit]
    intro t outside
    simp only [lt_min_iff,max_lt_iff] at outside
    have ne : t ≠ i := by omega
    rw [comp_apply,overwrite,ite_eq_right ne]
    apply off
    simp only [lt_min_iff,max_lt_iff]
    omega

end GroupOptimization.GeneralDeltaIP.Wiring
