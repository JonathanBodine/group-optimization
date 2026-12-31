import GeneralDeltaChallenges.PerimeterEnds

/-! # Choosing cuts at a marked site or inside a subdivided edge -/

namespace GroupOptimization.GeneralDeltaIP.Perimeter

private theorem siteChoice (A p : ℕ) (f side : Bool) (low : 1 ≤ p) (high : p+2 ≤ A) :
    ∃ c : Bool → ℕ → Bool, (∀ b, Cut A f (c b)) ∧
      (∀ b, onEnd side (c b) p = b) ∧ (∀ b x, p ≠ x → c b x = c false x) := by
  let k (b : Bool) := if decide (f ≠ side) = b then p else p-1
  refine ⟨fun b x ↦ if x ≤ k b then f else !f, ?_, ?_, ?_⟩
  · intro b
    exact .inr ⟨k b, by unfold k; split <;> omega, fun _ _ _ ↦ rfl⟩
  · intro b
    have lt : ¬ p ≤ p-1 := by omega
    cases b <;> cases f <;> cases side <;> simp [onEnd,k,lt]
  intro b x ne
  have same : x ≤ k b ↔ x ≤ k false := by
    unfold k
    split_ifs <;> omega
  simp only [same]

theorem endChoice : EndChoice := by
  intro E V s t A a z D v y f side atEnd
  rcases v with P | ⟨e,j⟩
  · obtain ⟨_,low,high⟩ := atEnd
    obtain ⟨c,cut,hit,fixed⟩ := siteChoice A (s P) f side low high
    refine ⟨c,cut,?_,fun b x h ↦ fixed b x (h P rfl),?_⟩
    · intro b Q eq
      cases eq
      exact hit b
    · intro b e j eq
      cases eq
  simp only [AtEnd, Sum.elim_inr] at atEnd
  obtain ⟨_,_,high,longitudinal | transverse⟩ := atEnd
  · refine ⟨fun _ _ ↦ false, fun _ ↦ .inl (fun _ _ _ ↦ rfl), ?_,
      fun _ _ _ ↦ rfl, ?_⟩
    · intro b P eq
      cases eq
    intro b e' j' eq
    cases eq
    exact ⟨fun h ↦ by omega, fun _ ↦ rfl⟩
  let k := min (s (a e)) (s (z e))
  refine ⟨fun _ x ↦ if x ≤ k then f else !f,
    fun _ ↦ .inr ⟨k, by unfold k; omega, fun _ _ _ ↦ rfl⟩, ?_, fun _ _ _ ↦ rfl, ?_⟩
  · intro b P eq
    cases eq
  intro b e' j' eq
  cases eq
  refine ⟨fun _ ↦ ?_, fun h ↦ (h transverse.1).elim⟩
  simp only [k]
  split_ifs <;> first | omega | simp

end GroupOptimization.GeneralDeltaIP.Perimeter
