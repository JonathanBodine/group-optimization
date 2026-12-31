import GeneralDeltaIP.ReadingDecode.Basic

/-! # Decoding the maximizer and justifying rejection of infeasible readings -/

namespace GroupOptimization.GeneralDeltaIP.Gain.Reading

open Matrix

theorem decode : Decode := by
  intro q J B I z c a space ready read correct
  have eq := lift_equations space ready z
  unfold reply
  split
  · next accept =>
    obtain ⟨ok, const, target⟩ := accept
    obtain ⟨bounds, tag⟩ := correct.1 ok
    have box := ((transferBounds B.A I z ready.simple a.x).mpr ⟨const, bounds⟩).1
    refine Or.inr ⟨lift B.A z a.x, rfl, ⟨box, (eq _).trans target,
      (translate B.A J.L z c a.x).1.mpr tag⟩, ?_⟩
    intro y hy
    obtain ⟨x, rfl, _, hx⟩ := represent ready read hy
    rw [(translate B.A J.L z c a.x).2, (translate B.A J.L z c x).2]
    exact sub_le_sub_left (correct.2 x hx).2 _
  · next reject =>
    refine Or.inl ⟨rfl, ?_⟩
    rintro ⟨y, hy⟩
    obtain ⟨x, rfl, const, hx⟩ := represent ready read hy
    exact reject ⟨(correct.2 x hx).1, const, (eq x).symm.trans hy.2.1⟩

end GroupOptimization.GeneralDeltaIP.Gain.Reading
