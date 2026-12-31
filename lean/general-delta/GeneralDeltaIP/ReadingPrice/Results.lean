import GeneralDeltaIP.ReadingPrice.Solve

/-! # A uniform program for fixed signed packing and group bounds -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Gain.Reading

open Finset Matrix Module Cap
open scoped Classical

open GroupSFM GroupSFM.Machine GroupConstrainedIP TrimodularIP.Margin

theorem pricing : Pricing := by
  intro q D g
  by_contra bad
  let A := ICode × ℕ × ℕ
  have failure (a : A) : ∃ J : Base, J.Ready (display q) D g ∧
      ∃ (I : Box J.n) (c : Fin J.n → ℤ),
        ¬ Runs a.1 a.2.1 a.2.2 (cost (J.input I c)) (J.input I c) (J.optimal I c) := by
    by_contra h
    exact bad ⟨a.1,a.2.1,a.2.2,fun J hj I c ↦ not_not.mp fun hf ↦ h ⟨J,hj,I,c,hf⟩⟩
  choose J h I c hn using failure
  obtain ⟨p,d,e,run⟩ := solve (J := J) h I c
  exact hn (p,d,e) (run (p,d,e))

end GroupOptimization.GeneralDeltaIP.Gain.Reading
