import GeneralDeltaChallenges.RegularPricing
import GeneralDeltaIP.FiberCode.Results

/-! # Uniformity for arbitrary tabulations

A task contains a finite group whose carrier can be any small type,
so the class of all tasks lives one universe higher than a machine code.
If no single triple of program and degrees works, one failing request
per triple already forms a small counterexample family.
-/

namespace GroupOptimization.GeneralDeltaIP.Gain

open GroupSFM.Machine GroupConstrainedIP

theorem uniformExact_of_families {P : Task → Prop}
    (families : ∀ {Ω : Type} (J : Ω → Task), (∀ i, P (J i)) → UnrestrictedCode J) :
    UniformExact P := by
  by_contra bad
  let A := ICode × ℕ × ℕ
  have failure (a : A) : ∃ J : Task, P J ∧ ¬ ∀ (I : Box J.n) (c : Fin J.n → ℤ),
      Runs a.1 a.2.1 a.2.2 (cost (J.query I c)) (J.query I c) (J.optimal I c) := by
    by_contra h
    refine bad ⟨a.1,a.2.1,a.2.2,fun J hJ ↦ ?_⟩
    exact not_not.mp fun hf ↦ h ⟨J,hJ,hf⟩
  choose J hp hn using failure
  obtain ⟨q,d,e,run⟩ := families J hp
  exact hn (q,d,e) (run (q,d,e))

theorem uniformTransfer : UniformTransfer := by
  intro P R M good h
  obtain ⟨q,d,e,run⟩ := h
  apply uniformExact_of_families
  intro Ω J hp
  exact exactPricing J R M (fun i ↦ good _ (hp i)) ⟨q,d,e,fun i ↦ run _ (hp i)⟩

theorem UniformExact.mono {P Q : Task → Prop} (h : UniformExact P)
    (imp : ∀ J, Q J → P J) : UniformExact Q := by
  obtain ⟨q,d,e,run⟩ := h
  exact ⟨q,d,e,fun J hJ ↦ run J (imp J hJ)⟩

end GroupOptimization.GeneralDeltaIP.Gain
