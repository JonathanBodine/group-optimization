import GeneralDeltaIP.Guided.Program
import GeneralDeltaIP.Supplied.Results

/-! # Pricing with an explicit TU comparison in the equation interface -/

namespace GroupOptimization.GeneralDeltaIP.Pricing

open GroupSFM.Machine GroupConstrainedIP Certificates Guided

/-- Compile the supplied-comparison solver at the original equation
budget, uniformly over comparison dimensions and finite group tables. -/
theorem guidedTransfer : GuidedTransfer := by
  intro D g k a solve
  let N := @Request.budget D g k a
  let src := @Request.input D g k a
  have words : Time N (fun i ↦ (src i).words) := Request.input_words
  let E := make N src words
  have arg : Act E src := Act.arg _ rfl
  obtain ⟨_,code,ok⟩ := Request.execute (R := id) (E := E) solve arg Small.base
  obtain ⟨q,d,e,run⟩ := Act.finish (N := N) (src := src) (h := words)
    (accept := Request.valid) code ok
  exact ⟨q,d,e,fun J h T valid ↦ run ⟨J,h,T,valid⟩⟩

/-- The single-gain case needs no further splitting hypothesis. -/
theorem guidedOne : GuidedOne :=
  fun D g k hD ↦ guidedTransfer D g k 1 (Gain.suppliedOne D g k hD)

end GroupOptimization.GeneralDeltaIP.Pricing
