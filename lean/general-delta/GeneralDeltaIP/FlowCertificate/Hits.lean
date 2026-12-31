import GeneralDeltaIP.FlowCertificate.Values

/-! # Detecting crossings from the support of a column -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Flow.Cone.Tariff

open Finset Matrix
open scoped Classical

open Stable GroupSFM GroupSFM.Machine GroupConstrainedIP TrimodularIP.Margin

variable {Ω : Type} {E : Env Ω} {n m : Ω → ℕ} {src : Ω → Value}
  {f : ∀ i, Fin (m i) → Dart (Fin (n i))} {c : ∀ i, Fin (m i) → ℤ}

theorem crosses_iff {V : Type} [LinearOrder V] (S : Finset V) (d : Dart V) :
    crosses S d ↔ (∃ v, d.val v ≠ 0 ∧ v ∈ S) ∧ (∃ v, d.val v ≠ 0 ∧ v ∉ S) := by
  have p := (endpoints d).2
  rw [cross_axis]
  simp only [p,or_and_right,exists_or,exists_eq_left]
  tauto

theorem hitCode {d : ∀ i, Dart (Fin (n i))} {S : ∀ i, Finset (Fin (n i))}
    (a : SP E (fun i ↦ .integerVector (d i).val)) (s : SP E (fun i ↦ .mask (S i))) :
    SP E (fun i ↦ .bit (decide (crosses (S i) (d i)))) := by
  have w := a.len.any (R := fun i v ↦ (d i).val v ≠ 0 ∧ v ∈ S i)
    fun D h j ↦ ((((a.pull h).entry j).eqQ (Run.zeroQ D)).neg.conj ((s.pull h).mem j)).iff
      fun _ ↦ by simp
  have u := a.len.any (R := fun i v ↦ (d i).val v ≠ 0 ∧ v ∉ S i)
    fun D h j ↦ ((((a.pull h).entry j).eqQ (Run.zeroQ D)).neg.conj ((s.pull h).mem j).neg).iff
      fun _ ↦ by simp
  exact (w.conj u).iff fun _ ↦ (crosses_iff _ _).symm

end GroupOptimization.GeneralDeltaIP.Flow.Cone.Tariff
