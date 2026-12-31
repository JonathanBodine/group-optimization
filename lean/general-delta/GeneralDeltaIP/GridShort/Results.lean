import GeneralDeltaChallenges.GridExchange

/-! # Finite interfaces for terminal-free shores over finite fields -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Grid

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

abbrev Report (K I : Type) (q : ℕ) :=
  Set (Set (Fin q → K) × Set (Fin q → K) × Fin (Nat.card (Fin q) + 1)) ×
    ∀ H : Set I, Set (Set ((H → K) × (Fin q → K)))

def report {K X : Type} [Field K] (I : Type) {q : ℕ} (A : Trace.Side K X (Fin q)) :
    Report K I q := (cutData A, minorData I A)

theorem shortSide : ShortSide := by
  intro K I _ _ _ q
  let R (d : Report K I q) := ∃ (X : Type) (_ : Fintype X) (A : Trace.Side K X (Fin q)),
    report I A = d
  have cases (d : {d : Report K I q // R d}) := d.property
  choose X j A eq using cases
  have fin : (Set.range (fun d ↦ Nat.card (X d))).Finite := Set.finite_range _
  obtain ⟨b,hb⟩ := fin.bddAbove
  refine ⟨b,?_⟩
  intro Y inst B
  let d : {d : Report K I q // R d} := ⟨report I B, Y,inst,B,rfl⟩
  have same : report I (A d) = report I B := eq d
  exact ⟨X d,j d,A d,hb ⟨d,rfl⟩,congrArg Prod.fst same,congrArg Prod.snd same⟩

end GroupOptimization.GeneralDeltaIP.Grid
