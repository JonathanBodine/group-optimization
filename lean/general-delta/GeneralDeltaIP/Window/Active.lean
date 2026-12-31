import GeneralDeltaIP.Window.Working
import GeneralDeltaIP.Window.Endpoints
import TrimodularIP.Timing.Status

/-!
# Constructing the box after a feasible LP reply

The existing trimodular status decoder only reads the LP tag, ray and
vertex. Its working-cost branch also works for an arbitrary determinant
bound and the original integer objective.
-/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Window

open Matrix Polyhedra IP GroupConstrainedIP Certificates GroupSFM GroupSFM.Machine
open TrimodularIP.Program TrimodularIP.Short.Translation

variable {Δ : ℕ}

section

variable {I : Instance} {x : Value}

theorem Prepared.status_eq (h : Prepared I Δ x) :
    ∃ y z, x = .pair (.pair (.idx (status x)) y) z := by
  cases h <;> exact ⟨_,_,rfl⟩

theorem Prepared.inactive (h : Prepared I Δ x) (he : status x = 0) :
    I.Correct .infeasible := by
  cases h with
  | infeasible h => exact h
  | optimal | unbounded => cases he

theorem Prepared.active (h : Prepared I Δ x) (he : status x ≠ 0) :
    ∃ (y z : Value) (Q : Query I Δ), x = activeReply y z Q.ray Q.v ∧ Q.Valid := by
  cases h with
  | infeasible => exact (he rfl).elim
  | optimal x v hv => exact ⟨.fractions x,.bit false,⟨v,none⟩,rfl,hv⟩
  | unbounded x y v d hv => exact ⟨.fractions x,.fractions y,⟨v,some d⟩,rfl,hv⟩

theorem Query.vector_eq {n : ℕ} (a : Option (Vec ℤ n)) :
    vectorReply a = Query.vector a := by
  cases a <;> rfl

end

variable {Ω : Type} {E : Env Ω} {I : Ω → Instance} {x : Ω → Value}

/-- Build the singleton-labelled input with negated cost and unit denominators,
then charge the Paper II subroutine at dimension m + n + 1. -/
theorem prepareAct (hΔ : 1 ≤ Δ) (u : Act E (fun _ ↦ Seed.seed true))
    (arg : Act E (fun i ↦ (I i).input)) (hI : ∀ i, (I i).Promised Δ) :
    Computes E (fun i ↦ Prepared (I i) Δ) := by
  have req := TrimodularIP.Short.Basis.requestAct u arg.fst arg.snd.fst arg.snd.snd
  have sz := ((indexBound arg.fst.len).add (indexBound arg.snd.snd.len)).add (.const 1)
  obtain ⟨q,d,e,run⟩ := prepare hΔ
  exact subroutine req sz fun i ↦ run (I i) (hI i)

/-- Include the vertex, optional direction, working objective, endpoints
and widths in the data available to the next program. -/
theorem activeAct (u : Act E (fun _ ↦ Seed.seed true))
    (arg : Act E (fun i ↦ (I i).input)) (hx : Act E x)
    (hp : ∀ i, Prepared (I i) Δ (x i)) (he : ∀ i, status (x i) ≠ 0) :
    ∃ Q : ∀ i, Query (I i) Δ, Act E (fun i ↦ (Q i).input) ∧ ∀ i, (Q i).Valid := by
  choose y z Q eq valid using fun i ↦ (hp i).active (he i)
  have hr := actCongr hx eq
  have hd := mapAct u (hr.pair arg.snd.snd) fun _ h ↦
    activeCode (d := fun i ↦ (Q i).ray) (v := fun i ↦ (Q i).v) (y := y) (z := z) h.fst h.snd
  have ray := actCongr hd.fst (fun i ↦ Query.vector_eq (Q i).ray)
  have box := Query.endpointsAct (Q := Q) u arg.fst arg.snd.fst hr.snd valid
  exact ⟨Q,hr.snd.pair (ray.pair (hd.snd.pair box)),valid⟩

end GroupOptimization.GeneralDeltaIP.Window
