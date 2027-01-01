import GeneralDeltaIP.AstraPricing.Packet
import GeneralDeltaIP.AstraPricing.Size

/-! # Uniformity over all states and oracle answers -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Astra.Pricing

open Matrix Polyhedra IP GroupConstrainedIP GroupSFM GroupSFM.Machine
open scoped Classical

open Finset Certificates TrimodularIP.Program TrimodularIP.Margin

namespace Job

variable {k : ℕ} {Ω : Type} {E : Env Ω} {J : Ω → Job k} {m : Ω → ℕ}
  {X : ∀ i, (J i).Point} {L : ∀ i, List (J i).Point} {A : Ω → Quote k}

theorem compiled (k : ℕ) : ∃ d, Program (@policy k) d := by
  let N := @State.size k
  let src := @State.src k
  have hw : Time N (fun s ↦ (src s).words) := length k
  let D := make N src hw
  have a : Act D src := Act.arg _ rfl
  have b := step (J := fun s : State k ↦ s.j) (m := State.m) (L := State.L)
    (X := State.x) a.fst a.snd
  obtain ⟨q,d,e,r⟩ := Act.finish (N := N) (src := src) (h := hw)
    (accept := fun s y ↦ y = s.j.packet s.m s.L (s.j.policy s.m s.L) s.x) b (fun _ ↦ rfl)
  exact ⟨d,q,e,fun J m xs x ↦ r ⟨J,m,xs,x⟩⟩

end Job

end GroupOptimization.GeneralDeltaIP.Astra.Pricing
