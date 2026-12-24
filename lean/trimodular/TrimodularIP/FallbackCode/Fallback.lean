import TrimodularIP.Adaptive.TokenCode
import TrimodularIP.FallbackCode.Payment
import TrimodularIP.FallbackCode.Priced

/-! # Shared binary procedure for all expensive price probes -/

set_option autoImplicit false
noncomputable section
namespace GroupOptimization.TrimodularIP.FallbackCode

open Matrix Circuits GroupSFM GroupSFM.Machine GroupConstrainedIP Certificates IP Polyhedra Margin
open UnitBox TrimodularIP.Positive Finset Function
open scoped Classical

/-- The supplied mass assumptions are available at every probe, but this
part only needs the chart and circuit hypotheses. Each query carries its own
enumeration budget, computed from the trial in its input. -/
theorem fallback (solve : Priced) : Fallback := by
  intro Ω m n X v u B D t w z H s x T hf hm h ht hu hs hx hb hp _hmass
  let G := fun i ↦ job (X i) (w i) (t i) (s i) (v i) (B i) (D i)
    (z i) (H i) (u i) (x i) (T i) (hx i) (hp i)
  have arg := Binary.arg (fun k : Index G ↦ (G k.i).src) (fun k ↦ .fractions k.c)
  have seed := arg.fst.fst
  have a := arg.fst.snd
  have payload := a.snd.snd.snd.snd
  have hk := Binary.map seed a.snd.snd.snd.fst fun _ g ↦ tokenBudget g
  have three := Binary.map seed arg.snd fun E _ ↦ Run.const E 3
  have prices := Binary.map seed arg.snd fun _ g ↦ doubleCode g
  have run : Procedure (fun k : Index G ↦ (G k.i).probedata k.c)
      (fun k ↦ (G k.i).accept) := by
    refine solve (fun k : Index G ↦ 2340 * T k.i)
      (X := fun k : Index G ↦ X k.i) (v := fun k ↦ v k.i) (u := fun k ↦ u k.i)
      (B := fun k ↦ B k.i) (D := fun k ↦ D k.i) (p := fun _ ↦ 3)
      (z := fun k ↦ z k.i) (w := fun k ↦ w k.i) (s := fun k ↦ s k.i)
      (H := fun k ↦ H k.i) (x := fun k ↦ x k.i) (t := fun k ↦ t k.i)
      (c := fun k ↦ double k.c)
      seed payload.fst payload.snd.fst payload.snd.snd a.fst a.snd.fst a.snd.snd.fst
      three prices hk (fun k ↦ hf k.i) (fun k ↦ hm k.i) (fun k ↦ h k.i)
      (fun k ↦ ht k.i) (fun k ↦ hu k.i) (fun k ↦ hs k.i) (fun k ↦ hx k.i)
      (fun k ↦ hb k.i) ?_ ?_ ?_
    · intro k
      exact nonneg ((priceDisplay_iff _).mp k.allowed).1
    · intro k
      exact payment (h k.i) k.expensive
    intro k
    exact budget (hx k.i) ((priceDisplay_iff _).mp k.allowed).2.2
  obtain ⟨q,d,e,hq⟩ := run
  exact ⟨q,d,e,fun i c ha he ↦ hq ⟨i,c,ha,he⟩⟩

end GroupOptimization.TrimodularIP.FallbackCode
