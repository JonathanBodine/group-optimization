import GeneralDeltaChallenges.Paper2Prices
import TrimodularIP.Compression.BinaryPrice

/-! # Compiling the rational programs for Theorem 2.7 to the literal-free machine -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Paper.S2.Prices

open Matrix Polyhedra IP GroupSFM GroupSFM.Machine GroupConstrainedIP
open scoped Classical

variable {n B : ℕ}

open Certificates

theorem compile {Ω : Type} {s : Ω → ℕ} {x y : Ω → Value}
    {h : Time s (fun i ↦ (x i).words)} {P : Ω → Value → Prop}
    (r : SP (make s x h) y) (ok : ∀ i, P i (y i)) :
    ∃ p d e, ∀ i, Arithmetic p d e (s i) (x i) (P i) := by
  obtain ⟨p,t,hp,fit,_⟩ := r
  have cost : Time s (fun i ↦ (t i).time * Seed.factor (t i).time) :=
    fit.time.mul ((Small.const 64).mul ((((Small.const 8).mul fit.time).add (.const 80)).pow 2))
  obtain ⟨d,hd⟩ := cost
  obtain ⟨e,he⟩ := fit.bits.max (.const 3)
  refine ⟨Seed.compile p,d,e,fun i ↦ ?_⟩
  have hp' : WithLiterals.Exec silent p (x i) (t i) (y i) := hp i
  obtain ⟨a,run,time,bits,_⟩ := (Seed.translated hp').simulate
    (le_max_right (t i).bits 3) le_rfl (le_max_left _ _)
  refine ⟨a,y i,run,(Seed.noQueries run).1,?_,?_,ok i⟩
  · simpa only [Nat.add_zero] using
      ((Nat.le_add_right _ _).trans time).trans (hd i 0 trivial)
  · exact bits.trans (he i (x i).width ⟨le_rfl,hp'.silent.2.trans_le (Nat.zero_le _)⟩)

end GroupOptimization.GeneralDeltaIP.Paper.S2.Prices
