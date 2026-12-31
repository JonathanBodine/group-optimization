import GeneralDeltaIP.BoxBranch.Translate
import GeneralDeltaIP.ClausePricing.Results
import GeneralDeltaIP.BoxClauseCode.Results

/-! # Computing the shifted target in the input group -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Stable.Box

open Finset
open scoped Classical

open GroupSFM GroupSFM.Machine GroupConstrainedIP TrimodularIP.Margin
open Clause (Literal)

variable {Ω : Type} {src : Ω → Value} {n m : Ω → ℕ} {C : ∀ i, System (Fin (n i))}
    {t w : ∀ i, Fin (n i) → ℤ} {L : ∀ i, Labelling.{0} (n i)} {g r : ℕ}

theorem shiftCode (seed : Binary src (fun _ ↦ Seed.seed true))
    (lab : Binary src (fun i ↦ (L i).input))
    (floors : Binary src (fun i ↦ .integerVector (floor (t i)))) :
    Binary src (fun i ↦ (shift (L i) (t i)).input) := by
  have sub : Binary src (fun i ↦ .element (L i).e (tag (L i).γ (floor (t i)))) :=
    Binary.integer seed (lab.pair floors) fun _ hs h ↦
      h.fst.evaluateZ (x := fun i ↦ floor (t i)) h.snd hs
  refine Binary.map seed (lab.pair sub) fun _ h ↦ ?_
  exact h.fst.fst.both (h.fst.snd.fst.both
    (h.fst.labellingGroup.groupSub (a := fun i ↦ (L i).r)
      (b := fun i ↦ tag (L i).γ (floor (t i))) h.fst.snd.snd h.snd))

theorem recoverCode {a : ∀ i, Reply (Fin (n i))}
    (seed : Binary src (fun _ ↦ Seed.seed true))
    (floors : Binary src (fun i ↦ .integerVector (floor (t i))))
    (reply : Binary src (fun i ↦ (a i).encode (Numbering.fin (n i)))) :
    Binary src (fun i ↦ (recover (t i) (a i)).encode) := by
  refine Binary.map seed (floors.pair reply) fun E h ↦ ?_
  have bits : SP E (fun i ↦ .mask (a i).chosen) := by
    have b := h.snd.snd
    simp_rw [bits_mask] at b
    exact b
  refine h.snd.fst.both (Q := fun _ _ ↦ True) ?_
  refine h.fst.len.vec fun D l j ↦ ?_
  have p := (h.fst.pull l).get (i := fun i ↦ i.2) j
  have b := (bits.pull l).mem (i := fun i ↦ i.2) j
  exact (b.ite (p.addQ (Run.oneQ D)) p).congr fun i ↦ by
    by_cases h : i.2 ∈ (a i.1).chosen <;> simp [recover, choose, option,h]

end GroupOptimization.GeneralDeltaIP.Stable.Box
