import GeneralDeltaIP.TrialCode.Results
import GeneralDeltaIP.TrialList.Results
import GeneralDeltaIP.StableValue.Results

/-! # The zero-flow case and the base of the recursion -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Stable.ValueRec

open Finset
open scoped Classical

open GroupSFM GroupSFM.Machine GroupConstrainedIP TrimodularIP.Margin

variable {Ω : Type} {E : Env Ω} {n : Ω → ℕ}
    {G : ∀ i, Graph (Fin (n i))} {A : ∀ i, Finset (Fin (n i))}
    {w : ∀ i, Fin (n i) → ℤ} {m : Ω → ℕ}
    {a : ∀ i, Fin (m i) → Cut (Fin (n i))} {r : ℕ} {src : Ω → Value}

def OnCore (r : ℕ) : Prop :=
  ∀ {Ω : Type} {src : Ω → Value} {n : Ω → ℕ}
    {G : ∀ i, Graph (Fin (n i))} {A : ∀ i, Finset (Fin (n i))} {w : ∀ i, Fin (n i) → ℤ},
    Binary src (fun i ↦ input (G i) (A i) (w i)) →
    (∀ i, Pack (G i) (A i) r) → (∀ i, Supported (G i) (A i) (w i)) →
    Binary src (fun i ↦ .rat (alpha (G i) (A i) (w i)))

theorem half
    (arg : Binary src (fun i ↦ input (G i) (A i) (w i)))
    (spec : ∀ i, Shortlist (G i) (A i) (w i) (a i))
    (none : ∀ i, ¬ ∃ j, (a i j).ready) :
    Binary src (fun i ↦ .rat (alpha (G i) (A i) (w i))) := by
  have seed : Binary src (fun _ ↦ Seed.seed true) := arg.fst
  refine Binary.map seed arg fun D h ↦ ?_
  have cost := profitCode (w := w) (A := A) h.snd.snd.snd h.snd.snd.fst
  refine (cost.divQ ((Run.oneQ D).addQ (Run.oneQ D)) (fun _ ↦ by norm_num)).congr fun i ↦ ?_
  have eq := (branchMaximum _ _ _ _ (spec i)).2.1 (none i)
  rw [← eq]
  push_cast
  congr 1
  ring

theorem base : OnCore 0 := by
  intro Ω src n G A w arg pack sat
  obtain ⟨m,a,spec,_⟩ := scanCode trialList 0 (G := G) (A := A) (w := w)
    arg.fst arg.snd.fst arg.snd.snd.fst arg.snd.snd.snd pack sat
  refine half arg spec ?_
  rintro i ⟨j,hj⟩
  obtain ⟨sub,odd,_⟩ := (spec i).sound j hj
  exact Pack.no_odd (Pack.mono (pack i) sub) odd

end GroupOptimization.GeneralDeltaIP.Stable.ValueRec
