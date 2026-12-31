import GeneralDeltaIP.GuessBounds.Code

/-! # A polynomial list covering all bounded choices of half bounds -/

namespace GroupOptimization.GeneralDeltaIP.Stable.Box

open GroupSFM GroupSFM.Machine TrimodularIP.Margin
open Clause (Literal)
open Guess
open scoped Classical

theorem guessCode {Ω : Type} {src : Ω → Value} {n : Ω → ℕ}
    {C : ∀ i, System (Fin (n i))} (K : ℕ)
    (seed : Binary src (fun _ ↦ Seed.seed true))
    (size : Binary src (fun i ↦ .idx (n i)))
    (arg : Binary src (fun i ↦ data (C i))) :
    ∃ m : Ω → ℕ, ∃ d : ∀ i, Fin (m i) → Literal (Fin (n i)) → ℤ,
      (∀ i, ∀ x, holds (C i) x → ∀ P : Finset (Literal (Fin (n i))), P.card ≤ K →
        ∃ j, d i j = limits (C i) x P) ∧
      Binary src (fun i ↦ .vec (m i) fun j ↦ (Numbering.fin (n i)).node.weights (d i j)) := by
  let L := fun i ↦ slots (n i) (C i).k
  refine ⟨fun i ↦ ((L i).n + 1)^K, fun i ↦ guesses (n i) (C i).k K, fun i ↦ covers K (C i), ?_⟩
  refine Binary.map seed (size.pair arg.fst) fun E h ↦ ?_
  have radius : SP E (fun i ↦ .idx (C i).k) := h.snd
  have side := (radius.add radius).add (Run.one E)
  have count : SP E (fun i ↦ .idx (L i).n) := (h.fst.mul (Run.const E 2)).mul side
  refine (smallCount K count).vec fun D l key ↦ ?_
  have bits := smallCode K (E := D) (L := fun i ↦ L i.1) (a := fun i ↦ i.2) (count.pull l) key
  exact decodeCode (h.fst.pull l) (radius.pull l) bits

end GroupOptimization.GeneralDeltaIP.Stable.Box
