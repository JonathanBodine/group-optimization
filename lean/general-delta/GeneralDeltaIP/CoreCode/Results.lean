import GeneralDeltaIP.CoreCode.Input
import GeneralDeltaIP.StableLP.Results

/-! # Computing the fixed ones and the fractional core -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Stable.Relax

open GroupSFM GroupSFM.Machine GroupConstrainedIP TrimodularIP.Margin
open scoped Classical

variable {Ω : Type} {E : Env Ω} {n : Ω → ℕ} {G : ∀ i, Graph (Fin (n i))}
    {A : ∀ i, Finset (Fin (n i))} {w : ∀ i, Fin (n i) → ℤ}

open CoreCode

private theorem bitsCode {S : ∀ i, Finset (Fin (n i))}
    (h : SP E (fun i ↦ .vec (n i) fun j ↦ .bit (decide (j ∈ S i)))) :
    SP E (fun i ↦ (Numbering.fin (n i)).bits (S i)) := by
  refine h.congr fun i ↦ congrArg (Value.vec _) ?_
  funext j
  apply congrArg Value.bit
  apply congrArg (@decide (j ∈ S i))
  exact Subsingleton.elim _ _

/-- Compare to the common denominator directly, so extracting either
mask takes only integer comparisons. -/
private theorem masks {Z : ∀ i, Solution (Fin (n i))}
    (pos : ∀ i, 0 < (Z i).p)
    (data : SP E (fun i ↦ Value.pair (.rat (Z i).p)
      ((Numbering.fin (n i)).weights (Z i).x))) :
    SP E (fun i ↦ Value.pair ((Numbering.fin (n i)).bits (ones (point (Z i))))
      ((Numbering.fin (n i)).bits (core (point (Z i))))) := by
  have hp (i : Ω) : 0 < ((Z i).p : ℚ) := by exact_mod_cast pos i
  have x : SP E (fun i ↦ .integerVector (Z i).x) := data.snd
  refine Run.both (P := fun _ _ ↦ True) (Q := fun _ _ ↦ True) ?_ ?_
  · refine bitsCode (x.len.vec fun _ l j ↦ ?_)
    refine (((x.pull l).entry j).eqQ (data.fst.pull l)).iff fun i ↦ ?_
    simp [ones, point, div_eq_iff (hp i.1).ne']
  · refine bitsCode (x.len.vec fun F l j ↦ ?_)
    have b := (x.pull l).entry j
    refine (((Run.zeroQ F).ltQ b).conj (b.ltQ (data.fst.pull l))).iff fun i ↦ ?_
    simp [core, point, div_lt_iff₀ (hp i.1), lt_div_iff₀ (hp i.1)]

theorem coreCode {src : Ω → Value}
    (seed : Binary src (fun _ ↦ Seed.seed true))
    (graph : Binary src (fun i ↦ (Numbering.fin (n i)).graph (G i)))
    (bits : Binary src (fun i ↦ (Numbering.fin (n i)).bits (A i)))
    (weights : Binary src (fun i ↦ (Numbering.fin (n i)).weights (w i))) :
    ∃ x : ∀ i, Fin (n i) → ℚ,
      (∀ i, Optimal (G i) (A i) (w i) (x i) ∧ ∃ μ, Prices (G i) (A i) (w i) (x i) μ) ∧
      Binary src (fun i ↦ Value.pair ((Numbering.fin (n i)).bits (ones (x i)))
        ((Numbering.fin (n i)).bits (core (x i)))) := by
  have valid := fun i ↦ validModel (G i) (A i) (w i)
  obtain ⟨Z, cert, code⟩ := NumberLP.solve (fun i ↦ rows (n i)) (fun i ↦ Numbering.fin (n i))
    (fun i ↦ model (G i) (A i) (w i)) 2 (input seed graph bits weights)
    (fun i ↦ (valid i).2) (fun i ↦ (valid i).1)
  refine ⟨fun i ↦ point (Z i), ?_, ?_⟩
  · intro i
    have facts := certified _ _ _ _ (cert i)
    exact ⟨facts.1, _, facts.2⟩
  exact Binary.map seed code.fst fun _ data ↦ masks (Z := Z) (fun i ↦ (cert i).pos) data

end GroupOptimization.GeneralDeltaIP.Stable.Relax
