import GeneralDeltaIP.BonusScheme.Code

/-! # Optimizing simultaneous conjunction rewards -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Stable.Bonus

open Finset
open scoped Classical

open Clause GroupSFM GroupSFM.Machine GroupConstrainedIP TrimodularIP.Margin

variable {Ω : Type} {E : Env Ω} {src : Ω → Value} {n m : Ω → ℕ}
    {G : ∀ i, Scheme (n i) (m i)} {L : ∀ i, Finset (Fin (n i)) → Prop}

theorem projectCode {X : ∀ i, Finset (Fin (n i + m i))}
    (size : SP E (fun i => .idx (n i)))
    (code : SP E (fun i => (Numbering.fin (n i + m i)).bits (X i))) :
    SP E (fun i => (Numbering.fin (n i)).bits (project (X i))) := by
  refine size.vec fun F f a => ?_
  refine ((code.pull f).get (i := fun i => i.2.castAdd (m i.1)) a).congr fun i => ?_
  simp [project,Numbering.fin]
  congr 1

theorem projectTest (seed : Binary src (fun _ => Seed.seed true))
    (arg : Binary src (fun i => (G i).input))
    (ht : Polynomial.Tests src L) :
    Polynomial.Tests src (n := fun i => n i + m i) (fun i X => L i (project X)) := by
  have key := Binary.arg (fun i : Σ i, Finset (Fin (n i + m i)) => src i.1)
    fun i => (Numbering.fin (n i.1 + m i.1)).bits i.2
  have data := Binary.map (key.fst.seq (seed.pull Sigma.fst))
    ((key.fst.seq (arg.fst.pull Sigma.fst)).pair key.snd)
    (z := fun i => (Numbering.fin (n i.1)).bits (project i.2)) fun _ a =>
      projectCode (n := fun i : Σ i, Finset (Fin (n i + m i)) => n i.1) (m := fun i => m i.1) a.fst a.snd
  exact bitData_iff.mpr (ht.apply Sigma.fst key.fst data)

theorem pricing : Pricing := by
  intro g d r Ω src n m G L seed arg ht size pos pack
  have base := bitData_iff.mp seed
  have data := bitData_iff.mp arg
  have code := Binary.map base data (z := fun i => Tested.input (clauses (G i)) (gains (G i)))
    fun _ x => clauseCode x
  obtain ⟨b,ok,out⟩ := Tested.pricing (g := g) (d := d) (r := r) (bitData_iff.mpr code)
    (projectTest base data ht) (fun i => test (size i)) (fun i => packing _ (pack i))
  refine ⟨fun i => take (b i), fun i => correct _ (pos i) (ok i), bitData_iff.mpr ?_⟩
  refine Binary.map base (data.fst.pair (bitData_iff.mp out)) fun _ h => ?_
  exact h.snd.fst.both (projectCode (n := n) (m := m) h.fst h.snd.snd)

end GroupOptimization.GeneralDeltaIP.Stable.Bonus
