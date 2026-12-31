import GeneralDeltaIP.ValueRec.Base
import GeneralDeltaIP.CoreCode.Results
import GeneralDeltaIP.StableCore.Results

/-! # Reduction to the fractional vertices with integral weights -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Stable.ValueRec

open Finset
open scoped Classical

open GroupSFM GroupSFM.Machine GroupConstrainedIP TrimodularIP.Margin

variable {Ω : Type} {E : Env Ω} {n : Ω → ℕ}
    {G : ∀ i, Graph (Fin (n i))} {A : ∀ i, Finset (Fin (n i))}
    {w : ∀ i, Fin (n i) → ℤ} {m : Ω → ℕ}
    {a : ∀ i, Fin (m i) → Cut (Fin (n i))} {r : ℕ} {src : Ω → Value}

theorem extend (small : OnCore r)
    (arg : Binary src (fun i ↦ input (G i) (A i) (w i)))
    (pack : ∀ i, Pack (G i) (A i) r) :
    Binary src (fun i ↦ .rat (alpha (G i) (A i) (w i))) := by
  have seed : Binary src (fun _ ↦ Seed.seed true) := arg.fst
  obtain ⟨x,ok,masks⟩ := Relax.coreCode (G := G) (A := A) (w := w)
    seed arg.snd.fst arg.snd.snd.fst arg.snd.snd.snd
  have facts (i) : Relax.CoreFacts (G i) (A i) (w i) (x i) := by
    obtain ⟨h,μ,price⟩ := ok i
    exact Relax.persistent _ _ _ _ _ h price
  have inner := Binary.map seed (arg.snd.snd.snd.pair masks.snd) fun _ d ↦
    maskCode (w := w) (A := fun i ↦ Relax.core (x i)) d.fst d.snd
  have left := Binary.map seed (arg.snd.snd.snd.pair masks.fst) fun _ d ↦
    profitCode (w := w) (A := fun i ↦ Relax.ones (x i)) d.fst d.snd
  have right := small (seed.pair (arg.snd.fst.pair (masks.snd.pair inner)))
    (fun i ↦ Pack.mono (pack i) (facts i).core_sub) (fun i ↦ (facts i).supported)
  refine Binary.map seed (left.pair right) fun _ p ↦ ?_
  exact (p.fst.addQ p.snd).congr fun i ↦ by rw [coreAlpha (facts i),Int.cast_add]

private structure Query (r : ℕ) where
  n : ℕ
  G : Graph (Fin n)
  A : Finset (Fin n)
  w : Fin n → ℤ
  pack : Pack G A r

theorem lift (small : OnCore r) : ValueAt r := by
  let src := fun i : Query r ↦ input i.G i.A i.w
  have arg : Binary src src := Binary.arg _ _
  obtain ⟨code,d,e,run⟩ := (extend small (n := Query.n) (G := Query.G) (A := Query.A)
    (w := Query.w) arg Query.pack).finish
  exact ⟨code,d,e,fun {n} G A w pack ↦ run ⟨n,G,A,w,pack⟩⟩

end GroupOptimization.GeneralDeltaIP.Stable.ValueRec
