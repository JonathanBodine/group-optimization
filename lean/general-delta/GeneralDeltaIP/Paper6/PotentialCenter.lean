import GeneralDeltaIP.Paper6.PotentialLP

/-! # Computing a proximity center without any bound on input bit sizes -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Paper.S6.Potential

open Finset Matrix Stable Stable.Box
open Stable.Clause (Literal)
open GroupSFM GroupSFM.Machine GroupConstrainedIP
open scoped Classical

open Certificates TrimodularIP.Program
open private GroupOptimization.GeneralDeltaIP.Stable.Box.BoxLP.recover from GeneralDeltaIP.BoxLP.Results

variable {Ω : Type} {E : Env Ω} {n : Ω → ℕ} {w : ∀ i, Fin (n i) → ℤ}
  {C : ∀ i, Stable.Box.System (Fin (n i))}

theorem halfValid {m p : ℕ} {S : Stable.Box.System (Fin m)} {x y : Fin m → ℤ}
    (pos : 0 < p)
    (opt : (∃ z, (BoxLP.model S (full S) (tilt S.k y)).holds z) →
      (BoxLP.model S (full S) (tilt S.k y)).maximizes (fun j ↦ (x j : ℚ)/(p:ℚ)))
    (feas : ∃ v, holds S v) :
    Center S y (fun j ↦ 2 * x j / (p:ℤ)) := by
  obtain ⟨v,hv⟩ := feas
  have ok : region S (full S) (lifted v) := by
    rw [show full S = limits S v ∅ by ext; simp [limits,full]]
    exact relax (lifted_region hv) ∅
  have best := BoxLP.decode _ _ _ _ (opt ⟨_,(BoxLP.feasible _ _ _ _).mpr ok⟩)
  exact centerOf (GroupOptimization.GeneralDeltaIP.Stable.Box.BoxLP.recover (gridDigits S.k y).1 pos best)

theorem center (seed : Act E (fun _ ↦ Seed.seed true)) (arg : Act E (fun i ↦ raw (C i)))
    (cost : Act E (fun i ↦ .integerVector (w i))) :
    ∃ t : ∀ i, Fin (n i) → ℤ,
      Act E (fun i ↦ .integerVector (Stable.Box.floor (t i))) ∧
      ∀ i, (∃ v, holds (C i) v) → Center (C i) (w i) (t i) := by
  let P := fun i ↦ BoxLP.model (C i) (full (C i)) (tilt (C i).k (w i))
  have mat := mapAct seed cost fun _ h ↦ BoxLP.matrixCode (n := n) h.len
  have b := mapAct seed (cost.pair arg) fun _ h ↦ rhsCode (C := C) h.fst.len h.snd
  have v := mapAct seed (arg.fst.pair cost) fun _ h ↦
    tiltLarge (w := w) (k := fun i ↦ (C i).k) h.fst h.snd
  have input : Act E (fun i ↦ (P i).input) := seed.pair (mat.pair (b.pair v))
  obtain ⟨q,a,e,run⟩ := FiniteLP.optionalByDimension 2
  obtain ⟨out,code,reply⟩ := subroutine (q := q) (d := a) (e := e) input
    ((indexBound b.len).add (indexBound v.len)) fun i ↦
    run (P i) (BoxLP.small _ _ _) (BoxLP.noRay _ _ _)
  choose p x pos opt he using reply
  let t := fun i j ↦ 2*x i j/(p i : ℤ)
  have h : Act E (fun i ↦ .integerVector (t i)) := by
    refine computeAct seed (actCongr code he) fun F silent' a ↦ ?_
    have twice : SP F (fun i ↦ .integerVector fun j ↦ 2*x i j) := by
      refine a.snd.len.vector fun _ l j ↦ ?_
      have r := (a.snd.pull l).entry j
      exact (r.addQ r).congr fun _ ↦ by simp [two_mul]
    exact TrimodularIP.Short.Translation.divideCode (d := p) silent' twice a.fst
  refine ⟨t,?_,fun i ↦ halfValid (x := x i) (pos i) (opt i)⟩
  exact computeAct seed h fun D hs v ↦
    TrimodularIP.Short.Translation.divideCode (d := fun _ ↦ 2) hs v ((Run.const D 2).castQ)

end GroupOptimization.GeneralDeltaIP.Paper.S6.Potential
