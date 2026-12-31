import GeneralDeltaChallenges.SignedCore
import GeneralDeltaIP.ReadingBoundsCode.Rows

/-! # Testing a row for signed incidence form

Search the signed literals, in the existing state numbering, for either
a single unit or a pair on distinct columns. The all-zero row is tested
separately, so a matrix with no columns needs no witness.
-/

namespace GroupOptimization.GeneralDeltaIP.Gain.Reading.Core

open GroupSFM.Machine
open Stable.WalkLP (states statesCount atKey nodeParts)
open BoundsCode (unitCode)
open scoped Classical

variable {Ω : Type} {E : Env Ω} {n : Ω → ℕ} {v w : ∀ i, Fin (n i) → ℤ}

private theorem sameCode (a : SP E (fun i ↦ .integerVector (v i)))
    (b : SP E (fun i ↦ .integerVector (w i))) :
    SP E (fun i ↦ .bit (decide (v i = w i))) := by
  refine (a.len.all (R := fun i j ↦ v i j = w i j) ?_).iff fun _ ↦ funext_iff.symm
  intro _ l j
  exact (((a.pull l).entry j).eqQ ((b.pull l).entry j)).iff fun _ ↦ by norm_cast

private theorem sumCode (a : SP E (fun i ↦ .integerVector (v i)))
    (b : SP E (fun i ↦ .integerVector (w i))) :
    SP E (fun i ↦ .integerVector (v i + w i)) := by
  refine a.len.vector fun _ l j ↦ ?_
  exact (((a.pull l).entry j).addQ ((b.pull l).entry j)).congr fun _ ↦ by simp

theorem simpleCode (a : SP E (fun i ↦ .integerVector (v i))) :
    SP E (fun i ↦ .bit (decide (Simple (v i)))) := by
  have zero : SP E (fun i ↦ .integerVector (0 : Fin (n i) → ℤ)) :=
    a.len.vector fun D _ _ ↦ (Run.zeroQ D).congr fun _ ↦ by simp
  let L := fun i ↦ states (n i)
  have len := statesCount a.len
  have one := len.any (R := fun i j ↦ v i = unit ((L i).e j)) ?_
  · have two := len.any (R := fun i j ↦ ∃ k, ((L i).e j).1 ≠ ((L i).e k).1 ∧
        v i = unit ((L i).e j) + unit ((L i).e k)) ?_
    · refine ((sameCode a zero).disj (one.disj two)).iff fun i ↦ ?_
      simp only [Simple, Equiv.exists_congr_left (L i).e, Equiv.apply_symm_apply]
    intro D l j
    have p := atKey (E := D) (fun i ↦ L i.1) j
    have u := unitCode (a.len.pull l) p
    have jp := (nodeParts (a.len.pull l) p).1
    refine (len.pull l).any (R := fun i k ↦ ((L i.1).e i.2).1 ≠ ((L i.1).e k).1 ∧
      v i.1 = unit ((L i.1).e i.2) + unit ((L i.1).e k)) fun F r k ↦ ?_
    have q := atKey (E := F) (fun i ↦ L i.1.1) k
    have size := a.len.pull (r.trans l)
    have kp := (nodeParts size q).1
    have ne := ((jp.pull r).eqFin kp).neg
    exact ne.conj (sameCode (a.pull (r.trans l)) (sumCode (u.pull r) (unitCode size q)))
  intro D l j
  exact sameCode (a.pull l) (unitCode (a.len.pull l) (atKey (E := D) (fun i ↦ L i.1) j))

end GroupOptimization.GeneralDeltaIP.Gain.Reading.Core
