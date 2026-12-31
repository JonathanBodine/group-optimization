import GeneralDeltaIP.Complement.Selection
import TrimodularIP.SearchCode.Binary

/-! # Computing complementary rows

Use the greedy Gram determinant scan on the stacked matrix. Read the
second part of its mask in order and copy exactly those rows of the
second input. No column count or rank is needed as a separate input.
-/

namespace GroupOptimization.GeneralDeltaIP.Gain

open Matrix GroupSFM GroupSFM.Machine TrimodularIP.Margin

variable {Ω : Type} {src : Ω → Value} {p q n : Ω → ℕ}
  {H : ∀ i, Matrix (Fin (p i)) (Fin (n i)) ℤ}
  {K : ∀ i, Matrix (Fin (q i)) (Fin (n i)) ℤ}

namespace Complement

variable {E : Env Ω}

theorem concat (first : SP E (fun i ↦ .integerMatrix (H i)))
    (second : SP E (fun i ↦ .integerMatrix (K i))) :
    SP E (fun i ↦ .integerMatrix (stack (H i) (K i))) :=
  Run.concat (U := fun i ↦ Fin (n i) → ℤ) (encode := fun _ ↦ Value.integerVector)
    (x := fun i ↦ (H i).row) (y := fun i ↦ (K i).row) first second

theorem select (first : SP E (fun i ↦ .integerMatrix (H i)))
    (second : SP E (fun i ↦ .integerMatrix (K i))) :
    SP E (fun i ↦ .integerMatrix (extra (H i) (K i))) := by
  have data : SP E (fun i ↦ .mat (overQ (stack (H i) (K i)))) := concat first second
  have init : SP E (fun i ↦ .mask (initial (p i) (q i))) := by
    refine data.len.mask fun _ l j ↦ ?_
    exact (j.lt (first.len.pull l)).iff fun _ ↦ by simp [initial]
  have result := data.greedyScan data.len.finRange init
  have rows : SP E (fun i ↦ .mask (added (retained (H i) (K i)))) := by
    refine second.len.mask fun _ l j ↦ ?_
    have pos := (first.len.pull l).add j
    exact ((result.pull l).mem (i := fun i ↦ i.2.natAdd (p i.1)) pos).iff
      fun _ ↦ ⟨fun h ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩,
        fun h ↦ (Finset.mem_filter.mp h).2⟩
  have source : SP E (fun i ↦ .mat (overQ (K i))) := second
  exact source.pickRows (rows.orderedIndices (r := fun i ↦ (added (retained (H i) (K i))).card)
    fun _ ↦ rfl)

end Complement

theorem stackCode (seed : Binary src (fun _ ↦ Seed.seed true))
    (first : Binary src (fun i ↦ .integerMatrix (H i)))
    (second : Binary src (fun i ↦ .integerMatrix (K i))) :
    Binary src (fun i ↦ .integerMatrix (stack (H i) (K i))) :=
  Binary.map seed (first.pair second) fun _ a ↦ Complement.concat a.fst a.snd

theorem complementCode (seed : Binary src (fun _ ↦ Seed.seed true))
    (first : Binary src (fun i ↦ .integerMatrix (H i)))
    (second : Binary src (fun i ↦ .integerMatrix (K i)))
    (h : ∀ i, LinearIndependent ℚ (overQ (H i)).row) :
    ∃ (r : Ω → ℕ) (P : ∀ i, Matrix (Fin (r i)) (Fin (n i)) ℤ),
      Binary src (fun i ↦ .integerMatrix (P i)) ∧ ∀ i, Additional (H i) (K i) (P i) := by
  refine ⟨_,fun i ↦ Complement.extra (H i) (K i),?_,fun i ↦ Complement.correct _ _ (h i)⟩
  exact Binary.map seed (first.pair second) fun _ a ↦ Complement.select a.fst a.snd

end GroupOptimization.GeneralDeltaIP.Gain
