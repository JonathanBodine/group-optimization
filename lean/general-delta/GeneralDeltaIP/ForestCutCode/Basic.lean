import GeneralDeltaChallenges.ForestTable
import GeneralDeltaIP.StarMachine.Results

/-! # Testing disagreement and recognizing extremal vertices in a mask -/

namespace GroupOptimization.GeneralDeltaIP.ForestCode

open ForestLift StarCode GroupSFM GroupSFM.Machine
open scoped Classical

variable {Ω : Type} {E : Env Ω} {N m : Ω → ℕ}
    {T : ∀ i, ForestLift.Tree (Fin (m i))} {D : ∀ i, Table (N i) (m i)}
    {t : ∀ i, Fin (m i)} {e : ∀ i, Fin (N i)}

theorem anyView (R : Ω → View → Prop) [∀ i, DecidablePred (R i)]
    (code : ∀ j, SP E (fun i ↦ .bit (decide (R i j)))) :
    SP E (fun i ↦ .bit (decide (∃ j, R i j))) := by
  refine ((code 0).disj ((code 1).disj (code 2))).iff fun i ↦ ?_
  constructor
  · rintro (h|h|h)
    · exact ⟨0,h⟩
    · exact ⟨1,h⟩
    exact ⟨2,h⟩
  rintro ⟨j,h⟩
  fin_cases j
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  exact Or.inr (Or.inr h)

theorem allView (R : Ω → View → Prop) [∀ i, DecidablePred (R i)]
    (code : ∀ j, SP E (fun i ↦ .bit (decide (R i j)))) :
    SP E (fun i ↦ .bit (decide (∀ j, R i j))) :=
  (anyView (fun i j ↦ ¬ R i j) (fun j ↦ (code j).neg)).neg.iff fun _ ↦ by simp

theorem givenMem (data : Given E D) (edge : SP E (fun i ↦ .idx (e i).val)) (j : View) :
    SP E (fun i ↦ .bit (decide ((D i).R (e i) j))) :=
  ((data.dom j).mem edge).iff fun i ↦ by simp

theorem oppositeCode (data : Given E D) (edge : SP E (fun i ↦ .idx (e i).val)) :
    SP E (fun i ↦ .bit (decide (ForestLift.opposite ((D i).R (e i))
      ((D i).x (e i)) ((D i).y (e i))))) := by
  have dom := allView (fun i ↦ (D i).R (e i)) (givenMem data edge)
  have neg := allView (E := E) (fun i j ↦ (D i).y (e i) j = -(D i).x (e i) j)
    fun j ↦ ((data.y j).entry edge).eqQ ((data.x j).entry edge).negQ
  exact (dom.conj neg).iff fun _ ↦ Iff.rfl

theorem disagreeCode (data : Given E D) (edge : SP E (fun i ↦ .idx (e i).val))
    (b : Ω → View → ℚ) (bits : ∀ j, SP E (fun i ↦ .rat (b i j))) :
    SP E (fun i ↦ .mask (disagree (D i).r (b i) ((D i).R (e i))).toFinset) := by
  refine (data.r 0).len.mask fun F l v ↦ ?_
  have hit (j) := (givenMem data edge j).pull l
  have term (j) := (((data.r j).pull l).entry v).mulQ ((bits j).pull l)
  let d (i : Steps m) (j : View) := (D i.1).r j i.2 * b i.1 j
  let seen (i : Steps m) (j : View) := (D i.1).R (e i.1) j
  refine (anyView (fun i j ↦ seen i j ∧ ∃ k, seen i k ∧ d i j ≠ d i k) ?_).iff
    fun i ↦ by rw [Set.mem_toFinset]; rfl
  intro j
  have other := anyView (E := F) (fun i k ↦ seen i k ∧ d i j ≠ d i k)
    fun k ↦ ((hit k).conj ((term j).eqQ (term k)).neg).iff fun _ ↦ Iff.rfl
  exact ((hit j).conj other).iff fun _ ↦ Iff.rfl

theorem limitsCode (forest : Known E T) (S : ∀ i, Set (Fin (m i)))
    (mask : SP E (fun i ↦ .mask (S i).toFinset)) (key : SP E (fun i ↦ .idx (t i).val)) :
    SP E (fun i ↦ .bit (decide (limits (T i) (S i) (t i)))) := by
  have height := forest.ht.get (i := t) key
  have high := mask.len.all (R := fun i v ↦ v ∈ S i → (T i).ht v ≤ (T i).ht (t i))
    fun _ l v ↦ (((mask.pull l).mem v).imp
      (((forest.ht.pull l).get (i := fun i ↦ i.2) v).le (height.pull l))).iff
      fun _ ↦ by rw [Set.mem_toFinset]
  have low := mask.len.any (R := fun i v ↦ v ∈ S i ∧ (T i).up v = t i ∧
    ∀ w ∈ S i, (T i).ht v ≤ (T i).ht w) ?_
  · exact (((mask.mem key).conj high).disj low).iff fun i ↦ by rw [Set.mem_toFinset]; rfl
  intro _ l v
  have up := ((forest.up.pull l).get (i := fun i ↦ i.2) v).eqFin (key.pull l)
  have h := (forest.ht.pull l).get (i := fun i ↦ i.2) v
  have least := (mask.len.pull l).all (R := fun (i : Steps m) w ↦
      w ∈ S i.1 → (T i.1).ht i.2 ≤ (T i.1).ht w) ?_
  · exact (((mask.pull l).mem v).conj (up.conj least)).iff fun i ↦ by rw [Set.mem_toFinset]
  intro _ k w
  have wht := (forest.ht.pull (k.trans l)).get (i := fun i ↦ i.2) w
  exact (((mask.pull (k.trans l)).mem w).imp ((h.pull k).le wht)).iff
    fun _ ↦ by rw [Set.mem_toFinset]

end GroupOptimization.GeneralDeltaIP.ForestCode
