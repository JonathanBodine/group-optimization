import GeneralDeltaChallenges.PathSlotTable
import GeneralDeltaIP.TwoProgram.Results
import GeneralDeltaIP.BinaryAdvance.Basic

namespace GroupOptimization.GeneralDeltaIP.PathSlots

open GroupSFM GroupSFM.Machine GroupConstrainedIP PathCube BinaryCode PathMarks
open scoped Classical

private theorem found_iff {s r m : ℕ} (Y : Table s r m) (b : Fin s → Bool) :
    found Y b ↔ TwoChoice.avoids (ban Y) b := by
  constructor
  · rintro ⟨good,pair⟩ i j (no | ⟨ne,no⟩)
    · exact no (good i)
    · exact no (pair i (Finset.mem_univ _) j (Finset.mem_univ _) ne)
  intro ok
  exact ⟨fun i ↦ by_contra fun no ↦ ok i i (.inl no),
    fun i _ j _ ne ↦ by_contra fun no ↦ ok i j (.inr ⟨ne,no⟩)⟩

theorem tableCorrect : TableCorrect := by
  intro s r m Y
  simp only [found_iff,chosen]
  exact TwoChoice.correct (ban Y)

private theorem marked {r m : ℕ} (x y : Fin m → Bits r) :
    (m = 0 ∨ ∃ a b, ∀ j, x j = x a ∨ y j = y b) ↔ covers x y := by
  constructor
  · rintro (rfl | ⟨a,b,h⟩)
    · exact ⟨0,0,fun j ↦ Fin.elim0 j⟩
    exact ⟨_,_,h⟩
  rintro ⟨u,v,h⟩
  by_cases zero : m = 0
  · exact Or.inl zero
  have replace (f : Fin m → Bits r) (w : Bits r) : ∃ a, ∀ j, f j = w → f j = f a := by
    by_cases present : ∃ a, f a = w
    · obtain ⟨a,ha⟩ := present
      exact ⟨a,fun _ hj ↦ hj.trans ha.symm⟩
    exact ⟨⟨0,Nat.pos_of_ne_zero zero⟩,fun j hj ↦ (present ⟨j,hj⟩).elim⟩
  obtain ⟨a,ha⟩ := replace x u
  obtain ⟨b,hb⟩ := replace y v
  exact Or.inr ⟨a,b,fun j ↦ (h j).imp (ha j) (hb j)⟩

private theorem equalCode {Ω : Type} {E : Env Ω} {r : Ω → ℕ} {x y : ∀ i, Bits (r i)}
    (a : SP E (fun i ↦ vector (x i))) (b : SP E (fun i ↦ vector (y i))) :
    SP E (fun i ↦ .bit (decide (x i = y i))) := by
  have d := difference a b
  refine (d.len.all (R := fun i j ↦ ¬ (x i - y i) j ≠ 0)
    (fun _ l j ↦ ((d.pull l).get (i := fun i ↦ i.2) j).neg)).iff fun i ↦ ?_
  simp [funext_iff,sub_eq_zero]

theorem coversCode : CoversCode := by
  intro Ω E r m x y a b
  have pair : SP E (fun i ↦ .bit (decide (∃ u v, ∀ j, x i j = x i u ∨ y i j = y i v))) := by
    refine a.len.any fun _ p u ↦ ?_
    have xu := (a.pull p).get (i := fun i ↦ i.2) u
    refine (a.len.pull p).any fun _ q v ↦ ?_
    have yv := (b.pull (q.trans p)).get (i := fun i ↦ i.2) v
    refine (a.len.pull (q.trans p)).all fun _ l j ↦ ?_
    have xj := (a.pull (l.trans (q.trans p))).get (i := fun i ↦ i.2) j
    have yj := (b.pull (l.trans (q.trans p))).get (i := fun i ↦ i.2) j
    exact (equalCode xj (xu.pull (l.trans q))).disj (equalCode yj (yv.pull l))
  exact ((a.len.eq (Run.zero E)).disj pair).iff fun _ ↦ marked _ _

variable {Ω : Type} {E : Env Ω} {s r m : Ω → ℕ} {Y : ∀ i, Table (s i) (r i) (m i)}

private theorem conflicts (data : ∀ b, SP E (fun i ↦ tables (Y i) b)) (a b : Bool) :
    SP E (fun i ↦ TwoChoice.table (ban (Y i)) a b) := by
  refine (data a).len.vec fun _ l j ↦ ?_
  have x := ((data a).pull l).get (i := fun i ↦ i.2) j
  refine ((data b).len.pull l).vec fun _ p k ↦ ?_
  have y := ((data b).pull (p.trans l)).get (i := fun i ↦ i.2) k
  have no := (x.fst.pull p).neg
  have ne := ((j.pull p).eqFin k).neg
  have cover := coversCode (x.snd.pull p) y.snd
  exact (no.disj (ne.conj cover.neg)).iff fun _ ↦ Iff.rfl

private theorem picked (data : ∀ b, SP E (fun i ↦ tables (Y i) b))
    (answer : SP E (fun i ↦ TwoChoice.bits (chosen (Y i)))) :
    SP E (fun i ↦ positions fun j ↦ (Y i j (chosen (Y i) j)).y) := by
  refine answer.len.vec fun _ l j ↦ ?_
  have opt (b) := (((data b).pull l).get (i := fun i ↦ i.2) j).snd
  have bit := (answer.pull l).get (i := fun i ↦ i.2) j
  refine (bit.holds.ite (opt true) (opt false)).congr fun i ↦ ?_
  cases h : chosen (Y i.1) i.2 <;> simp [h]

theorem tableCode : TableCode := by
  intro Ω E s r m Y data
  obtain ⟨answer,existsChoice⟩ := TwoChoice.program (conflicts data)
  have success : SP E (fun i ↦ .bit (decide (found (Y i) (chosen (Y i))))) :=
    existsChoice.iff fun i ↦ (TwoChoice.correct _).trans (found_iff _ _).symm
  have good := (Run.yes E).both (answer.both (picked data answer))
  have bad := (Run.no E).both (Run.no E)
  exact success.ite good bad

end GroupOptimization.GeneralDeltaIP.PathSlots
