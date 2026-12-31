import GeneralDeltaChallenges.TwoChoice
import GeneralDeltaIP.WalkCode.Arc

/-! # Evaluating the four conflict tables and building the implication graph -/

namespace GroupOptimization.GeneralDeltaIP.TwoChoice

open GroupSFM GroupSFM.Machine Stable
open scoped Classical

variable {Ω : Type} {E : Env Ω} {n : Ω → ℕ}
    {H : ∀ i, Node (Fin (n i)) → Node (Fin (n i)) → Prop}

theorem cellCode {j k : ∀ i, Fin (n i)} {a b : Ω → Bool}
    (data : ∀ u v, SP E (fun i ↦ table (H i) u v))
    (x : SP E (fun i ↦ .idx (j i).val)) (y : SP E (fun i ↦ .idx (k i).val))
    (u : SP E (fun i ↦ .bit (a i))) (v : SP E (fun i ↦ .bit (b i))) :
    SP E (fun i ↦ .bit (decide (H i (j i,a i) (k i,b i)))) := by
  have first : SP E (fun i ↦ .bit (decide (a i = true))) := u.congr fun _ ↦ by simp
  have last : SP E (fun i ↦ .bit (decide (b i = true))) := v.congr fun _ ↦ by simp
  have read (p q : Bool) := ((data p q).get (i := j) x).get (i := k) y
  refine (first.ite (last.ite (read true true) (read true false))
    (last.ite (read false true) (read false false))).congr fun i ↦ ?_
  cases a i <;> cases b i <;> simp

private theorem arrowCode {s t : ∀ i, Node (Fin (n i))}
    (data : ∀ a b, SP E (fun i ↦ table (H i) a b))
    (x : SP E (fun i ↦ (literals (n i)).key (s i)))
    (y : SP E (fun i ↦ (literals (n i)).key (t i))) :
    SP E (fun i ↦ .bit (decide ((s i,t i) ∈ arrows (H i)))) := by
  have size : SP E (fun i ↦ .idx (n i)) := (data false false).len
  obtain ⟨p,u⟩ := WalkLP.nodeParts (u := s) size x
  obtain ⟨q,v⟩ := WalkLP.nodeParts (u := t) size y
  have left : SP E (fun i ↦ .bit (s i).2) := by
    refine (u.eqFin (WalkLP.side true)).congr fun i ↦ ?_
    simp [Numbering.binary.e.symm.injective.eq_iff]
  have right : SP E (fun i ↦ .bit (!(t i).2)) := by
    refine (v.eqFin (WalkLP.side false)).congr fun i ↦ ?_
    simp [Numbering.binary.e.symm.injective.eq_iff]
  refine ((cellCode data p q left right).disj (cellCode data q p right left)).iff fun i ↦ ?_
  rw [arrows,Finset.mem_filter, and_iff_right (Finset.mem_univ _)]
  rfl

theorem arrowsCode : ArrowsCode := by
  intro Ω E n H data
  have size : SP E (fun i ↦ .idx (literals (n i)).n) :=
    WalkLP.statesCount (n := n) (data false false).len
  refine size.vec fun _ l x ↦ (size.pull l).vec fun D r y ↦ ?_
  refine (arrowCode (E := D) (H := fun i ↦ H i.1.1)
    (s := fun i ↦ (literals (n i.1.1)).e i.1.2) (t := fun i ↦ (literals (n i.1.1)).e i.2)
    (fun a b ↦ (data a b).pull (r.trans l)) ?_ ?_).congr
      fun _ ↦ congrArg Value.bit (decide_eq_decide.mpr Iff.rfl)
  · exact (x.pull r).congr fun _ ↦ by simp only [Numbering.key,Equiv.symm_apply_apply]
  exact y.congr fun _ ↦ by simp only [Numbering.key,Equiv.symm_apply_apply]

end GroupOptimization.GeneralDeltaIP.TwoChoice
