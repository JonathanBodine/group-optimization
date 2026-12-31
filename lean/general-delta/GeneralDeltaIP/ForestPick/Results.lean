import GeneralDeltaChallenges.ForestPick
import GeneralDeltaIP.StarMachine.Results

/-! # Selecting and computing common pivot edges -/

namespace GroupOptimization.GeneralDeltaIP.ForestCode

open Finset ForestLift StarCode GroupSFM GroupSFM.Machine
open scoped Classical

theorem pick : Pick := by
  intro N m a z A T P h
  let C (v : live T) := candidates a z A T P v.val
  have nonempty (v : live T) : (C v).Nonempty := by
    obtain ⟨e,he,adj,all⟩ := h.steps v v.property
    exact ⟨e,mem_filter.mpr ⟨mem_univ _,v.property,he,adj,all⟩⟩
  let edge (v : live T) := (C v).min' (nonempty v)
  have chosen (v : live T) : edge v ∈ P ∧ adjacent a z (edge v) v (T.up v) ∧
      ∀ j, onDomain a z A (edge v) j :=
    (mem_filter.mp (show edge v ∈ candidates a z A T P v.val from
      min'_mem _ (nonempty v))).2.2
  let B : ForestLift.Basis T (a ∘ (Subtype.val : P → Fin N)) (z ∘ Subtype.val) :=
    ⟨fun v ↦ ⟨edge v,(chosen v).1⟩,fun v ↦ (chosen v).2.1⟩
  refine ⟨B,?_,fun v ↦ (chosen v).2.2,?_⟩
  · intro v
    change step ∅ (C v) = {edge v}
    rw [step,dite_eq_left (nonempty v)]
    rfl
  intro v hv
  simp [pivots,candidates,hv,step]

variable {Ω : Type} {E : Env Ω} {N m r : Ω → ℕ}
    {H : ∀ i, Matrix (Fin (r i)) (Fin (N i)) ℤ}
    {a z : ∀ i, Fin (N i) → Fin (m i)}
    {A : ∀ i, Fin 4 → Finset (Fin (m i))}

theorem onDomainCode (src : SP E (fun i ↦ pack (H i) (a i) (z i)))
    (masks : ∀ j, SP E (fun i ↦ .mask (A i j))) (j : View) :
    SP E (fun i ↦ .mask {e | onDomain (a i) (z i) (A i) e j}) := by
  refine (domainCode src (masks j.castSucc)).congr fun i ↦ ?_
  congr 1
  ext e
  rw [Set.mem_toFinset,mem_filter,and_iff_right (mem_univ _)]
  rfl

private theorem forall_view (p : View → Prop) :
    (p 0 ∧ p 1 ∧ p 2) ↔ ∀ j, p j := by
  constructor
  · rintro ⟨a,b,c⟩ j
    fin_cases j
    · exact a
    · exact b
    exact c
  exact fun h ↦ ⟨h 0,h 1,h 2⟩

theorem pivotCode : PivotCode := by
  intro Ω E N m r H a z A T P src masks known subset
  refine src.fst.vec fun _ l v ↦ ?_
  have edges := src.snd.snd
  have liveTest := (known.liveMask.pull l).mem v
  have up := (known.up.pull l).get (i := fun i ↦ i.2) v
  refine stepCode (edges.fst.len.pull l).empty ?_
  refine (edges.fst.len.pull l).mask fun _ k e ↦ ?_
  have p := (edges.fst.pull (k.trans l)).get (i := fun i ↦ i.2) e
  have q := (edges.snd.pull (k.trans l)).get (i := fun i ↦ i.2) e
  have forward := (p.eqFin (v.pull k)).conj (q.eqFin (up.pull k))
  have backward := (q.eqFin (v.pull k)).conj (p.eqFin (up.pull k))
  have test := fun j ↦ ((onDomainCode src masks j).pull (k.trans l)).mem e
  have all := (test 0).conj ((test 1).conj (test 2))
  have good := ((subset.pull (k.trans l)).mem e).conj ((forward.disj backward).conj all)
  refine ((liveTest.pull k).conj good).iff fun i ↦ ?_
  simp only [candidates,mem_filter,mem_univ,true_and,Set.mem_toFinset,adjacent,← forall_view]

end GroupOptimization.GeneralDeltaIP.ForestCode
