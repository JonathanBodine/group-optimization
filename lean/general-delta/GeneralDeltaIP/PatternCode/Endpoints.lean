import GeneralDeltaIP.WalkPattern.Results
import GeneralDeltaIP.WalkCode.Arc
import GeneralDeltaIP.ReachCode.Results

/-! # Enumerating parity arcs in a numbered table -/

namespace GroupOptimization.GeneralDeltaIP.Stable.PatternCode

open Finset GroupSFM.Machine WalkLP
open scoped Classical

variable {Ω : Type} {E : Env Ω} {n : Ω → ℕ}
    {D H : ∀ i, Finset (Node (Fin (n i)) × Node (Fin (n i)))}
    {u v : ∀ i, Node (Fin (n i))}

theorem vertexCount (data : SP E (fun i ↦ (states (n i)).edges (D i))) :
    SP E (fun i ↦ .idx (n i)) := by
  have size : SP E (fun i ↦ .idx (n i * 2)) := data.len
  let R := fun i (j : Fin (n i * 2 + 1)) ↦ j.val * 2 = n i * 2
  have ex (i) : ∃ j, R i j := ⟨⟨n i, by omega⟩, rfl⟩
  refine ((size.add (Run.const E 1)).selectIndex (R := R) ex ?_).congr fun i ↦ ?_
  · exact fun F l j ↦ (j.mul (Run.const F 2)).eq (size.pull l)
  · have h := pick_spec (ex i)
    exact congrArg Value.idx (Nat.eq_of_mul_eq_mul_right (by decide : 0 < 2) h)

theorem readEdge (data : SP E (fun i ↦ (states (n i)).edges (D i)))
    (p : SP E (fun i ↦ (states (n i)).key (u i)))
    (q : SP E (fun i ↦ (states (n i)).key (v i))) :
    SP E (fun i ↦ .bit (decide ((u i, v i) ∈ D i))) := by
  have row := data.get (i := fun i ↦ (states (n i)).e.symm (u i)) p
  refine (row.get (i := fun i ↦ (states (n i)).e.symm (v i)) q).congr fun i ↦ ?_
  simp only [Equiv.apply_symm_apply]

theorem someArc (data : SP E (fun i ↦ (states (n i)).edges (D i)))
    (Q : ∀ i, Node (Fin (n i)) → Node (Fin (n i)) → Prop) [∀ i u, DecidablePred (Q i u)]
    (test : ∀ {Ξ : Type} {F : Env Ξ} {π : Ξ → Ω}
      {a b : ∀ i, Node (Fin (n (π i)))}, Lift F E π →
      SP F (fun i ↦ (states (n (π i))).key (a i)) →
      SP F (fun i ↦ (states (n (π i))).key (b i)) →
      SP F (fun i ↦ .bit (decide (Q (π i) (a i) (b i))))) :
    SP E (fun i ↦ .bit (decide (∃ a b, (a,b) ∈ D i ∧ Q i a b))) := by
  let L := fun i ↦ states (n i)
  let P := fun i (a b : Fin (L i).n) ↦
    ((L i).e a, (L i).e b) ∈ D i ∧ Q i ((L i).e a) ((L i).e b)
  have size : SP E (fun i ↦ .idx (L i).n) := data.len
  refine (size.any (R := fun i a ↦ ∃ b, P i a b) ?_).iff fun i ↦ ?_
  · intro _ l p
    refine (size.pull l).any (R := fun i b ↦ P i.1 i.2 b) fun F r q ↦ ?_
    have a : SP F (fun i ↦ (L i.1.1).key ((L i.1.1).e i.1.2)) :=
      (p.pull r).congr fun _ ↦ by simp [Numbering.key]
    have b : SP F (fun i ↦ (L i.1.1).key ((L i.1.1).e i.2)) :=
      q.congr fun _ ↦ by simp [Numbering.key]
    exact (readEdge (data.pull (r.trans l)) a b).conj (test (r.trans l) a b)
  · constructor
    · rintro ⟨a,b,h⟩
      exact ⟨_,_,h⟩
    · rintro ⟨a,b,h⟩
      obtain ⟨x,rfl⟩ := (L i).e.surjective a
      obtain ⟨y,rfl⟩ := (L i).e.surjective b
      exact ⟨x,y,h⟩

end GroupOptimization.GeneralDeltaIP.Stable.PatternCode
