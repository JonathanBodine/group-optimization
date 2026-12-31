import GeneralDeltaIP.PatternCode.Endpoints

/-! # Computing the bit transitions for each pair of physical sites -/

namespace GroupOptimization.GeneralDeltaIP.Stable.PatternCode

open Finset GroupSFM.Machine WalkLP
open scoped Classical

variable {Ω : Type} {E : Env Ω} {n : Ω → ℕ}
    {D H : ∀ i, Finset (Node (Fin (n i)) × Node (Fin (n i)))}
    {u v : ∀ i, Node (Fin (n i))}

private theorem update {a b : ∀ i, Node (Fin (n i))}
    (holes : SP E (fun i ↦ (states (n i)).edges (H i)))
    (p : SP E (fun i ↦ (states (n i)).key (a i)))
    (q : SP E (fun i ↦ (states (n i)).key (b i)))
    (s : SP E (fun i ↦ Numbering.binary.key (u i).2))
    (t : SP E (fun i ↦ Numbering.binary.key (v i).2)) :
    SP E (fun i ↦ .bit (decide ((v i).2 =
      if (a i,b i) ∈ H i then false else !(u i).2))) := by
  have hit := readEdge holes p q
  have reset := (t.eqFin (side false)).iff (B := fun i ↦ (v i).2 = false)
    fun _ ↦ Numbering.binary.e.symm.injective.eq_iff
  have flip := (t.eqFin s).neg.iff (B := fun i ↦ (v i).2 ≠ (u i).2)
    fun _ ↦ not_congr Numbering.binary.e.symm.injective.eq_iff
  refine (hit.ite reset flip).congr fun i ↦ ?_
  by_cases mem : (a i,b i) ∈ H i <;>
    cases (u i).2 <;> cases (v i).2 <;> simp [mem]

private theorem stepCode (data : SP E (fun i ↦ (states (n i)).edges (D i)))
    (holes : SP E (fun i ↦ (states (n i)).edges (H i)))
    (p : SP E (fun i ↦ (states (n i)).key (u i)))
    (q : SP E (fun i ↦ (states (n i)).key (v i))) :
    SP E (fun i ↦ .bit (decide ((u i,v i) ∈ transitions (D i) (H i)))) := by
  have size := vertexCount data
  obtain ⟨x,s⟩ := nodeParts size p
  obtain ⟨y,t⟩ := nodeParts size q
  let Q := fun i (a b : Node (Fin (n i))) ↦ a.1 = (u i).1 ∧ b.1 = (v i).1 ∧
    (v i).2 = if (a,b) ∈ H i then false else !(u i).2
  refine (someArc data Q ?_).iff fun i ↦ ?_
  · intro Ξ F π a b l ha hb
    have left := (nodeParts (size.pull l) ha).1.eqFin (x.pull l)
    have right := (nodeParts (size.pull l) hb).1.eqFin (y.pull l)
    have step := update (u := fun i ↦ u (π i)) (v := fun i ↦ v (π i))
      (holes.pull l) ha hb (s.pull l) (t.pull l)
    exact left.conj (right.conj step)
  · rw [mem_transitions]
    refine exists_congr fun a ↦ exists_congr fun b ↦ ?_
    by_cases h : (a,b) ∈ H i <;> simp [Q,h]

theorem transitionsCode (data : SP E (fun i ↦ (states (n i)).edges (D i)))
    (holes : SP E (fun i ↦ (states (n i)).edges (H i))) :
    SP E (fun i ↦ (states (n i)).edges (transitions (D i) (H i))) := by
  let L := fun i ↦ states (n i)
  have size : SP E (fun i ↦ .idx (L i).n) := data.len
  refine size.vec fun _ l p ↦ (size.pull l).vec fun F r q ↦ ?_
  have a : SP F (fun i ↦ (L i.1.1).key ((L i.1.1).e i.1.2)) :=
    (p.pull r).congr fun _ ↦ by simp [Numbering.key]
  have b : SP F (fun i ↦ (L i.1.1).key ((L i.1.1).e i.2)) :=
    q.congr fun _ ↦ by simp [Numbering.key]
  refine (stepCode (data.pull (r.trans l)) (holes.pull (r.trans l)) a b).congr fun i ↦ ?_
  apply congrArg Value.bit
  apply congrArg (@decide _)
  exact Subsingleton.elim _ _

end GroupOptimization.GeneralDeltaIP.Stable.PatternCode
