import GeneralDeltaIP.ClauseGraph.Literals

/-! # A constant number of lookups per adjacency test

The witnesses to a ban are forced by the literals at the two endpoints.
Testing the two reference indices then selects the correct copies.
-/

namespace GroupOptimization.GeneralDeltaIP.Stable.Clause

open GroupSFM.Machine
open scoped Classical

private theorem literal_ref {V : Type} (x y : Literal V) : literal (ref x y) = x := by
  rcases x with ⟨i,_|_⟩ <;> rfl

private theorem adjacency {V : Type} (C : System V) (u v : Point V) :
    (graph C).adj u v ↔
      ((literal u).1 = (literal v).1 ∧ (literal u).2 ≠ (literal v).2) ∨
      (C.ban (literal u) (literal v) ∧ u = ref (literal u) (literal v) ∧
        v = ref (literal v) (literal u)) := by
  change adjacent C u v ↔ _
  unfold adjacent
  apply or_congr
  · cases u <;> cases v <;> simp [link, literal, eq_comm]
  constructor
  · rintro ⟨x,y,h,rfl,rfl⟩
    simpa only [literal_ref, and_self, and_true] using h
  exact fun h ↦ ⟨_,_,h⟩

variable {Ω : Type} {E : Env Ω} {n : Ω → ℕ} {C : ∀ i, System (Fin (n i))}

private theorem refKey {x y : ∀ i, Literal (Fin (n i))}
    (size : SP E (fun i ↦ .idx (n i)))
    (a : SP E (fun i ↦ (Numbering.fin (n i)).node.key (x i)))
    (b : SP E (fun i ↦ (Numbering.fin (n i)).node.key (y i))) :
    SP E (fun i ↦ (points (n i)).key (ref (x i) (y i))) := by
  obtain ⟨j,flag⟩ := WalkLP.nodeParts size a
  have yes := (flag.eqFin (WalkLP.side true)).iff (B := fun i ↦ (x i).2 = true)
    fun _ ↦ Numbering.binary.e.symm.injective.eq_iff
  have left : SP E (fun i ↦ (points (n i)).key (.inl (x i).1)) := j
  have right : SP E (fun i ↦ (points (n i)).key (.inr ((x i).1, y i))) :=
    size.add ((WalkLP.statesCount size).packIndex j b)
  refine (yes.ite left right).congr fun i ↦ ?_
  cases h : (x i).2 <;> simp [ref, h]

theorem cellCode {u v : ∀ i, Point (Fin (n i))}
    (size : SP E (fun i ↦ .idx (n i)))
    (data : SP E (fun i ↦ (Numbering.fin (n i)).node.graph (C i).relation))
    (p : SP E (fun i ↦ (points (n i)).key (u i)))
    (q : SP E (fun i ↦ (points (n i)).key (v i)))
    (a : SP E (fun i ↦ (Numbering.fin (n i)).node.key (literal (u i))))
    (b : SP E (fun i ↦ (Numbering.fin (n i)).node.key (literal (v i)))) :
    SP E (fun i ↦ .bit (decide ((graph (C i)).adj (u i) (v i)))) := by
  obtain ⟨x,xbit⟩ := WalkLP.nodeParts size a
  obtain ⟨y,ybit⟩ := WalkLP.nodeParts size b
  have same := (x.eqFin y).conj (xbit.eqFin ybit).neg
  have ban := (data.get (i := fun i ↦ (Numbering.fin (n i)).node.e.symm (literal (u i))) a).get
    (i := fun i ↦ (Numbering.fin (n i)).node.e.symm (literal (v i))) b
  have left := p.eqFin (refKey size a b)
  have right := q.eqFin (refKey size b a)
  refine (same.disj (ban.conj (left.conj right))).iff fun i ↦ ?_
  rw [adjacency]
  simp [System.relation]

end GroupOptimization.GeneralDeltaIP.Stable.Clause
