import GeneralDeltaChallenges.FacesStitch

/-! # Restoring a row of physical edges -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Faces

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations WallGraph Rural Angular

variable {E V F I J M : Type} {d m n k h : ℕ}
  {a b : E → V} {H L : Set E} {c d' : E → F} {p : Fin n → V} {q : Fin n → F}

variable {e : Fin (m+1) → E} {v : Fin (m+2) → V}

theorem removed (row : Rural.Strip a b H v e) :
    Disjoint (shed a b H v) (Set.range e) := by
  apply Set.disjoint_left.mpr
  rintro _ hs ⟨i,rfl⟩
  rcases row.across i with ⟨l,r⟩ | ⟨l,r⟩
  · exact hs.2.elim (fun h ↦ h ⟨_,l.symm⟩) (fun h ↦ h ⟨_,r.symm⟩)
  exact hs.2.elim (fun h ↦ h ⟨_,l.symm⟩) (fun h ↦ h ⟨_,r.symm⟩)

theorem build : Build := by
  intro E V F m n a b H p e row c d q
  let f := fun i : Fin (m+1) ↦ some (q (first n i))
  let l (x : E) := if x ∈ Set.range e then none else some (c x)
  let r (x : E) := if x ∈ Set.range e then Function.extend e f (fun _ ↦ none) x else some (d x)
  refine ⟨l,r,fun x hx ↦ ?_,fun i ↦ ?_⟩
  · have := Set.disjoint_left.mp (removed row) hx
    simp only [l,r,ite_eq_right this,and_self]
  simp [l,r,row.inj.extend_apply,f]

theorem reattachOf (positions : Positions) : Reattach := by
  intro E V F m n a b H p e c d q l r row data z s
  obtain ⟨inserted,cover,_⟩ := positions m n
  obtain ⟨old,last⟩ := inserted (fun i ↦ z (e i) + s 0) (Fin.tail s)
  constructor
  · rintro ⟨f,edge,eq⟩
    refine ⟨f ∘ some,?_,?_⟩
    · intro i hi
      have := edge i hi.1
      rwa [(data.old i hi).1,(data.old i hi).2] at this
    funext j
    rcases cover j with ⟨i,rfl⟩ | ⟨i,rfl⟩
    · have root : f none = s 0 := by
        simpa [frame] using congrFun eq 0
      have h := edge _ (row.edges i)
      rw [(data.fresh i).1,(data.fresh i).2,root] at h
      unfold insertBits
      rw [old,← h,add_comm (s 0),add_assoc _ (s 0) (s 0),CharTwo.add_self_eq_zero,add_zero]
      rfl
    unfold insertBits
    rw [last]
    simpa [frame,Fin.tail] using congrFun eq i.succ
  rintro ⟨f,edge,eq⟩
  let g (u : Option F) := Option.elim u (s 0) f
  refine ⟨g,?_,?_⟩
  · intro i hi
    rw [row.cover] at hi
    rcases hi with hi | ⟨i,rfl⟩
    · rw [(data.old _ hi).1,(data.old _ hi).2]
      exact edge _ hi
    rw [(data.fresh i).1,(data.fresh i).2]
    have same := (congrFun eq (first n i)).trans (old i)
    change s 0 + (f ∘ q) (first n i) = _
    rw [same,add_comm,add_assoc,CharTwo.add_self_eq_zero,add_zero]
  funext j
  cases j using Fin.cases with
  | zero => simp [frame,g]
  | succ i =>
    simpa [frame,g,Fin.tail] using (congrFun eq (rest m i)).trans (last i)

end GroupOptimization.GeneralDeltaIP.Faces
