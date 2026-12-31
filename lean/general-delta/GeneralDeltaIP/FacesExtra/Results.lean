import GeneralDeltaIP.FacesExtra.Basic

/-! # Extending a disk witness over a loop or a parallel edge -/

namespace GroupOptimization.GeneralDeltaIP.Faces

open Relations Angular Addition
open scoped Classical

theorem extra : Extra := by
  rintro E V _ n a b p H e out more ⟨F,fin,live,c,d,q,old⟩
  obtain ⟨j,u,pos⟩ := site old.around out more
  let l (i : E) := if i = e ∨ i = j then none else some (c i)
  let r (i : E) := if i = e then some u else some (d i)
  have le : l e = none := by simp [l]
  have re : r e = some u := by simp [r]
  have right (i) (hi : i ∈ H) : r i = some (d i) := by
    have ne : i ≠ e := fun h ↦ out (h ▸ hi)
    simp [r,ne]
  have left (i) (hi : i ∈ H) (ne : i ≠ j) : l i = some (c i) := by
    have diff : i ≠ e := fun h ↦ out (h ▸ hi)
    simp [l,diff,ne]
  have lj : l j = none := by simp [l]
  refine ⟨Option F,inferInstance,inferInstance,l,r,some ∘ q,⟨?_,?_⟩⟩
  · intro z s
    rw [cycle_iff pos out,old.law]
    constructor
    · rintro ⟨f,edge,gap⟩
      let g : Bits (Option F) := fun w ↦ w.elim (z e + f u) f
      refine ⟨g,?_,gap⟩
      rintro i (rfl|hi)
      · rw [le,re]
        change z i + f u + f u = z i
        rw [add_assoc,CharTwo.add_self_eq_zero,add_zero]
      rw [right i hi]
      have h := edge i hi
      by_cases eq : i = j
      · subst i
        rw [lj]
        rw [Pi.add_apply,Pi.single_eq_same,(pos.split hi).1] at h
        change z e + f u + f (d j) = _
        rw [add_assoc,h,add_comm (z j),← add_assoc,CharTwo.add_self_eq_zero,zero_add]
      rw [left i hi eq]
      rw [Pi.add_apply,Pi.single_eq_of_ne eq,add_zero] at h
      exact h
    rintro ⟨g,edge,gap⟩
    refine ⟨g ∘ some,?_,gap⟩
    intro i hi
    have h := edge i (.inr hi)
    rw [right i hi] at h
    by_cases eq : i = j
    · subst i
      have h' := edge e (.inl rfl)
      rw [le,re] at h'
      rw [lj] at h
      rw [Pi.add_apply,Pi.single_eq_same,(pos.split hi).1,← h,← h',
        add_add_add_comm,CharTwo.add_self_eq_zero,zero_add,add_comm]
      rfl
    rw [left i hi eq] at h
    rw [Pi.add_apply,Pi.single_eq_of_ne eq,add_zero]
    exact h
  intro v f flat
  let g : Bits F := f ∘ some
  have equal (touch : incident a b v e) : f none = g u := by
    have h := flat e (.inl rfl) touch
    rw [le,re] at h
    exact h
  have back (i) (hi : i ∈ H) (touch : incident a b v i) : f (l i) = g (c i) := by
    by_cases eq : i = j
    · subst i
      rw [lj,(pos.split hi).1]
      exact equal ((pos.split hi).2 v touch)
    rw [left i hi eq]
    rfl
  have orig (i) (hi : i ∈ H) (touch : incident a b v i) : g (c i) = g (d i) := by
    have h := flat i (.inr hi) touch
    rw [back i hi touch,right i hi] at h
    exact h
  have root : ∃ z, (incident a b v e → g u = z) ∧
      (∀ i ∈ H, incident a b v i → g (c i) = z ∧ g (d i) = z) ∧
      ∀ k, p k = v ∨ p (finRotate n k) = v → g (q k) = z := by
    by_cases touch : incident a b v e
    · exact ⟨g u,fun _ ↦ rfl,pos.base v touch g orig⟩
    obtain ⟨z,h⟩ := old.around v g orig
    exact ⟨z,fun h ↦ (touch h).elim,h⟩
  obtain ⟨z,base,edges,gaps⟩ := root
  refine ⟨z,?_,gaps⟩
  rintro i (rfl|hi) touch
  · rw [le,re]
    exact ⟨(equal touch).trans (base touch),base touch⟩
  rw [back i hi touch,right i hi]
  exact edges i hi touch

end GroupOptimization.GeneralDeltaIP.Faces
