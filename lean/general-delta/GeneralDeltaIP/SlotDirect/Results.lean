import GeneralDeltaIP.SlotDirect.Basic

/-! # Moving marks outside a component to a common representative -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.PathSlots

open Finset PathMarks
open scoped Classical

namespace Direction

variable {s m k : ℕ} {g : Fin m → Fin k} {α : Type} {x y : Fin s → Fin m → α}
    {A : Finset (Fin k)} {u v : Fin k} {i L : Fin s}

private theorem move_active {z w : Fin m → α} (h : move g z w) :
    active g w = active g z := by
  ext u
  constructor
  · intro hu
    obtain ⟨a,b,ha,hb,diff⟩ := witness hu
    exact mem_filter.mpr ⟨mem_univ _,a,b,ha,hb,fun eq ↦ diff (h.2.2 a b (ha.trans hb.symm) eq)⟩
  intro hu
  obtain ⟨a,b,ha,hb,diff⟩ := witness hu
  refine mem_filter.mpr ⟨mem_univ _,a,b,ha,hb,?_⟩
  rw [h.2.1 a (by rwa [ha]),h.2.1 b (by rwa [hb])]
  exact diff

private def anchor (g : Fin m → Fin k) (o : Fin m) (C : Set (Fin k)) :=
  if h : ∃ j, g j ∈ C then h.choose else o

private def redirect (g : Fin m → Fin k) (o : Fin m) (C : Set (Fin k)) (j : Fin m) :=
  if g j ∈ C then j else anchor g o C

private theorem adjust (g : Fin m → Fin k) (o : Fin m) (x : Fin s → Fin m → α)
    (ok : compatible univ x) : ∃ y, compatible univ y ∧ directed g y ∧ ∀ i, move g (x i) (y i) := by
  let C := fun i ↦ component g x (active g (x i))
  let y := fun i j ↦ x i (redirect g o (C i) j)
  have moved (i) : move g (x i) (y i) := by
    refine ⟨fun j ↦ ⟨_,rfl⟩,?_,?_⟩
    · intro j live
      have mem : g j ∈ C i := inclusion live
      simp [y,redirect,mem]
    intro j l same eq
    by_cases h : g l ∈ C i <;> simp [y,redirect,same,h,eq]
  have compat : compatible univ y := by
    intro i hi j hj ne
    by_cases eq : C i = C j
    · obtain ⟨p,q,cover⟩ := ok i hi j hj ne
      refine ⟨p,q,fun l ↦ ?_⟩
      simp only [y,eq]
      exact cover _
    refine ⟨x i (anchor g o (C i)),x j (anchor g o (C j)),fun l ↦ ?_⟩
    by_cases h : g l ∈ C i
    · have out : g l ∉ C j := fun e ↦ eq (component_eq h e)
      exact Or.inr (by simp [y,redirect,out])
    exact Or.inl (by simp [y,redirect,h])
  refine ⟨y,compat,?_,moved⟩
  intro A live occursA u out
  have eqC (i) (hi : i ∈ occurs g y A) : C i = component g x A := by
    have eq : active g (y i) = A := (mem_filter.mp hi).2
    rw [move_active (moved i)] at eq
    unfold C
    rw [eq]
  have closedX : closed g x {v | v ∈ A ∨ toward g y A v} := by
    intro L a b ha hb
    rw [← move_active (moved L)] at ha hb
    exact directs compat A L a b ha hb
  have inside (v) (hv : v ∈ component g x A) : v ∈ A ∨ toward g y A v :=
    hv _ closedX (fun _ h ↦ Or.inl h)
  by_cases hu : u ∈ component g x A
  · exact (inside u hu).resolve_left out
  obtain ⟨v,hv⟩ := live
  obtain ⟨L,hL⟩ := occursA
  have liveY : v ∈ active g (y L) := by rw [(mem_filter.mp hL).2]; exact hv
  obtain ⟨j,_,hj,_,_⟩ := witness liveY
  have existsMark : ∃ l, g l ∈ component g x A := ⟨j,by rw [hj]; exact inclusion hv⟩
  let a := anchor g o (component g x A)
  have ha : g a ∈ component g x A := by
    unfold a anchor
    rw [dite_eq_left existsMark]
    exact existsMark.choose_spec
  apply copyToward (a := a) (inside _ ha)
  intro i hi l hl
  change x i (redirect g o (C i) l) = x i (redirect g o (C i) a)
  rw [eqC i hi,redirect,redirect,hl,ite_eq_right hu,ite_eq_left ha]

end Direction

theorem direct : Direct := by
  intro s m k α g x ok
  by_cases h : Nonempty (Fin m)
  · exact Direction.adjust g (Classical.choice h) x ok
  refine ⟨x,ok,?_,fun _ ↦ ⟨fun j ↦ ⟨j,rfl⟩,fun _ _ ↦ rfl,fun _ _ _ eq ↦ eq⟩⟩
  intro A live occ
  obtain ⟨u,hu⟩ := live
  obtain ⟨i,hi⟩ := occ
  rw [← (mem_filter.mp hi).2] at hu
  obtain ⟨j,_⟩ := Direction.witness hu
  exact (h ⟨j⟩).elim

end GroupOptimization.GeneralDeltaIP.PathSlots
