import GeneralDeltaIP.AstraDisk.Leaves

/-! # The unique step in a specified axial direction -/

set_option autoImplicit false
noncomputable section
namespace GroupOptimization.GeneralDeltaIP.Astra.Disk

open Set Function Filter Topology Metric Grid
open scoped Classical

namespace Clusters

variable {n c v e : ℕ} {M : Marking c v e} {a b : Fin e → Fin v}
    {S : Fin v → Set XY} {o : Directions e} {r h : ℝ} {x y z : XY}
    {p q : Vertex n} {A B : Set XY} {i : Bool × Bool}

open Interior (left right)

def core (p : Vertex n) := ∀ i, 0 < coord i p ∧ coord i p < n

def step (i : Bool × Bool) (p q : Vertex n) :=
  coord (!i.1) p = coord (!i.1) q ∧
    (if i.2 then coord i.1 p = coord i.1 q + 1 else coord i.1 q = coord i.1 p + 1)

lemma advance (i : Bool × Bool) (k : core p) : ∃ q, step i p q ∧ bridge {q} {p} := by
  rcases p with ⟨⟨x,l⟩,⟨y,m⟩⟩
  have a : 0 < x ∧ x < n := k false
  have b : 0 < y ∧ y < n := k true
  rcases i with ⟨_|_,_|_⟩
  · let e : Edge n := .inl (⟨x,a.2⟩,⟨y,m⟩)
    exact ⟨right e,⟨rfl,rfl⟩,e,.inr ⟨rfl,rfl⟩⟩
  · let e : Edge n := .inl (⟨x-1,by omega⟩,⟨y,m⟩)
    refine ⟨left e,⟨rfl,?_⟩,e,.inl ⟨rfl,?_⟩⟩
    · exact (Nat.sub_add_cancel a.1).symm
    exact Prod.ext (Fin.ext (Nat.sub_add_cancel a.1)) rfl
  · let e : Edge n := .inr (⟨x,l⟩,⟨y,b.2⟩)
    exact ⟨right e,⟨rfl,rfl⟩,e,.inr ⟨rfl,rfl⟩⟩
  let e : Edge n := .inr (⟨x,l⟩,⟨y-1,by omega⟩)
  refine ⟨left e,⟨rfl,?_⟩,e,.inl ⟨rfl,?_⟩⟩
  · exact (Nat.sub_add_cancel b.1).symm
  exact Prod.ext rfl (Fin.ext (Nat.sub_add_cancel b.1))

lemma step.less (s : step i p q) :
    if i.2 then coord i.1 q < coord i.1 p else coord i.1 p < coord i.1 q := by
  have e := s.2
  by_cases l : i.2 = true <;> simp [l] at e ⊢ <;> omega

lemma step.move (s : step i p q) : view r h q = view r h p + h • delta i := by
  rcases i with ⟨_|_,_|_⟩ <;> simp [step,coord] at s <;>
    simp [view,delta,s.1,s.2,Prod.ext_iff] <;> ring

lemma step.unique {u : Vertex n} (s : step i p u) (t : step i p q) : u = q := by
  have e : coord i.1 u = coord i.1 q := by
    have a := s.2
    have b := t.2
    by_cases l : i.2 = true <;> simp [l] at a b ⊢ <;> omega
  have d := s.1.symm.trans t.1
  apply coord_ext
  intro j
  by_cases k : j = i.1
  · exact k.symm ▸ e
  rw [show j = !i.1 from by cases j <;> cases eq : i.1 <;> simp_all]
  exact d

end Clusters

end GroupOptimization.GeneralDeltaIP.Astra.Disk
