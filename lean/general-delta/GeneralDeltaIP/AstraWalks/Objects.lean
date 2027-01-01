import GeneralDeltaIP.AstraWalks.PfSum
import GeneralDeltaIP.AstraWalks.Complement
import GeneralDeltaIP.AstraWalks.ArcFacts

/-! # End signs and terminal nodes -/

noncomputable section
namespace GroupOptimization.GeneralDeltaIP.AstraWalks.Ports
open GeneralDeltaIP.Flow Signs DirectedPaths Finset Relation
open scoped Classical

variable {V I P : Type} {f : I → Dart V} {p : P → State V}
  {x y z : Node I P} {s : State V} {a b : Place V I P}
  {L : List (Node I P)} {W : List (Place V I P)} {i j : P}

open Equality Wick Pairings Matrix
variable {G : Type} [AddCommGroup G] {γ : Node I P → G} {χ : AddChar G ℂ}
variable {e : Transition f p} {S : Finset (Link f p)} {F : Finset P}
  {A : Finset (I ⊕ P)} {u : I ⊕ P}

abbrev pair (f : I → Dart V) (p : P → State V) := nodes (first f p) (second f p)

theorem transPair : pair f p (.inl e) = {e.val.1,e.val.2} := by
  ext; simp [pair,nodes,first,second,leftEnd,rightEnd,dirs,mate_twice]

theorem transMem : x ∈ pair f p (.inl e) ↔ x = e.val.1 ∨ x = e.val.2 := by rw [transPair]; simp

theorem baseMem : x ∈ pair f p (.inr u) ↔ x.1 = u := by
  rcases x with ⟨x,a⟩
  cases a <;> simp [pair,first,second,leftEnd,rightEnd]

theorem endOrLeaf (f : I → Dart V) (p : P → State V) (x : Node I P) :
    (∃ s, spot f p x = some s) ∨ ∃ i, x = leaf i := by
  rcases x with ⟨e|i,b⟩ <;> cases b <;> simp [spot,leaf]

theorem transitionEnd (h : x ∈ pair f p (.inl e)) : ∃ s, spot f p x = some s := by
  obtain ⟨v,a,b⟩ := e.property.2
  rcases transMem.mp h with rfl|rfl
  · exact ⟨_,a⟩
  exact ⟨_,b⟩

theorem spot_unique {s t : State V} (a : spot f p x = some s) (b : spot f p y = some t)
    (h : s.1 = t.1) (ne : s.2 ≠ t.2) : x.1 ≠ y.1 := by
  rcases x with ⟨x,c⟩; rcases y with ⟨y,d⟩
  intro e
  obtain rfl : x = y := e
  cases x with
  | inl i =>
    cases c <;> cases d <;> simp [spot] at a b <;> subst s <;> subst t
    · exact ne rfl
    · exact (f i).diff h.symm
    · exact (f i).diff h
    exact ne rfl
  | inr i =>
    cases c <;> cases d <;> simp [spot] at a b
    subst s; subst t
    exact ne rfl

theorem signs {v : V} {c : Bool} (a : x ∈ pair f p (.inl e))
    (b : spot f p x = some (v,c)) :
    (if c then x = e.val.1 else x = e.val.2) ∧
    spot f p e.val.1 = some (v,true) ∧ spot f p e.val.2 = some (v,false) := by
  obtain ⟨u,l,r⟩ := e.property.2
  rcases transMem.mp a with rfl|rfl
  · rw [l] at b
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj b)
    exact ⟨rfl,l,r⟩
  rw [r] at b
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj b)
  exact ⟨rfl,l,r⟩

variable [Fintype I] [Fintype P]

theorem matched (h : S ∈ links f p F) :
    Perfect (first f p) (second f p) (univ \ F.image leaf) S := in_pm.mp h

theorem active (h : S ∈ links f p F) (a : Sum.inl e ∈ S) (b : x ∈ pair f p (.inl e)) :
    x.1 ∈ select f p S :=
  mem_filter.mpr ⟨mem_univ _,fun c ↦ Sum.inl_ne_inr ((matched h).unique a c b (baseMem.mpr rfl))⟩

theorem paired_end (h : S ∈ links f p F) (a : x.1 ∈ select f p S)
    (b : spot f p x = some s) : ∃ e : Transition f p, Sum.inl e ∈ S ∧ x ∈ pair f p (.inl e) := by
  have m : x ∈ univ \ F.image leaf := by
    refine mem_sdiff.mpr ⟨mem_univ _,?_⟩
    rintro u
    obtain ⟨i,_,rfl⟩ := mem_image.mp u
    simp [leaf,spot] at *
  obtain ⟨e|v,n,t⟩ := (matched h).cover m
  · exact ⟨_,n,t⟩
  exact ((mem_filter.mp a).2 ((baseMem.mp t).symm ▸ n)).elim

theorem leaves (h : S ∈ links f p F) : opened (select f p S) = F := by
  ext i
  simp only [opened,select,mem_filter,mem_univ,true_and]
  have z : leaf i ∈ F.image (leaf (I := I)) ↔ i ∈ F := by simp [leaf]
  constructor
  · intro n
    by_contra u
    obtain ⟨e|v,a,b⟩ := (matched h).cover
      (mem_sdiff.mpr ⟨mem_univ _,mt z.mp u⟩)
    · obtain ⟨s,t⟩ := transitionEnd b
      simp [leaf,spot] at *
    obtain rfl : Sum.inr i = v := baseMem.mp b
    exact n a
  exact fun m a ↦ (mem_sdiff.mp ((matched h).has a (baseMem.mpr
    (show (leaf (I := I) i).1 = _ from rfl)))).2 (z.mpr m)

end GroupOptimization.GeneralDeltaIP.AstraWalks.Ports
