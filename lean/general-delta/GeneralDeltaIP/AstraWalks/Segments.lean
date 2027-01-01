import GeneralDeltaIP.AstraWalks.Extend

/-! # Concatenation and rotation of alternating trails -/

noncomputable section
namespace GroupOptimization.GeneralDeltaIP.AstraWalks.Trails
open GeneralDeltaIP.Flow Finset
open scoped Classical

variable {V I U E : Type} {f : I → Dart V} {g : E → Dart U} {a b q : ℕ}


variable {x y z : State V} {e : Dart V} {X Y : Finset I}

theorem twin (x : State V) : mate (mate x) = x := by simp [mate]

theorem backwards (h : e.Goes x y) : e.Goes (mate y) (mate x) := by
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact .inr ⟨rfl,rfl⟩
  exact .inl ⟨twin _,twin _⟩

theorem opposite (x : State V) : atom (mate x) = -atom x := by
  ext v
  cases x with
  | mk w b => cases b <;> by_cases eq : v = w <;> simp [atom,mate,sgn,eq]

theorem value (h : e.Goes x y) : e.val = atom x - atom y := by
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · rfl
  rw [opposite,opposite,neg_sub_neg,Dart.val]

theorem tips (h : e.Goes x y) :
    (x.1 = e.tail.1 ∧ y.1 = e.head.1) ∨ (x.1 = e.head.1 ∧ y.1 = e.tail.1) := by
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact .inl ⟨rfl,rfl⟩
  exact .inr ⟨rfl,rfl⟩

inductive Segment (f : I → Dart V) : Finset I → State V → State V → Prop
  | empty (x : State V) : Segment f ∅ x x
  | cons {X : Finset I} {x y z : State V} {i : I} (h : (f i).Goes x y) (fresh : i ∉ X) (p : Segment f X y z) :
    Segment f (insert i X) x z

namespace Segment

theorem single {i : I} (h : (f i).Goes x y) : Segment f {i} x y :=
  .cons h (notMem_empty _) (.empty y)

theorem sum (h : Segment f X x y) : (∑ i ∈ X, (f i).val) = atom x - atom y := by
  induction h with
  | empty => simp
  | cons h fresh _ ih => rw [sum_insert fresh,ih,value h]; abel

theorem trans (h : Segment f X x y) (k : Segment f Y y z) (d : Disjoint X Y) :
    Segment f (X ∪ Y) x z := by
  induction h with
  | empty => simpa using k
  | @cons X x y w i a fresh _ ih =>
    obtain ⟨out,dis⟩ := disjoint_insert_left.mp d
    rw [insert_union]
    exact .cons a (by simp [fresh,out]) (ih k dis)

theorem reverse (h : Segment f X x y) : Segment f X (mate y) (mate x) := by
  induction h with
  | empty => exact .empty _
  | @cons X x y w i a fresh _ ih =>
    simpa using ih.trans (single (backwards a)) (by simpa using fresh)

theorem split (h : Segment f X x y) {v : V} (mem : v ∈ vertices f X) :
    ∃ b A B, Segment f A x (v,b) ∧ Segment f B (v,b) y ∧ Disjoint A B ∧ A ∪ B = X := by
  induction h with
  | empty => simp [vertices] at mem
  | @cons X x y w i a fresh p ih =>
    by_cases left : v = x.1
    · subst v
      exact ⟨x.2,∅,_,.empty _,.cons a fresh p,by simp,by simp⟩
    by_cases right : v = y.1
    · subst v
      exact ⟨y.2,{i},X,single a,p,by simpa using fresh,by simp⟩
    have old : v ∈ vertices f X := by
      obtain ⟨j,hj,m⟩ := mem_biUnion.mp mem
      rcases mem_insert.mp hj with rfl | hj
      · rcases tips a with ⟨u,t⟩|⟨u,t⟩ <;> simp [← u,← t,left,right] at m
      exact mem_biUnion.mpr ⟨j,hj,m⟩
    obtain ⟨b,A,B,l,r,d,rfl⟩ := ih old
    simp only [mem_union,not_or] at fresh
    exact ⟨b,insert i A,B,.cons a fresh.1 l,r,disjoint_insert_left.mpr ⟨fresh.2,d⟩,insert_union ..⟩

theorem restart (h : Segment f X x x) (m : y.1 ∈ vertices f X) : Segment f X y y := by
  obtain ⟨b,A,B,l,r,d,eq⟩ := h.split m
  have u := r.trans l d.symm
  rw [union_comm,eq] at u
  rcases y with ⟨v,c⟩
  cases c <;> cases b <;> first | exact u | exact u.reverse

end Segment
end GroupOptimization.GeneralDeltaIP.AstraWalks.Trails
