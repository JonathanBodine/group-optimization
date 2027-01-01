import GeneralDeltaIP.AstraWalks.Rectangle
import GeneralDeltaIP.AstraRegular.Ramsey

/-! # The seventeen colors of a pair of witnesses -/

noncomputable section
namespace GroupOptimization.GeneralDeltaIP.AstraWalks.Trails
open GeneralDeltaIP.Flow Finset
open scoped Classical

variable {V I U E : Type} {f : I → Dart V} {g : E → Dart U} {a b q : ℕ}


namespace Tour

abbrev Color := Option (Bool × Bool × Bool × Bool)

variable {S : Finset I} {T : Tour f S} {J : Type}

def Tint (T : Tour f S) (A B : Bool → Finset ℕ) : Color → Prop
  | none => ∀ i ∈ A false ∪ A true, ∀ j ∈ B false ∪ B true, (T.x i).1 ≠ (T.x j).1
  | some (u,v,b,r) =>
    (if b then Before (A u) (B v) else Before (B v) (A u)) ∧ T.Touch r (A u) (B v)

theorem part (A : Bool → Finset ℕ) (b : Bool) : A b ⊆ A false ∪ A true := by
  cases b
  · exact subset_union_left
  exact subset_union_right

private theorem parts {A : Bool → Finset ℕ} {i : ℕ} (h : i ∈ A false ∪ A true) :
    ∃ b, i ∈ A b :=
  (mem_union.mp h).elim (fun x ↦ ⟨false,x⟩) (fun x ↦ ⟨true,x⟩)

private theorem chooseColor {A B : Bool → Finset ℕ} (T : Tour f S)
    (d : Disjoint (A false ∪ A true) (B false ∪ B true))
    (a : ∀ b, Interval (A b)) (b : ∀ k, Interval (B k)) : ∃ c, T.Tint A B c := by
  by_cases h : T.Tint A B none
  · exact ⟨none,h⟩
  simp only [Tint] at h
  push Not at h
  obtain ⟨i,hi,j,hj,eq⟩ := h
  obtain ⟨u,x⟩ := parts hi
  obtain ⟨v,y⟩ := parts hj
  have same : ∃ r, T.x i = orient r (T.x j) := by
    by_cases e : (T.x i).2 = (T.x j).2
    · exact ⟨false,Prod.ext eq e⟩
    refine ⟨true,Prod.ext eq ?_⟩
    change (T.x i).2 = !(T.x j).2
    cases h₁ : (T.x i).2 <;> cases h₂ : (T.x j).2 <;> simp_all
  obtain ⟨r,hr⟩ := same
  have contact : T.Touch r (A u) (B v) := ⟨i,x,j,y,hr⟩
  have dis := d.mono (part A u) (part B v)
  rcases lt_or_gt_of_ne (show i ≠ j from fun e ↦ disjoint_left.mp d (e ▸ hi) hj) with l|l
  · exact ⟨some (u,v,true,r),(a u).order (b v) dis x y l,contact⟩
  exact ⟨some (u,v,false,r),(b v).order (a u) dis.symm y x l,contact⟩

theorem homogeneous [Fintype J] {m : ℕ} (big : 18^(17*m+1) ≤ Fintype.card J)
    (T : Tour f S) (P : J → Bool → Finset ℕ)
    (int : ∀ j b, Interval (P j b))
    (d : Pairwise fun i j ↦ Disjoint (P i false ∪ P i true) (P j false ∪ P j true)) :
    ∃ (p : Fin (m+1) ↪ J) (c : Color), ∀ i j, i < j → T.Tint (P (p i)) (P (p j)) c := by
  have ex (i j : J) : ∃ c, i ≠ j → T.Tint (P i) (P j) c := by
    by_cases h : i ≠ j
    · obtain ⟨c,hc⟩ := chooseColor T (d h) (int i) (int j)
      exact ⟨c,fun _ ↦ hc⟩
    exact ⟨none,fun ne ↦ (h ne).elim⟩
  choose color ok using ex
  let e := (Fintype.equivFin J).symm
  let f (i j : ℕ) := if h : i < Fintype.card J ∧ j < Fintype.card J
    then color (e ⟨i,h.1⟩) (e ⟨j,h.2⟩) else none
  obtain ⟨q,mq,c,h⟩ := Astra.Regular.Pack.ramsey (q := 17) (m := m) (C := Color)
    (by simp [Color]) f (range (Fintype.card J)) (by simpa using big)
  let p (i) := e ⟨q i,mem_range.mp (mq i)⟩
  have inj : Function.Injective p := fun _ _ he ↦ q.injective (congrArg Fin.val (e.injective he))
  refine ⟨⟨p,inj⟩,c,fun i j lt ↦ ?_⟩
  have u := h i j lt
  rw [show f (q i) (q j) = color (p i) (p j) from dite_eq_left ⟨mem_range.mp (mq i),mem_range.mp (mq j)⟩] at u
  rw [← u]
  exact ok _ _ (inj.ne lt.ne)

end Tour
end GroupOptimization.GeneralDeltaIP.AstraWalks.Trails
