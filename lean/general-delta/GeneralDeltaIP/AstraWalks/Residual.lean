import GeneralDeltaIP.AstraWalks.CutMarks

/-! # Gluing the switches and excluding cycles after the marked cuts -/

noncomputable section
namespace GroupOptimization.GeneralDeltaIP.AstraWalks.Trails
open GeneralDeltaIP.Flow Finset
open scoped Classical

variable {V I U E : Type} {f : I → Dart V} {g : E → Dart U} {a b q : ℕ}



namespace Search

open Relation
variable {n m w : ℕ} {F : Fin m → Dart (Fin n)}


variable {r : Fin n → ℕ} {k t : ℕ} {i j : Fin n}

theorem glue [DecidableEq U] {S : Finset I} (c : V → U)
    (h : ∀ i ∈ S, c (f i).tail.1 = c (f i).head.1)
    (p : ∀ u, Good f (S.filter fun i ↦ c (f i).tail.1 = u)) : Good f S := by
  choose σ a using fun u ↦ (p u).1
  constructor
  · refine ⟨fun x ↦ σ (c x) x,fun i m ↦ ?_⟩
    simp only [recolor]
    rw [← h i m]
    exact a _ i (mem_filter.mpr ⟨m,rfl⟩)
  let R u := cover f (S.filter fun i ↦ c (f i).tail.1 = u)
  have aux {x y : State V} (g : cover f S x y) :
      R (c x.1) x y ∧ c x.1 = c y.1 := by
    obtain ⟨i,m,e⟩ := g
    refine ⟨⟨i,mem_filter.mpr ⟨m,?_⟩,e⟩,?_⟩ <;>
      rcases tips e with ⟨r,s⟩|⟨r,s⟩ <;> simp [r,s,h i m]
  have keep {x y : State V} (q : ReflTransGen (cover f S) x y) :
      ReflTransGen (R (c x.1)) x y ∧ c x.1 = c y.1 := by
    induction q with
    | refl => exact ⟨.refl,rfl⟩
    | tail _ g ih =>
      obtain ⟨e,d⟩ := aux g
      rw [← ih.2] at e
      exact ⟨ih.1.tail e,ih.2.trans d⟩
  intro x y e g
  have d := (keep g).1
  rw [← (aux e).2] at d
  exact (p _).2 _ _ (aux e).1 d

theorem restrict {S T : Finset I} (p : Good f S) (l : T ⊆ S) : Good f T := by
  obtain ⟨⟨σ,h⟩,g⟩ := p
  have aux {x y} (m : cover f T x y) : cover f S x y := by
    obtain ⟨i,e,d⟩ := m
    exact ⟨i,l e,d⟩
  refine ⟨⟨σ,fun i m ↦ h i (l m)⟩,fun x y e t ↦ g x y (aux e) ?_⟩
  clear e
  induction t with
  | refl => exact .refl
  | tail _ k ih => exact ih.tail (aux k)

def leftOf (F : Fin m → Dart (Fin n)) (r : Fin n → ℕ) (v : Fin n) :=
  marks F r (r v)

theorem leftSame {e : Fin m} (p : e ∈ univ \ dropEdges F (removed F r)) :
    leftOf F r (F e).tail.1 = leftOf F r (F e).head.1 := by
  ext i
  have aux (bad : ¬ Good F (block F r i.val)) :
      r (F e).tail.1 < i.val+1 ↔ r (F e).head.1 < i.val+1 := by
    by_contra ne
    have m : e ∈ cut F r (i.val+1) := mem_filter.mpr ⟨mem_univ _,ne⟩
    refine (mem_sdiff.mp p).2 (dropped.mpr (Or.inl ?_))
    exact mem_biUnion.mpr ⟨i,mem_marks.mpr ⟨i.isLt,bad⟩,mem_union.mpr (Or.inr (incident m).1)⟩
  simp only [leftOf,mem_marks]
  by_cases h : Good F (block F r i.val)
  · simp [h]
  have t := aux h
  simp only [h,not_false_eq_true,and_true]
  omega

theorem survives (l : ∀ v, r v < n) (F : Fin m → Dart (Fin n)) :
    Good F (univ \ dropEdges F (removed F r)) := by
  refine glue (leftOf F r) (fun _ ↦ leftSame) fun C ↦ ?_
  let B := univ.filter fun x ↦ x ∉ removed F r ∧ leftOf F r x = C
  by_cases h : B.Nonempty
  · obtain ⟨v,m,o⟩ := exists_max_image _ r h
    obtain ⟨out,e⟩ := (mem_filter.mp m).2
    have ok : Good F (block F r (r v)) := by
      by_contra bad
      exact out (mem_biUnion.mpr ⟨⟨r v,l v⟩,mem_marks.mpr ⟨l v,bad⟩,
        mem_union.mpr (Or.inl (mem_filter.mpr ⟨mem_univ _,rfl⟩))⟩)
    have aux {x : Fin n} (s : x ∉ removed F r) (a : leftOf F r x = C) :
        band r (marks F r (r v)) (r v) x := by
      refine ⟨o x (mem_filter.mpr ⟨mem_univ _,s,a⟩),fun j u ↦ ?_⟩
      exact (mem_marks.mp ((e.trans a.symm).subset u)).1
    refine restrict ok ?_
    intro i mi
    obtain ⟨p,d⟩ := mem_filter.mp mi
    have t := mt dropped.mpr (mem_sdiff.mp p).2
    exact mem_filter.mpr ⟨mem_univ _,aux (not_or.mp t).1 d,
      aux (not_or.mp t).2 ((leftSame p).symm.trans d)⟩
  have no (i) (p : i ∈ univ \ dropEdges F (removed F r)) (e : leftOf F r (F i).tail.1 = C) :
      False := h ⟨_,mem_filter.mpr ⟨mem_univ _,fun t ↦
        (mem_sdiff.mp p).2 (dropped.mpr (Or.inl t)),e⟩⟩
  refine ⟨⟨fun _ ↦ false,fun i m ↦ (no i (mem_filter.mp m).1 (mem_filter.mp m).2).elim⟩,?_⟩
  rintro x y ⟨i,m,_⟩
  exact (no i (mem_filter.mp m).1 (mem_filter.mp m).2).elim

end Search
end GroupOptimization.GeneralDeltaIP.AstraWalks.Trails

