import GeneralDeltaIP.Paper3.SparseSelect

/-!
# Independent switches at the two ends of every reading
-/

noncomputable section

set_option autoImplicit false

namespace GroupOptimization.GeneralDeltaIP.Paper.S3

namespace Sparse

open Binary Function Matrix Replication
open Module (finrank)
open scoped Classical

variable {K E V I J W M F R : Type} [Field K] {m n p q k c r t s L h : ℕ}
variable {U X : Code K E} {Y : Code K I} {Z : Code K J} {C : Finset K}

open Finset
variable {a b z : E → V} {A : I → V → K} {q' : V → W} {T X' Y' : Set V}

open Switch (Rect Axis both branch Ends)


theorem exchange [Fintype V] [Fintype R] (a z : E → V) (A : I → Word K V)
    (x : R × Bool → V) (g : R → J) (inj : Injective x)
    (mov : Switch.Movable a z x (g ∘ Prod.fst)) :
    ∃ B : I → Word K J, ∀ b : R → Bool, ∃ t, Switch.Star a z t ∧
      ∀ i j, grouped A t i j = B i j +
        ∑ h, if g h = j then (if b h then A i (x (h,false)) - A i (x (h,true)) else 0)
          else 0 := by
  obtain ⟨base,move⟩ := mov
  obtain ⟨ref,_,fixed,initial⟩ := move Prod.snd
  refine ⟨grouped A ref,fun b ↦ ?_⟩
  let pick : R × Bool → Bool := fun p ↦ if b p.1 then !p.2 else p.2
  obtain ⟨t,star,same,chosen⟩ := move pick
  refine ⟨t,star,fun i j ↦ ?_⟩
  let changeAt (v : V) :=
    (if t v = some j then A i v else 0) - (if ref v = some j then A i v else 0)
  have restrict : (∑ p, changeAt (x p)) = grouped A t i j - grouped A ref i j := by
    rw [grouped,grouped,← sum_sub_distrib]
    refine Fintype.sum_of_injective x inj _ _ ?_ (fun _ ↦ rfl)
    intro v off
    rw [same v off,fixed v off,sub_self]
  rw [add_comm,← sub_eq_iff_eq_add,← restrict,Fintype.sum_prod_type]
  apply sum_congr rfl
  intro h _
  cases bit : b h <;>
    by_cases branch : g h = j <;>
      simp [changeAt,chosen,initial,pick,bit,branch]


abbrev Table (K : Type) (p q : ℕ) := Bool → Rect p q → Word K (Axis p q)

def choice (D : Table K p q) (b c : Rect p q → Bool) (i : Rect p q) : Word K (Axis p q) :=
  Sum.elim (fun j ↦ D (b i) i (.inl j)) (fun j ↦ D (c i) i (.inr j))

def Freely (U : Code K E) (p q : ℕ) :=
  ∃ D : Table K p q,
    (∀ i j, D true i (.inl j) ≠ D false i (.inl j) ↔ i.1 = j) ∧
    (∀ i j, D true i (.inr j) ≠ D false i (.inr j) ↔ i.2 = j) ∧
    ∀ b c, sMinor U (frame (choice D b c))

theorem toFrame [Fintype V] (a z : E → V) (A : Rect p q → Word K V)
    (x y : Rect p q × Bool → V) (even : Even A) (sx : Units A id x)
    (sy : Units A id y) (inj : Injective (both x y))
    (move : Switch.Movable a z (both x y) (branch p q ∘ Prod.fst)) :
    Freely (system a z A) p q := by
  obtain ⟨B,all⟩ := exchange a z A _ _ inj move
  let delta (w : Rect p q × Bool → V) (i : Rect p q) :=
    A i (w (i,false)) - A i (w (i,true))
  let D : Table K p q := fun d i j ↦ B i j + if d then
    (if j = .inl i.1 then delta x i else if j = .inr i.2 then delta y i else 0)
    else 0
  have nz (w) (h : Units A id w) (i) : delta w i ≠ 0 := (h.2 i i).mpr rfl
  refine ⟨D,?_,?_,?_⟩
  · intro i j
    by_cases e : j = i.1 <;> simp [D,e,eq_comm,(nz x sx i).symm]
  · intro i j
    by_cases e : j = i.2 <;> simp [D,e,eq_comm,(nz y sy i).symm]
  intro b c
  obtain ⟨t,star,eq⟩ := all (Sum.elim b c)
  have zero (w) (s : Units A id w) (i k) (ne : k ≠ i) :
      A i (w (k,false)) - A i (w (k,true)) = 0 :=
    not_ne_iff.mp (mt (s.2 i k).mp ne.symm)
  have collapse : grouped A t = choice D b c := by
    funext i j
    rw [eq,Fintype.sum_sum_type]
    simp only [both,branch,Sum.map_inl,Sum.map_inr,Sum.elim_inl,Sum.elim_inr]
    rw [Fintype.sum_eq_single i,Fintype.sum_eq_single i]
    · cases j with
      | inl l =>
        by_cases e : l = i.1
        · by_cases bit : b i = true <;> simp [D,choice,e,delta,bit]
        simp [D,choice,e,Ne.symm e]
      | inr l =>
        by_cases e : l = i.2
        · by_cases bit : c i = true <;> simp [D,choice,e,delta,bit]
        simp [D,choice,e,Ne.symm e]
    · intro k ne
      simp [zero y sy i k ne]
    intro k ne
    simp [zero x sx i k ne]
  rw [← collapse]
  exact starMinor even star

end Sparse

end GroupOptimization.GeneralDeltaIP.Paper.S3
