import GeneralDeltaChallenges.FlowLengths
import GeneralDeltaIP.FlowRepair.Basic

/-! # Charging a list of simple cycles by the weights of their tails -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Flow.Tables.Lengths

open Finset GainGraphs Flow.Tables.Instance
open scoped Classical

variable {G E : Type} [AddCommGroup G] {r : ℕ} {J : Instance G}
  {R : J.Roots E} {y : J.Word} {Ls : List (SimpleCycle R.graph)}
  {A : Atlas J.n G} {H : AddSubgroup G} {b : ℚ} {P M B : ℕ}

abbrev arcs (Ls : List (SimpleCycle R.graph)) := Ls.flatMap fun C ↦ C.arcs

section

variable {I : Type} (l : List I) (f g : I → ℚ)

def tally := (l.map f).sum

theorem tally_add :
    tally l (fun e ↦ f e + g e) = tally l f + tally l g := by
  induction l <;> simp_all [tally]
  ring

theorem tally_mul (a : ℚ) : tally l (fun e ↦ a * f e) = a * tally l f := by
  induction l <;> simp_all [tally,mul_add]

theorem tally_le (h : ∀ i, f i ≤ g i) : tally l f ≤ tally l g := by
  induction l with
  | nil => exact le_rfl
  | cons j l ih => exact add_le_add (h j) ih

theorem tally_nn (h : ∀ i, 0 ≤ f i) : 0 ≤ tally l f :=
  List.sum_nonneg fun z hz ↦ by obtain ⟨i,_,rfl⟩ := List.mem_map.mp hz; exact h i

theorem within (h : ∀ i, 0 ≤ f i) {j : I} (mem : j ∈ l) : f j ≤ tally l f := by
  induction l with
  | nil => simp at mem
  | cons k l ih =>
    change _ ≤ f k + tally l f
    rcases List.mem_cons.mp mem with rfl|m
    · exact le_add_of_nonneg_right (tally_nn l f h)
    exact (ih m).trans (le_add_of_nonneg_left (h k))

theorem tally_cast (p : I → ℤ) :
    tally l (fun e ↦ (p e : ℚ)) = ((l.map p).sum : ℚ) := by
  induction l <;> simp_all [tally]

end

def part (R : J.Roots E) (l : List (E × Bool)) (f : E × Bool → ℚ) (i : Fin J.s) :=
  tally l fun e ↦ if R.table e.1 = i then f e else 0

omit [AddCommGroup G] in
theorem part_sum (R : J.Roots E) (l : List (E × Bool)) (f : E × Bool → ℚ) :
    (∑ i, part R l f i) = tally l f := by
  induction l with
  | nil => simp [part,tally]
  | cons j l ih =>
    simp only [part,tally,List.map_cons,List.sum_cons,sum_add_distrib] at *
    simp [ih]

theorem ends {a z} {l : List (E × Bool)} (v : State (Fin J.n) → ℚ)
    (h : Follows R.graph a l z) :
    v a + tally l (fun j ↦ v (R.graph.head j)) =
      v z + tally l (fun j ↦ v (R.graph.tail j)) := by
  induction l generalizing a with
  | nil =>
    obtain rfl : a = z := h
    rfl
  | cons j l ih =>
    obtain ⟨rfl,h⟩ := h
    specialize ih h
    simp only [tally,List.map_cons,List.sum_cons] at *
    linarith

theorem tail_one (v : State (Fin J.n) → ℚ) (nn : ∀ x, 0 ≤ v x) (C : SimpleCycle R.graph) :
    tally C.arcs (fun j ↦ v (R.graph.tail j)) ≤ ∑ x, v x := by
  refine le_trans (b := ∑ x ∈ (C.arcs.map R.graph.tail).toFinset, v x) ?_
    (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun x _ _ ↦ nn x)
  rw [List.sum_toFinset _ C.nodupVerts,List.map_map]
  exact le_rfl

theorem many (f : E × Bool → ℚ) (p : ℚ) (nn : 0 ≤ p)
    (one : ∀ C : SimpleCycle R.graph, tally C.arcs f ≤ p)
    (Ls : List (SimpleCycle R.graph)) {g : ℕ} (few : Ls.length ≤ g) :
    tally (arcs Ls) f ≤ g * p := by
  refine le_trans (b := (Ls.length : ℚ) * p) ?_ (mul_le_mul_of_nonneg_right (by exact_mod_cast few) nn)
  clear few
  induction Ls with
  | nil => simp [arcs,tally]
  | cons C L ih =>
    rw [List.length_cons,Nat.cast_add,Nat.cast_one,add_mul,one_mul,add_comm]
    simpa only [arcs,tally,List.flatMap_cons,List.map_append,List.sum_append]
      using add_le_add (one C) ih

end GroupOptimization.GeneralDeltaIP.Flow.Tables.Lengths
