import GeneralDeltaIP.FlowLengths.Incidence
import GeneralDeltaIP.FlowLengths.Tolls
import GeneralDeltaIP.FlowEquality.Sheet

/-! # Giving the order algorithm both orientations of every cycle -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Flow.Tables.Lengths

open Finset GainGraphs Flow.Tables.Instance
open scoped Classical

variable {G E : Type} [AddCommGroup G] {r : ℕ} {J : Instance G}
  {R : J.Roots E} {y : J.Word} {Ls : List (SimpleCycle R.graph)}
  {A : Atlas J.n G} {H : AddSubgroup G} {b : ℚ} {P M B : ℕ}

open private Equality.flip Equality.reverse_follows from GeneralDeltaIP.FlowEquality.Sheet

def reflect (C : SimpleCycle R.graph) : Walk R.graph :=
  ⟨_,_,_,Equality.reverse_follows C.follows⟩

def walks (Ls : List (SimpleCycle R.graph)) :=
  Ls.flatMap fun C ↦ [C.toWalk,reflect C]

theorem size (Ls : List (SimpleCycle R.graph)) : (walks Ls).length = 2 * Ls.length := by
  induction Ls with
  | nil => rfl
  | cons C L ih => simp only [walks,List.flatMap_cons,List.length_append,List.length_cons] at *
                   simp; omega

theorem included (Ls : List (SimpleCycle R.graph)) (e) (he : e ∈ arcs Ls) (s : Bool) :
    (e.1,s) ∈ (walks Ls).flatMap Walk.arcs := by
  obtain ⟨C,hC,he⟩ := List.mem_flatMap.mp he
  have left : e ∈ (walks Ls).flatMap Walk.arcs :=
    List.mem_flatMap.mpr ⟨C.toWalk,List.mem_flatMap.mpr ⟨C,hC,by simp⟩,he⟩
  have right : Equality.flip e ∈ (walks Ls).flatMap Walk.arcs := by
    refine List.mem_flatMap.mpr ⟨reflect C,List.mem_flatMap.mpr ⟨C,hC,by simp⟩,?_⟩
    exact List.mem_map.mpr ⟨e,List.mem_reverse.mpr he,rfl⟩
  rcases e with ⟨j,_|_⟩ <;> cases s <;> first | exact left | exact right

theorem flipped (A : Atlas J.n G) (R : J.Roots E) (b : ℚ) (e : E × Bool) :
    A.len R b (Equality.flip e) = A.len R b e := by
  rcases e with ⟨i,_|_⟩ <;> simp [Atlas.len,Roots.graph,gainLift,Equality.flip,mate] <;> ring

theorem doubled (A : Atlas J.n G) (b : ℚ) (Ls : List (SimpleCycle R.graph)) :
    (((walks Ls).flatMap Walk.arcs).map (fun j ↦ 4 * A.len R b j)).sum =
      8 * tally (arcs Ls) (A.len R b) := by
  have rev (C : SimpleCycle R.graph) :
      tally (reflect C).arcs (A.len R b) = tally C.arcs (A.len R b) := by
    simp [reflect,tally,List.map_map,List.map_reverse,List.sum_reverse,Function.comp_def,flipped]
  change tally _ _ = _
  rw [tally_mul]
  induction Ls with
  | nil => simp [tally,walks,arcs]
  | cons C L ih =>
    have h := rev C
    simp only [walks,arcs,tally,List.flatMap_cons,List.flatMap_nil,List.flatMap_append,
      List.map_append,List.sum_append,List.map_nil,List.sum_nil] at *
    linarith

theorem len_bound (good : A.Good R H b P M B) (e : E × Bool) :
    A.len R b e ≤ (1/b) * (R.w e.1 : ℚ) + paid A R e := by
  unfold Atlas.len paid pair
  rw [one_div,← div_eq_inv_mul]
  linarith [good.nonneg (R.graph.tail e),good.nonneg (mate (R.graph.head e))]

def limit (g U C P : ℕ) := 2*g + 8*((1+6*g)*U*C+4*g*P)

theorem cancel {t : ℤ} {U C : ℕ} (pos : 0 < t) (u : 0 < U) (c : 0 < C) (a : ℚ) :
    1/((t : ℚ)/U/C) * (a*t) = a * U * C := by
  field_simp

variable [Fintype G]

theorem walk_cost {t : ℤ} {U C : ℕ} (ok : J.Ready r) (tr : Trace R y Ls)
    (pos : 0 < t) (u : 0 < U) (c : 0 < C)
    (lb : 2*J.q.R ≤ J.excess y) (ub : J.excess y ≤ t)
    (good : A.Good R H ((t:ℚ)/U/C) P M B) :
    (((walks Ls).flatMap Walk.arcs).map (fun j ↦ 4 * A.len R ((t:ℚ)/U/C) j)).sum ≤
      (limit (Fintype.card G) U C P : ℚ) := by
  rw [doubled]
  have s := tally_le (arcs Ls) _ _ (len_bound good)
  rw [tally_add,tally_mul] at s
  have w := mul_le_mul_of_nonneg_left (arcWeight ok tr lb ub)
    (by positivity : 0 ≤ 1/((t:ℚ)/U/C))
  rw [cancel pos u c] at w
  unfold limit
  push_cast
  linarith [s.trans (add_le_add w (paid_all good tr)),Nat.cast_nonneg (α := ℚ) (Fintype.card G)]

end GroupOptimization.GeneralDeltaIP.Flow.Tables.Lengths
