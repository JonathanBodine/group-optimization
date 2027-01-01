import GeneralDeltaChallenges.AstraWalksTolls
import GroupOptimization.GroupConstrainedIP.Lemmas.PackingsAndVertexLengths

/-! # Correctness of the settled-set search on any nonnegative graph -/

noncomputable section
namespace GroupOptimization.GeneralDeltaIP.AstraWalks.MW

open GainGraphs Finset
open scoped Classical

variable {V E F : Type} {D : GainMultidigraph V E F} {d : E → ℚ}
    {x : V} {S : Finset V} {p : V → List E}

private def Shortest (D : GainMultidigraph V E F) (d : E → ℚ) (x : V)
    (S : Finset V) (p : V → List E) :=
  x ∈ S ∧ p x = [] ∧ ∀ y ∈ S, Follows D x (p y) y ∧
    ∀ l, Follows D x l y → ((p y).map d).sum ≤ (l.map d).sum

private theorem above {l : List E} (h : 0 ≤ d) : 0 ≤ (l.map d).sum := by
  induction l with
  | nil => exact le_rfl
  | cons j l ih => exact add_nonneg (h j) ih

private theorem crossPrice (h : 0 ≤ d) (ok : Shortest D d x S p)
    {u v : V} (hu : u ∈ S) (hv : v ∉ S) {l : List E} (hl : Follows D u l v) :
    ∃ j, frontier D S j ∧
      ((p (D.tail j)).map d).sum + d j ≤ ((p u).map d).sum + (l.map d).sum := by
  induction l generalizing u with
  | nil => exact (hv ((show u = v from hl) ▸ hu)).elim
  | cons j l ih =>
    obtain ⟨rfl,hl⟩ := hl
    rw [List.map_cons,List.sum_cons,← add_assoc]
    by_cases next : D.head j ∈ S
    · obtain ⟨i,hi,b⟩ := ih next hl
      have path : Follows D x (p (D.tail j) ++ [j]) (D.head j) :=
        (follows_append ..).mpr ⟨_,(ok.2.2 _ hu).1,⟨rfl,rfl⟩⟩
      have small := (ok.2.2 _ next).2 _ path
      simp only [List.map_append,List.sum_append,List.map_cons,List.sum_cons,List.map_nil,
        List.sum_nil,add_zero] at small
      exact ⟨i,hi,by linarith⟩
    exact ⟨j,⟨hu,next⟩,le_add_of_nonneg_right (above h)⟩

private theorem optimal (h : 0 ≤ d) (run : Dijkstra D d x S p) : Shortest D d x S p := by
  induction run with
  | start =>
    refine ⟨mem_singleton_self _,rfl,fun y hy ↦ ?_⟩
    obtain rfl := mem_singleton.mp hy
    exact ⟨rfl,fun _ _ ↦ above h⟩
  | @settle S p old j hj least ih =>
    have ne : x ≠ D.head j := fun eq ↦ hj.2 (eq ▸ ih.1)
    refine ⟨mem_insert_of_mem ih.1,by rw [Function.update_of_ne ne,ih.2.1],?_⟩
    intro y hy
    rcases mem_insert.mp hy with rfl | mem
    · rw [Function.update_self]
      refine ⟨(follows_append ..).mpr ⟨_,(ih.2.2 _ hj.1).1,⟨rfl,rfl⟩⟩,fun l hl ↦ ?_⟩
      obtain ⟨i,c,b⟩ := crossPrice h ih ih.1 hj.2 hl
      simpa [ih.2.1] using (least i c).trans b
    have ne : y ≠ D.head j := fun eq ↦ hj.2 (eq ▸ mem)
    rw [Function.update_of_ne ne]
    exact ih.2.2 _ mem

private theorem finish [Fintype V] [Fintype E] {S : Finset V} {p : V → List E} (run : Dijkstra D d x S p) :
    ∃ A q, Complete D d x A q := by
  by_cases closed : ∀ j, D.tail j ∈ S → D.head j ∈ S
  · exact ⟨S,p,run,closed⟩
  push Not at closed
  obtain ⟨i,hi⟩ := closed
  let T := univ.filter (frontier D S)
  have ne : T.Nonempty := ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩⟩
  obtain ⟨j,hj,least⟩ := exists_min_image T (fun j ↦ ((p (D.tail j)).map d).sum + d j) ne
  have c := (mem_filter.mp hj).2
  have bound : S.card < Fintype.card V := card_lt_univ_of_notMem c.2
  exact finish (.settle run j c fun i h ↦ least i (mem_filter.mpr ⟨mem_univ _,h⟩))
termination_by Fintype.card V - S.card
decreasing_by rw [card_insert_of_notMem c.2]; omega

theorem search [Fintype V] [Fintype E] (D : GainMultidigraph V E F) (d : E → ℚ) (x : V) :
    ∃ A q, Complete D d x A q := finish .start

theorem Complete.correct (run : Complete D d x S p) (h : 0 ≤ d) :
    (∀ y ∈ S, Follows D x (p y) y) ∧
      ∀ y l, Follows D x l y → y ∈ S ∧ ((p y).map d).sum ≤ (l.map d).sum := by
  have ok := optimal h run.1
  refine ⟨fun y hy ↦ (ok.2.2 y hy).1,fun y l hl ↦ ?_⟩
  by_cases m : y ∈ S
  · exact ⟨m,(ok.2.2 y m).2 _ hl⟩
  obtain ⟨i,c,_⟩ := crossPrice h ok ok.1 m hl
  exact (c.2 (run.2 i c.1)).elim

end GroupOptimization.GeneralDeltaIP.AstraWalks.MW
