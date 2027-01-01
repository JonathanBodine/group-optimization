import GeneralDeltaIP.AstraWalks.Closed
import GeneralDeltaIP.FlowEquality.Words

/-! # Projecting the two orientations, with full gain and edge multiplicities -/

noncomputable section
namespace GroupOptimization.GeneralDeltaIP.AstraWalks.Signs
open GeneralDeltaIP.Flow GainGraphs Finset Trails
open scoped Classical

variable {V I P G : Type} {f : I → Dart V} {p : P → State V} {γ : I → G}
  {X : Finset V} {S : Finset I} {x y : State V} {u v : V} {L : List (I × Bool)}


open PackingTransversals WallAccess
open private Flow.unique_start from GeneralDeltaIP.SheetWord.Word
open private Equality.telescope from GeneralDeltaIP.FlowEquality.Words

theorem step (f : I → Dart V) (γ : I → G) (e : I × Bool) :
    (physical f).tail e = ((gainLift f γ).tail e).1 ∧
    (physical f).head e = ((gainLift f γ).head e).1 ∧
    (physical f).gain e = bit ((gainLift f γ).tail e).2 - bit ((gainLift f γ).head e).2 := by
  rcases e with ⟨i,b⟩
  cases b <;> simp [physical,gainLift,mate]
  cases (f i).tail.2 <;> cases (f i).head.2 <;> decide

theorem project (h : Follows (gainLift f γ) x L y) :
    Follows (physical f) x.1 L y.1 ∧ (L.map (physical f).gain).sum = bit x.2 - bit y.2 := by
  induction L generalizing x with
  | nil =>
    obtain rfl : x = y := h
    simp [Follows]
  | cons e L ih =>
    obtain ⟨rfl,h⟩ := h
    obtain ⟨walk,sgn⟩ := ih h
    obtain ⟨t,b,g⟩ := step f γ e
    exact ⟨⟨t,b.symm ▸ walk⟩, by rw [List.map_cons,List.sum_cons,g,sgn]; abel⟩

theorem projection : Projection := by
  refine ⟨closed,?_⟩
  intro V I G _ f γ
  refine ⟨fun _ _ _ ↦ project,?_⟩
  intro C sheet
  have tail (e) (he : e ∈ C.arcs) := (cycle_visit C).mp (tail_mem_verts _ he)
  have head (e) (he : e ∈ C.arcs) := (cycle_visit C).mp (head_mem_verts _ he)
  have nd : (C.arcs.map Prod.fst).Nodup := by
    apply List.Nodup.map_on _ (C.nodupVerts.of_map _)
    intro e he d hd same
    apply List.inj_on_of_nodup_map C.nodupVerts he hd
    exact Flow.unique_start sheet (tail e he) (head e he) (tail d hd) (head d hd)
      (Equality.reading f γ e) (same.symm ▸ Equality.reading f γ d)
  refine ⟨⟨⟨C.start.1,by simpa [C.closed] using (project C.follows).1⟩,C.nonempty,?_,nd⟩,
    ⟨?_,?_⟩,?_⟩
  · apply List.Nodup.map_on _ (C.nodupVerts.of_map _)
    intro e he d hd same
    apply List.inj_on_of_nodup_map C.nodupVerts he hd
    exact sheet.inj (tail e he) (tail d hd) (by dsimp; rw [← (step f γ e).1, ← (step f γ d).1, same])
  · have ne : C.arcs.map Prod.fst ≠ [] := by simpa using C.nonempty
    exact ⟨_,List.mem_toFinset.mpr (List.head_mem ne)⟩
  · rw [List.sum_toFinset _ nd]
    change ((C.arcs.map Prod.fst).map (Values f)).sum = 0
    rw [Equality.telescope C.follows,C.closed,sub_self]
  rw [List.sum_toFinset _ nd,List.map_map]
  rfl

end GroupOptimization.GeneralDeltaIP.AstraWalks.Signs
