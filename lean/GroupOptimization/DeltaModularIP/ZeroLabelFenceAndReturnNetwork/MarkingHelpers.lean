import GroupOptimization.DeltaModularIP.ZeroLabelFenceAndReturnNetwork.ThinningToLabelZeroHelpers

noncomputable section

namespace GroupOptimization.DeltaModularIP

open Fence
open GainGraphs hiding Character

/-! ## Statements -/

variable {V E G : Type} [Fintype V] [Fintype E] [AddCommGroup G] [Fintype G]

open SignedGraph
open scoped Classical

section

omit [Fintype V] [Fintype E]

variable {H : SignedGraph V E} {Ξ : OneState H} {shape : Shape} {r w : ℕ}
  {p : Parameters G} {F : Grid Ξ shape r w} {Z : Zone p r shape}

def marking_aux_cell (F : Grid Ξ shape r w) (u : Cell r w) (x : State V) :
    Atom V r w :=
  ⟨u, u, if x ∈ ({(F.ξ u).start, (F.ξ u).finish} : Set _) then {x.1}
    else Prod.fst '' interior (F.ξ u)⟩

theorem marking_aux_origin {a : Atom V r w} (ha : a ∈ F.atoms)
    {v : V} (hv : v ∈ a.vertices) :
    ∃ x ∈ Ξ.states, x.1 = v ∧
      ((∃ u, x ∈ sites (F.ξ u) ∧ a = marking_aux_cell F u x) ∨
        ∃ d, x ∈ interior (F.gap d) ∧ a = ⟨d.src, d.dst, Prod.fst '' interior (F.gap d)⟩) := by
  rcases ha.2 with ⟨u, rfl | rfl | rfl⟩ | ⟨d, rfl⟩
  · have hs : (F.ξ u).start ∈ sites (F.ξ u) := List.mem_cons_self
    exact ⟨_, (F.crossings u).1 hs, (Set.mem_singleton_iff.mp hv).symm,
      .inl ⟨u, hs, by simp [marking_aux_cell]⟩⟩
  · have hs := marking_aux_finish (F.ξ u)
    exact ⟨_, (F.crossings u).1 hs, (Set.mem_singleton_iff.mp hv).symm,
      .inl ⟨u, hs, by simp [marking_aux_cell]⟩⟩
  · obtain ⟨x, hx, rfl⟩ := hv
    exact ⟨x, (F.crossings u).1 hx.1, rfl, .inl ⟨u, hx.1, by
      unfold marking_aux_cell
      rw [ite_eq_right hx.2]⟩⟩
  · obtain ⟨x, hx, rfl⟩ := hv
    exact ⟨x, (F.links d).1.1 hx.1, rfl, .inr ⟨d, hx, rfl⟩⟩

theorem marking_aux_partition {a b : Atom V r w} (ha : a ∈ F.atoms)
    (hb : b ∈ F.atoms) {v : V} (h : v ∈ a.vertices) (k : v ∈ b.vertices) : a = b := by
  obtain ⟨x, hx, rfl, Hx⟩ := marking_aux_origin ha h
  obtain ⟨y, hy, eq, Hy⟩ := marking_aux_origin hb k
  obtain rfl := Ξ.one hy hx eq
  rcases Hx with ⟨u, hu, rfl⟩ | ⟨d, hd, rfl⟩ <;>
    rcases Hy with ⟨u', hu', rfl⟩ | ⟨d', hd', rfl⟩
  · have he : u = u' := Classical.byContradiction fun hn ↦ Set.disjoint_left.mp (F.apart hn) hu hu'
    rw [he]
  · exact (Set.disjoint_left.mp (F.fresh d' u) hd' hu).elim
  · exact (Set.disjoint_left.mp (F.fresh d u') hd hu').elim
  · have he : d = d' := Classical.byContradiction fun hn ↦ Set.disjoint_left.mp (F.separate hn) hd hd'
    rw [he]

theorem marking_aux_segment {W η : Walk (cover H)} {i j : ℕ}
    (h : Segment W i j η) {x : State V} (hx : x ∈ η.verts) :
    ∃ n, i ≤ n ∧ n ≤ j ∧ W.verts[n]? = some x := by
  rcases h with ⟨lt, hi, _, he⟩
  rcases List.mem_cons.mp hx with rfl | hx
  · exact ⟨_, le_rfl, lt.le, hi⟩
  rw [he, List.map_take, List.map_drop] at hx
  obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hx
  have eq := List.getElem?_eq_getElem hk
  rw [List.length_take] at hk
  rw [List.getElem?_take_of_lt (by omega), List.getElem?_drop] at eq
  exact ⟨i+k+1, by omega, by omega, eq⟩

open Finset in
theorem marking_aux_hits (L : WalkFamily F Z) (X : Finset V) :
    #{i | ¬ Survives (L.walk i) X} ≤ X.card * (2 * Fintype.card G) := by
  let D (x : State V) := univ.filter fun i ↦ x ∈ (L.walk i).verts
  have bd (x) : (D x).card ≤ Fintype.card G := by
    refine le_trans ?_ (L.visits x)
    unfold D
    rw [← Nat.cast_id (n := (univ.filter fun i ↦ x ∈ (L.walk i).verts).card),
      ← Finset.sum_boole (R := ℕ)]
    exact sum_le_sum fun i _ ↦ by
      split
      · exact List.count_pos_iff.mpr ‹_›
      · exact Nat.zero_le _
  let B (v : V) := D (v, 1) ∪ D (v, -1)
  calc
    _ ≤ (X.biUnion B).card := by
      apply card_le_card
      intro i hi
      obtain ⟨x, hx, hv⟩ := not_forall.mp (mem_filter.mp hi).2 |>.imp fun x h ↦
        not_imp.mp h |>.imp_right not_not.mp
      refine mem_biUnion.mpr ⟨x.1, hv, ?_⟩
      rcases x with ⟨v, z⟩
      rcases Int.units_eq_one_or z with rfl | rfl
      · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _, hx⟩)
      · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _, hx⟩)
    _ ≤ ∑ v ∈ X, (B v).card := card_biUnion_le
    _ ≤ ∑ _v ∈ X, 2 * Fintype.card G := by
      refine sum_le_sum fun v _ ↦ (card_union_le _ _).trans ?_
      rw [two_mul]
      exact Nat.add_le_add (bd _) (bd _)
    _ = _ := by simp

end
end GroupOptimization.DeltaModularIP
end
