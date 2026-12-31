import GeneralDeltaChallenges.Simultaneous
import GeneralDeltaIP.Tracks.Select

/-! # Routing around a set of physical sites

Keep paths whose projections avoid the blocked sites. Conversely a
regular route from a sheet to its mate has at least one step, so the
arc restrictions cover all its vertices, including the endpoints.
-/

namespace GroupOptimization.GeneralDeltaIP.Flow

open DirectedPaths Finset Tracks
open scoped Classical

variable {V : Type} {D : Digraph (State V)}

theorem avoidSites {n k : ℕ} {S T : Finset (State V)} (P : Linkage D n)
    (left : P.starts ⊆ S) (right : P.ends ⊆ T) (X : Finset V)
    (size : k + (univ.filter (fun i ↦ ¬ Disjoint (used (P.paths i).verts) X)).card ≤ n) :
    Joins (spanIn D {v | v.1 ∉ X}) S T k := by
  let free := fun i ↦ Disjoint (used (P.paths i).verts) X
  have count := card_filter_add_card_filter_not (s := univ) free
  rw [card_univ, Fintype.card_fin] at count
  have enough : k ≤ (univ.filter free).card := Nat.le_of_add_le_add_right (size.trans_eq count.symm)
  obtain ⟨I, sub, eq⟩ := exists_subset_card_eq enough
  let e := (I.orderEmbOfFin eq).toEmbedding
  have allowed : (pick P e).arcGraph ≤ spanIn D {v | v.1 ∉ X} := by
    apply supported
    intro i x hx
    have dis := (mem_filter.mp (sub (I.orderEmbOfFin_mem eq i))).2
    have m : x.1 ∈ used (P.paths (e i)).verts :=
      List.mem_toFinset.mpr (List.mem_map.mpr ⟨x, hx, rfl⟩)
    exact disjoint_left.mp dis m
  have start (i) : (P.paths i).start ∈ S := left (mem_image.mpr ⟨i, mem_univ _, rfl⟩)
  have finish (i) : (P.paths i).finish ∈ T := right (mem_image.mpr ⟨i, mem_univ _, rfl⟩)
  let : DecidableEq (State V) := Classical.typeDecidableEq _
  refine ⟨regard _ allowed, ?_, ?_⟩
  · intro x hx
    obtain ⟨i, _, rfl⟩ := mem_image.mp hx
    exact start (e i)
  intro x hx
  obtain ⟨i, _, rfl⟩ := mem_image.mp hx
  exact finish (e i)

theorem regularOutside {S : Finset (State V)} {X : Finset V} {L : List (State V)}
    (sheet : Sheet S) (h : RegularPath (spanIn D {v | v.1 ∉ X}) S L) :
    RegularPath D S L ∧ Disjoint (used L) X := by
  refine ⟨⟨h.1.imp (fun _ _ e ↦ e.1), h.2⟩, ?_⟩
  obtain ⟨chain, _, ne, first, last⟩ := h
  have start : (L.head ne).1 ∉ X := by
    match L with
    | [] => contradiction
    | [x] => exact (sheet x first last).elim
    | _ :: _ :: _ => exact (List.isChain_cons_cons.mp chain).1.2.1
  have outside : ∀ x ∈ L, x.1 ∉ X :=
    chain.induction (fun x ↦ x.1 ∉ X) L (fun _ _ e _ ↦ e.2.2) (fun _ ↦ start)
  apply disjoint_left.mpr
  intro v hv
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hv)
  exact outside x hx

end GroupOptimization.GeneralDeltaIP.Flow
