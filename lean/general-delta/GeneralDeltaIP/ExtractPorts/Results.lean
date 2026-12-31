import GeneralDeltaIP.ExtractPorts.Reach
import GeneralDeltaIP.LooseCover.Results

/-! # Reading directed paths from a port permutation

Follow each permutation step by the mate involution. Fixed points
need no arc. All other steps use arcs of the original digraph,
and restricting to these arcs keeps the permutation as a witness
for every step of the extracted paths.
-/

namespace GroupOptimization.GeneralDeltaIP.Flow

open DirectedPaths Finset
open scoped Classical

namespace ExtractPorts

private theorem arc_adj {U : Type} {D : Digraph U} {p : DirWalk D} {x y : U}
    (arc : p.HasArc x y) : D.Adj x y := by
  obtain ⟨i, hi, eq⟩ := List.mem_iff_getElem.mp arc
  simp only [List.length_zip, List.length_tail, lt_min_iff] at hi
  simp only [List.getElem_zip, List.getElem_tail, Prod.mk.injEq] at eq
  obtain ⟨rfl, rfl⟩ := eq
  exact p.chain.getElem i (by omega)

theorem lift {U : Type} [DecidableEq U] {D H : Digraph U} {S T : Finset U}
    (joins : ∃ L : Linkage H S.card, L.starts ⊆ S ∧ L.ends ⊆ T)
    (size : T.card ≤ S.card) (sub : H ≤ D) :
    ∃ M : Linkage D S.card, M.starts = S ∧ M.ends = T ∧ M.arcGraph ≤ H := by
  obtain ⟨L, left, right⟩ := joins
  let path (p : DirPath H) : DirPath D :=
    ⟨⟨p.verts, p.nonempty, p.chain.imp_of_mem_imp fun _ _ _ _ e ↦ sub e⟩, p.nodup⟩
  let M : Linkage D S.card := ⟨fun i ↦ path (L.paths i), L.disjoint⟩
  refine ⟨M, eq_of_subset_of_card_le left (LinkCover.starts_card L).ge,
    eq_of_subset_of_card_le right (size.trans_eq (LooseCover.ends_card L).symm), ?_⟩
  rintro x y ⟨i, arc⟩
  exact arc_adj (p := (L.paths i).toDirWalk) arc

end ExtractPorts

theorem extractPorts {V : Type} [Fintype V] {D : Digraph (State V)} {S : Finset (State V)}
    (_sheet : Sheet S) {σ : State V → State V} (bij : Set.BijOn σ (available S) (available S))
    (edge : ∀ x ∈ available S, Edge D x (σ x)) :
    ∃ L : Linkage D S.card, L.starts = S ∧ L.ends = S.image mate ∧
      ∀ ⦃x y⦄, L.arcGraph.Adj x y → x ∈ available S ∧ σ x = mate y := by
  let H : Digraph (State V) := ⟨fun x y ↦ D.Adj x y ∧ x ∈ available S ∧ σ x = mate y⟩
  have avail (x) (hx : x ∉ S.image mate) : x ∈ available S := mem_sdiff.mpr ⟨mem_univ _, hx⟩
  have inj : Function.Injective (mate (V := V)) :=
    Function.LeftInverse.injective (g := mate) mate_twice
  have joins : ∃ L : Linkage H S.card, L.starts ⊆ S ∧ L.ends ⊆ S.image mate := by
    apply ExtractPorts.linkage (fun x ↦ mate (σ x))
    · exact fun x hx y hy eq ↦ bij.2.1 (avail x hx) (avail y hy) (inj eq)
    · intro x hx hit
      have mem : σ x ∈ available S := bij.1 (avail x hx)
      exact (mem_sdiff.mp mem).2 (mem_image.mpr ⟨_, hit, mate_twice _⟩)
    intro x hx
    rcases edge x (avail x hx) with fixed | arc
    · exact Or.inl (by rw [fixed, mate_twice])
    exact Or.inr ⟨arc, avail x hx, (mate_twice _).symm⟩
  obtain ⟨M, left, right, arcs⟩ :=
    ExtractPorts.lift (D := D) joins card_image_le (fun _ _ e ↦ e.1)
  exact ⟨M, left, right, fun _ _ arc ↦ (arcs arc).2⟩

end GroupOptimization.GeneralDeltaIP.Flow
