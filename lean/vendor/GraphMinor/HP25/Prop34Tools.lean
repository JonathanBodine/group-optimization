-- Trimmed from upstream commit 6b9cb9dd for this release.
module

public import GraphMinor.HP25.WebSplit
public import GraphMinor.HP25.Lemma33

/-!
# Tools for Proposition 3.4

* Cycle edges in terms of positions on the cycle (`isCycleEdge_iff_idxOf`), and the rotation that
  brings two vertices of a cycle to the front (`exists_rotate_cons_cons`).
* Walk surgery (`reach_side`): when every edge of `G` lies inside `S₁` or inside `S₂`, the two sets
  meet in `{c, c'}` and `cc'` is an edge, a walk between two vertices of `S₁` gives one inside `S₁`
  on the vertices of the walk. Each excursion into `S₂` leaves and comes back through `c` or `c'`,
  and is replaced by nothing or by the edge `cc'`.
* Ribs without chords (`IsRibOn.reachable_inner`): when no two non-consecutive vertices of the frame
  are adjacent, and the frame has at least four vertices, the inner vertices of the rib are
  connected through inner vertices. The proof goes around the frame with the fans of
  Proposition 2.3.
-/

public section

namespace GraphMinor.HP25

open SimpleGraph Set PlaneEmbedding

variable {V : Type*} {G : SimpleGraph V}

/-! ### Cycle edges and positions -/

/-- A cycle edge joins two vertices whose positions on the cycle differ by one, cyclically. -/
theorem isCycleEdge_iff_idxOf [DecidableEq V] {C : List V} (hnd : C.Nodup) {u v : V} :
    IsCycleEdge C u v ↔ u ∈ C ∧ v ∈ C ∧ (C.idxOf v = (C.idxOf u + 1) % C.length ∨
      C.idxOf u = (C.idxOf v + 1) % C.length) := by
  have hpos : ∀ i (hi : i < C.length), C.idxOf C[i] = i := fun i hi => hnd.idxOf_getElem _ _
  constructor
  · rintro ⟨p, hp, he⟩
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hp
    have hi1 : i < C.length := by simp at hi; omega
    have hn : 0 < C.length := by omega
    have e : (C.zip (C.rotate 1))[i] = (C[i], C[(i + 1) % C.length]'(Nat.mod_lt _ hn)) := by
      simp [List.getElem_zip, List.getElem_rotate]
    rw [e] at he
    have h1 := hpos i hi1
    have h2 := hpos ((i + 1) % C.length) (Nat.mod_lt _ hn)
    rcases Sym2.eq_iff.mp he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨List.getElem_mem _, List.getElem_mem _, Or.inl (by rw [h1, h2])⟩
    · exact ⟨List.getElem_mem _, List.getElem_mem _, Or.inr (by rw [h1, h2])⟩
  · rintro ⟨hu, hv, h | h⟩
    · have hn : 0 < C.length := List.length_pos_of_mem hu
      have hiu := List.idxOf_lt_length_of_mem hu
      have hi : C.idxOf u < (C.zip (C.rotate 1)).length := by simp [hiu]
      refine ⟨_, List.getElem_mem hi, ?_⟩
      simp only [List.getElem_zip, List.getElem_rotate]
      rw [List.getElem_idxOf hiu]
      congr 1
      conv_lhs => rw [← List.getElem_idxOf (List.idxOf_lt_length_of_mem hv)]
      simp only [h]
    · have hn : 0 < C.length := List.length_pos_of_mem hu
      have hiv := List.idxOf_lt_length_of_mem hv
      have hi : C.idxOf v < (C.zip (C.rotate 1)).length := by simp [hiv]
      refine ⟨_, List.getElem_mem hi, ?_⟩
      simp only [List.getElem_zip, List.getElem_rotate]
      rw [List.getElem_idxOf hiv, Sym2.eq_swap]
      congr 1
      conv_lhs => rw [← List.getElem_idxOf (List.idxOf_lt_length_of_mem hu)]
      simp only [h]

/-- Positions in the list `a :: A ++ b :: B`. -/
theorem idxOf_cons_append_cons [DecidableEq V] {a b : V} {A B : List V}
    (hnd : (a :: A ++ b :: B).Nodup) :
    (a :: A ++ b :: B).idxOf a = 0 ∧ (a :: A ++ b :: B).idxOf b = A.length + 1 ∧
      (∀ v ∈ A, (a :: A ++ b :: B).idxOf v = A.idxOf v + 1 ∧ A.idxOf v < A.length) ∧
      (a :: A ++ b :: B).length = A.length + B.length + 2 := by
  rw [List.cons_append, List.nodup_cons, List.nodup_append, List.nodup_cons] at hnd
  have hab : b ≠ a := fun h => hnd.1 (List.mem_append_right _ (h ▸ List.mem_cons_self))
  have hbA : b ∉ A := fun h => hnd.2.2.2 b h b List.mem_cons_self rfl
  refine ⟨by simp, ?_, fun v hv => ?_, by simp; omega⟩
  · rw [List.cons_append, List.idxOf_cons_ne _ (Ne.symm hab), List.idxOf_append_of_notMem hbA]
    simp
  · have hva : v ≠ a := fun h => hnd.1 (List.mem_append_left _ (h ▸ hv))
    rw [List.cons_append, List.idxOf_cons_ne _ (Ne.symm hva), List.idxOf_append_of_mem hv]
    exact ⟨rfl, List.idxOf_lt_length_of_mem hv⟩

/-- In a cycle `a A b B`, `a` and `b` are consecutive exactly when `A` or `B` is empty. -/
theorem isCycleEdge_cons_append_cons_iff {a b : V} {A B : List V}
    (hnd : (a :: A ++ b :: B).Nodup) :
    IsCycleEdge (a :: A ++ b :: B) a b ↔ A = [] ∨ B = [] := by
  classical
  obtain ⟨ha, hb, -, hlen⟩ := idxOf_cons_append_cons hnd
  rw [isCycleEdge_iff_idxOf hnd, ha, hb, hlen]
  constructor
  · rintro ⟨-, -, h | h⟩
    · rw [Nat.mod_eq_of_lt (by omega)] at h
      left
      exact List.eq_nil_of_length_eq_zero (by omega)
    · by_cases hB : B = []
      · exact Or.inr hB
      · have := List.length_pos_of_ne_nil hB
        rw [Nat.mod_eq_of_lt (by omega)] at h
        omega
  · rintro (rfl | rfl)
    · exact ⟨by simp, by simp, Or.inl (by simp)⟩
    · refine ⟨by simp, by simp, Or.inr ?_⟩
      simp

/-! ### Reachability along lists and walks -/

/-- The entries of a chain of `G` inside `X` are connected inside `X`. -/
theorem chain_reach {X : Set V} : ∀ {l : List V}, l.IsChain G.Adj → (∀ v ∈ l, v ∈ X) →
    ∀ u ∈ l, ∀ v ∈ l, (restrict G X).Reachable u v := by
  have key : ∀ {a : V} {l : List V}, (a :: l).IsChain G.Adj → (∀ v ∈ a :: l, v ∈ X) →
      ∀ v ∈ a :: l, (restrict G X).Reachable a v := by
    intro a l
    induction l generalizing a with
    | nil =>
      intro _ _ v hv
      rw [List.mem_singleton.mp hv]
    | cons b l ih =>
      intro hch hX v hv
      rcases List.mem_cons.mp hv with rfl | hv
      · rfl
      · have hab := (List.isChain_cons_cons.mp hch).1
        exact (Adj.reachable (G := restrict G X) ⟨hab, hX a (by simp), hX b (by simp)⟩).trans
          (ih (List.isChain_cons_cons.mp hch).2 (fun w hw => hX w (List.mem_cons_of_mem _ hw)) v hv)
  intro l hch hX u hu v hv
  cases l with
  | nil => simp at hu
  | cons a l => exact (key hch hX u hu).symm.trans (key hch hX v hv)

/-! ### Ribs without chords -/


end GraphMinor.HP25
