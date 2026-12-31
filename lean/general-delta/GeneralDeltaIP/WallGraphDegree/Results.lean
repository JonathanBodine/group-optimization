import GeneralDeltaChallenges.WallGraphThin

/-! # Counting available neighbors in a union of sparse supports -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.WallGraph

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations WallRegion Clique Compass

variable {M V : Type} {a b : M → V} {X Y B I O J : Set M} {A P D : Set V}

open Interior Subdivision Grid GroupOptimization.GeneralDeltaIP.Wall

variable {E H U : Type} {l r : E → H} {u v x y : V} {S T : Set V}
open Tracks

variable {h g : ℕ} {X₁ X₂ : Set M} {W : Drawing a b X h}

theorem combineDegree : CombineDegree := by
  intro M V _ a b X d I _ Y t low sparse u
  let near := fun i ↦ {v | Adj a b (Y i) u v}
  have bound (L : Set I) : (⋃ i ∈ L, near i).ncard ≤ L.ncard * t := by
    induction L, Set.toFinite L using Set.Finite.induction_on with
    | empty => simp
    | @insert j L hj _ ih =>
      rw [Set.biUnion_insert,Set.ncard_insert_of_notMem hj,Nat.succ_mul,add_comm (L.ncard * t)]
      exact (Set.ncard_union_le _ _).trans (Nat.add_le_add (sparse j u) ih)
  have outer : (⋃ i, near i).ncard ≤ Fintype.card I * t := by
    simpa [Nat.card_eq_fintype_card] using bound Set.univ
  have incl : {v | Adj a b (X ∪ ⋃ i, Y i) u v} ⊆
      {v | Adj a b X u v} ∪ (⋃ i, near i) := by
    rintro v ⟨e,he | he,join⟩
    · exact .inl ⟨e,he,join⟩
    obtain ⟨i,hi⟩ := Set.mem_iUnion.mp he
    exact .inr (Set.mem_iUnion.mpr ⟨i,e,hi,join⟩)
  exact (Set.ncard_le_ncard incl).trans
    ((Set.ncard_union_le _ _).trans (Nat.add_le_add (low u) outer))

end GroupOptimization.GeneralDeltaIP.WallGraph
