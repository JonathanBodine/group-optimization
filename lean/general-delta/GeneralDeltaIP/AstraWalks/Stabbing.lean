import GeneralDeltaIP.AstraWalks.Pivots
import GeneralDeltaIP.AstraWalks.Subdivision

/-! # Paying only once for each unordered pair of tracks -/

noncomputable section
namespace GroupOptimization.GeneralDeltaIP.AstraWalks.Trails
open GeneralDeltaIP.Flow Finset
open scoped Classical

variable {V I U E : Type} {f : I → Dart V} {g : E → Dart U} {a b q : ℕ}


namespace Tour

variable {S : Finset I} {T : Tour f S} {L : Tracks}

def Inside (X A : Finset ℕ) := A.Nonempty ∧ Interval A ∧ A ⊆ X

private theorem get_hit (w : FewWords f a) (h : FewCycles f q)
    (T : Tour f S) (X Y : Finset ℕ) (d : Disjoint X Y) :
    ∃ Z : Finset ℕ, Z.card ≤ 8*witnessBudget a q ∧
      ∀ A B, Inside X A → Inside Y B → T.Witness (A ∪ B) → ∃ k ∈ A ∪ B, k ∈ Z := by
  let D := (X.powerset ×ˢ Y.powerset).filter (fun p ↦
    Inside X p.1 ∧ Inside Y p.2 ∧ T.Witness (p.1 ∪ p.2))
  have good (i : D) := (mem_filter.mp i.2).2
  obtain ⟨Z,small,hit⟩ := twoPivots w h d (fun i : D ↦ i.val.1) (fun i ↦ i.val.2)
    (fun i ↦ (good i).1) (fun i ↦ (good i).2.1) (fun i ↦ (good i).2.2)
  exact ⟨Z,small,fun A B u v t ↦ hit ⟨(A,B),mem_filter.mpr ⟨mem_product.mpr
    ⟨mem_powerset.mpr u.2.2,mem_powerset.mpr v.2.2⟩,u,v,t⟩⟩⟩

private theorem both (w : FewWords f a) (h : FewCycles f q)
    (T : Tour f S) (l : Layout S.card L) (p : ↥(L.powersetCard 2)) :
    ∃ Z : Finset ℕ, Z.card ≤ 8*witnessBudget a q ∧
      ∀ X ∈ p.val, ∀ Y ∈ p.val, X ≠ Y →
      ∀ A B, Inside X A → Inside Y B → T.Witness (A ∪ B) → ∃ k ∈ A ∪ B, k ∈ Z := by
  obtain ⟨P,m⟩ := p
  obtain ⟨sub,c⟩ := mem_powersetCard.mp m
  obtain ⟨X,Y,n,rfl⟩ := card_eq_two.mp c
  obtain ⟨Z,small,hits⟩ := get_hit w h T X Y
    (l.sep _ (sub (by simp)) _ (sub (by simp)) n)
  refine ⟨Z,small,?_⟩
  intro U u V v ne A B i j k
  simp only [mem_insert,mem_singleton] at u v
  rcases u with rfl|rfl <;> rcases v with rfl|rfl
  · exact (ne rfl).elim
  · exact hits _ _ i j k
  · rw [union_comm] at k ⊢
    exact hits _ _ j i k
  exact (ne rfl).elim

theorem all_hits (w : FewWords f a) (h : FewCycles f q)
    (T : Tour f S) (l : Layout S.card L) :
    ∃ Z : Finset ℕ, Z.card ≤ Nat.choose L.card 2 * (8*witnessBudget a q) ∧
      ∀ X ∈ L, ∀ Y ∈ L, X ≠ Y →
      ∀ A B, Inside X A → Inside Y B → T.Witness (A ∪ B) → ∃ k ∈ A ∪ B, k ∈ Z := by
  choose Z small hit using both w h T l
  refine ⟨univ.biUnion Z,(card_biUnion_le_card_mul _ _ _ (fun p _ ↦ small p)).trans ?_,?_⟩
  · simp [card_powersetCard]
  intro X x Y y ne A B i j k
  let p : ↥(L.powersetCard 2) := ⟨{X,Y},mem_powersetCard.mpr
    ⟨insert_subset x (singleton_subset_iff.mpr y),by simp [ne]⟩⟩
  obtain ⟨z,u,v⟩ := hit p X (by simp [p]) Y (by simp [p]) ne _ _ i j k
  exact ⟨z,u,mem_biUnion.mpr ⟨p,mem_univ _,v⟩⟩

theorem single_hits (w : FewWords f a) (h : FewCycles f q) (T : Tour f S) :
    ∃ Z : Finset ℕ, Z.card ≤ witnessBudget a q ∧
      ∀ i j, i ≤ j → j < S.card → T.Witness (Icc i j) → ∃ k ∈ Icc i j, k ∈ Z := by
  let D := (range S.card).powerset.filter (fun A ↦ A.Nonempty ∧ Interval A ∧ T.Witness A)
  have good (i : D) := (mem_filter.mp i.2).2
  obtain ⟨Z,u,v⟩ := oneOrder (fun i : D ↦ i.val)
    (fun i ↦ ⟨(good i).1,(good i).2.1⟩)
    (witness_count w h _ (fun i ↦ (good i).2.2))
  refine ⟨Z,u,fun i j le n t ↦ v ⟨Icc i j,mem_filter.mpr
    ⟨mem_powerset.mpr ?_,⟨i,mem_Icc.mpr ⟨le_rfl,le⟩⟩,interval_Icc _ _,t⟩⟩⟩
  exact t.1

end Tour
end GroupOptimization.GeneralDeltaIP.AstraWalks.Trails
