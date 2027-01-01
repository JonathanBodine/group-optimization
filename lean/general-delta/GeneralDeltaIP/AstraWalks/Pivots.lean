import GeneralDeltaIP.AstraWalks.Witnesses
import GeneralDeltaIP.PiercingTwo.Results
import GeneralDeltaIP.PiercingOne.Results

/-! # Hitting all witness intervals on one or two given tracks -/

noncomputable section
namespace GroupOptimization.GeneralDeltaIP.AstraWalks.Trails
open GeneralDeltaIP.Flow Finset
open scoped Classical

variable {V I U E : Type} {f : I → Dart V} {g : E → Dart U} {a b q : ℕ}


variable {J : Type} [Fintype J] {n : ℕ}

theorem ends (X : Finset ℕ) (ne : X.Nonempty) (ok : Interval X) :
    ∃ i j, i ≤ j ∧ ∀ k, k ∈ X ↔ i ≤ k ∧ k ≤ j := by
  refine ⟨X.min' ne,X.max' ne,min'_le _ _ (max'_mem _ _),fun k ↦ ?_⟩
  exact ⟨fun m ↦ ⟨min'_le _ _ m,le_max' _ _ m⟩,
    fun h ↦ ok _ (min'_mem _ _) _ (max'_mem _ _) _ h.1 h.2⟩

theorem oneOrder (X : J → Finset ℕ) (ok : ∀ i, (X i).Nonempty ∧ Interval (X i))
    (cap : ∀ D : Finset J, (∀ i ∈ D, ∀ j ∈ D, i ≠ j → Disjoint (X i) (X j)) → D.card ≤ b) :
    ∃ Z : Finset ℕ, Z.card ≤ b ∧ ∀ i, ∃ k ∈ X i, k ∈ Z := by
  choose l r lt eq using fun i ↦ ends _ (ok i).1 (ok i).2
  obtain ⟨R,_,d,hit⟩ := Piercing.earliest l r univ (fun i _ ↦ lt i)
  refine ⟨R.image r,card_image_le.trans (cap R ?_),?_⟩
  · intro i u j v ne
    exact disjoint_left.mpr fun k x y ↦
      Set.disjoint_left.mp (d u v ne) ((eq i k).mp x) ((eq j k).mp y)
  intro i
  obtain ⟨j,m,h⟩ := hit i (mem_univ _)
  exact ⟨r j,(eq i _).mpr h,mem_image.mpr ⟨j,m,rfl⟩⟩

private theorem bounds {A X : Finset ℕ} (ne : A.Nonempty) (ok : Interval A) (sub : A ⊆ X) :
    ∃ i j : X, i ≤ j ∧ ∀ k : X, k ∈ Set.Icc i j ↔ k.val ∈ A := by
  refine ⟨⟨_,sub (min'_mem A ne)⟩,⟨_,sub (max'_mem A ne)⟩,min'_le A _ (max'_mem A ne),fun k ↦ ?_⟩
  exact ⟨fun h ↦ ok _ (min'_mem A ne) _ (max'_mem A ne) k.val h.1 h.2,
    fun m ↦ ⟨min'_le A k.val m,le_max' A k.val m⟩⟩

namespace Tour

variable {S : Finset I} {T : Tour f S} {X Y : Finset ℕ}

omit [Fintype J] in
theorem witness_count (w : FewWords f a) (h : FewCycles f q) (Z : J → Finset ℕ)
    (good : ∀ j, T.Witness (Z j)) (D : Finset J)
    (sep : ∀ i ∈ D, ∀ j ∈ D, i ≠ j → Disjoint (Z i) (Z j)) :
    D.card ≤ witnessBudget a q := by
  simpa using (disjointWitnesses T _ _ w h (fun i : D ↦ Z i.1)
    (fun i ↦ good i.1) (fun i j ne ↦ sep _ i.2 _ j.2 (mt Subtype.ext ne))).le

theorem twoPivots (w : FewWords f a) (h : FewCycles f q) (d : Disjoint X Y)
    (A B : J → Finset ℕ) (ok : ∀ i, (A i).Nonempty ∧ Interval (A i) ∧ A i ⊆ X)
    (ok' : ∀ i, (B i).Nonempty ∧ Interval (B i) ∧ B i ⊆ Y)
    (wit : ∀ i, T.Witness (A i ∪ B i)) :
    ∃ Z : Finset ℕ, Z.card ≤ 8*witnessBudget a q ∧ ∀ i, ∃ k ∈ A i ∪ B i, k ∈ Z := by
  choose l r lt left using fun i ↦ bounds (ok i).1 (ok i).2.1 (ok i).2.2
  choose u v uv right using fun i ↦ bounds (ok' i).1 (ok' i).2.1 (ok' i).2.2
  have cap : Piercing.budget (Piercing.pair l r u v) univ (witnessBudget a q) := by
    intro D _ sep
    apply witness_count w h (fun i ↦ A i ∪ B i) wit D
    intro i hi j hj ne
    have no := Set.disjoint_left.mp (sep hi hj ne)
    refine disjoint_union_left.mpr ⟨disjoint_union_right.mpr ⟨?_,d.mono (ok i).2.2 (ok' j).2.2⟩,
      disjoint_union_right.mpr ⟨d.symm.mono (ok' i).2.2 (ok j).2.2,?_⟩⟩
    · refine disjoint_left.mpr fun k x y ↦ ?_
      let p : X := ⟨k,(ok i).2.2 x⟩
      exact no (a := Sum.inl p) (.inl ⟨p,(left i p).mpr x,rfl⟩) (.inl ⟨p,(left j p).mpr y,rfl⟩)
    refine disjoint_left.mpr fun k x y ↦ ?_
    let p : Y := ⟨k,(ok' i).2.2 x⟩
    exact no (a := Sum.inr p) (.inr ⟨p,(right i p).mpr x,rfl⟩) (.inr ⟨p,(right j p).mpr y,rfl⟩)
  obtain ⟨L,R,small,hit⟩ := Piercing.twoOrders l r u v _ lt uv cap
  refine ⟨L.toFinset.image Subtype.val ∪ R.toFinset.image Subtype.val,
    (card_union_le ..).trans ((Nat.add_le_add card_image_le card_image_le).trans ?_),?_⟩
  · simpa only [Set.toFinset_card,Set.fintypeCard_eq_ncard] using small
  intro i
  rcases hit i with ⟨z,m,t⟩|⟨z,m,t⟩
  · exact ⟨z.val,mem_union_left _ ((left i z).mp t),mem_union_left _
      (mem_image.mpr ⟨z,Set.mem_toFinset.mpr m,rfl⟩)⟩
  exact ⟨z.val,mem_union_right _ ((right i z).mp t),mem_union_right _
    (mem_image.mpr ⟨z,Set.mem_toFinset.mpr m,rfl⟩)⟩

end Tour
end GroupOptimization.GeneralDeltaIP.AstraWalks.Trails
