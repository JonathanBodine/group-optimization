import GeneralDeltaChallenges.PortCutTest
import GeneralDeltaIP.TableExpose.Results
import GeneralDeltaIP.TableWitnesses.Results

/-! # From common pins to lower bounds and unions of demand lists -/

namespace GroupOptimization.GeneralDeltaIP.PortCut

open Binary Relations Mark TableCut PotentialTable

theorem lowerTest : LowerTest := by
  intro F V W _ _ T own X Y k full
  constructor
  · intro test A C m allowed lower
    have spans (S : Set (F ⊕ V)) : Spans T (physical F V ∪ S) :=
      le_antisymm (finrank_project_le T _) (full.ge.trans (Linking.mono T Set.subset_union_left))
    obtain ⟨n,opt⟩ := exactOrder T _ A C (spans A) (spans C)
    obtain ⟨H,pins⟩ := expose T _ A C n (spans A) (spans C) opt
    obtain ⟨A',ha,C',hc,sa,sc,shows⟩ := witnesses T _ _ _ H n pins
    have small := test A' C' H n
      ⟨⟨ha.trans allowed.1.1,fun u v hu hv ↦ allowed.1.2 u v (ha hu) (ha hv)⟩,
        hc.trans allowed.2⟩ sa sc shows
    obtain ⟨D,sub,eq⟩ := opt.2
    have le := lower D sub
    rw [eq] at le
    omega
  intro bound A C H m allowed _ _ pins
  exact bound A C m allowed (converse T _ _ _ H m pins)

/-- Restricting the right list loses at most one unit of cost per deleted demand. -/
private theorem reduce {E : Type} [Fintype E] {U : Space E} {P A C : Set E}
    (lower : Lower U P A C C.ncard) (S : Set E) :
    Lower U P A (C ∩ S) (C ∩ S).ncard := by
  intro D sub
  have cover : C ∪ (P \ D) ⊆ (C ∩ S ∪ (P \ D)) ∪ (C \ S) := by
    rintro v (hv | hv)
    · by_cases hit : v ∈ S
      · exact .inl (.inl ⟨hv,hit⟩)
      exact .inr ⟨hv,hit⟩
    exact .inl (.inr hv)
  have rank := (Linking.mono U cover).trans
    ((Grid.Capacity.subadd U _ _).trans (Nat.add_le_add_left (Grid.Capacity.card U _) _))
  have bound := lower D sub
  have size := Set.ncard_inter_add_ncard_sdiff_eq_ncard C S
  unfold cost at bound ⊢
  omega

private theorem union_bound {E J : Type} [Finite E] [Fintype J] {k : ℕ}
    (S : J → Set E) (small : ∀ j, (S j).ncard ≤ k) (T : Set J) :
    (⋃ j ∈ T, S j).ncard ≤ T.ncard * k := by
  induction T, Set.toFinite T using Set.Finite.induction_on with
  | empty => simp
  | @insert j T hj _ ih =>
    rw [Set.biUnion_insert,Set.ncard_insert_of_notMem hj,Nat.succ_mul,add_comm (T.ncard * k)]
    exact (Set.ncard_union_le _ _).trans (Nat.add_le_add (small j) ih)

theorem unionTest : UnionTest := by
  intro F V W J _ _ _ T own X Y k full tests A C H m allowed _ card pins
  rw [← card] at pins ⊢
  have lower := converse T _ A C H _ pins
  let S (j : J) : Set (F ⊕ V) := C ∩ Sum.inr '' Y j
  have small (j : J) : (S j).ncard ≤ k :=
    (lowerTest T own X (Y j) k full).mp (tests j) A (S j) _
      ⟨allowed.1,Set.inter_subset_right⟩ (reduce lower _)
  have cover : C ⊆ ⋃ j ∈ Set.univ, S j := by
    intro v hv
    obtain ⟨x,hx,rfl⟩ := allowed.2 hv
    obtain ⟨j,hj⟩ := Set.mem_iUnion.mp hx
    exact Set.mem_biUnion (Set.mem_univ j) ⟨hv,Set.mem_image_of_mem _ hj⟩
  have bound := (Set.ncard_le_ncard cover).trans (union_bound S small Set.univ)
  rwa [Set.ncard_univ,Nat.card_eq_fintype_card] at bound

end GroupOptimization.GeneralDeltaIP.PortCut
