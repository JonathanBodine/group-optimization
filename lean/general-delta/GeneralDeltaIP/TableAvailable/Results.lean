import GeneralDeltaChallenges.TablePool
import GeneralDeltaIP.WingCost.Basic
import GeneralDeltaIP.MarkLink.Step

/-! # Realizing accepted assignments as minimum cuts in the pool -/

namespace GroupOptimization.GeneralDeltaIP.TableCut

open Binary Relations Mark Module Block

variable {E I : Type} [Fintype E] {U : Space E} {P S T R : Set E} {m : ℕ} {s : I → Set E}

private theorem kept_rank (U : Space E) (D A : Set E) :
    rk (keep U D) A = rk U (A ∩ D) := by
  have eq : center (keep U D) A = center (keep U D) (A ∩ D) := by
    ext x
    rw [Wing.mem_center_iff,Wing.mem_center_iff]
    refine and_congr_right fun hx ↦ ⟨fun h e he ↦ h e he.1,?_⟩
    obtain ⟨y,_,rfl⟩ := Wing.mem_keep_iff.mp hx
    intro h e he
    by_cases hd : e ∈ D
    · exact h e ⟨he,hd⟩
    exact Set.indicator_of_notMem hd y
  have rank (B : Set E) : rk (keep U D) B + finrank (ZMod 2) (center (keep U D) B) =
      finrank (ZMod 2) (keep U D) :=
    finrank_map_add_finrank_inf_ker _ (restrictCoords (ZMod 2) B)
  have h := rank A
  rw [eq,← rank (A ∩ D)] at h
  rw [add_right_cancel h,rk,Wing.Cost.keep_project _ Set.inter_subset_right]
  rfl

private theorem order_pool (h : Family U P S T R m s) (A : Set E) :
    let D := pool P S T R s
    cutOrder (keep U D) A + finrank (ZMod 2) U = rk U (A ∩ D) + rk U (Aᶜ ∩ D) := by
  intro D
  have full : rk U D = finrank (ZMod 2) U :=
    le_antisymm (finrank_project_le U _) (h.spans.ge.trans (Linking.mono U Set.subset_union_left))
  have dim : finrank (ZMod 2) (keep U D) = finrank (ZMod 2) U := by
    rw [keep,finrank_cutSum,finrank_bot,add_zero]
    exact full
  rw [← kept_rank,← kept_rank,← dim]
  exact cutOrder_add_finrank _ _

private theorem connected (h : Family U P S T R m s) :
    Grid.Connects (keep U (pool P S T R s)) S (T ∪ R) m := by
  intro A sa off
  have l : S ∪ (P ∩ A) ⊆ A ∩ pool P S T R s := by
    rintro e (hs|⟨hp,ha⟩)
    · exact ⟨sa hs,.inr (.inl (.inl (.inl hs)))⟩
    exact ⟨ha,.inl hp⟩
  have r : T ∪ (P \ (P ∩ A)) ⊆ Aᶜ ∩ pool P S T R s := by
    rintro e (ht|⟨hp,no⟩)
    · exact ⟨fun ha ↦ Set.disjoint_left.mp off ha (.inl ht),.inr (.inl (.inl (.inr ht)))⟩
    exact ⟨fun ha ↦ no ⟨hp,ha⟩,.inl hp⟩
  have lo := (h.lo _ Set.inter_subset_left).trans
    (Nat.add_le_add (Linking.mono U l) (Linking.mono U r))
  rw [← order_pool h A,add_comm] at lo
  exact Nat.le_of_add_le_add_right lo

private theorem accepted (h : Family U P S T R m s) (L Z : Set E)
    (split : (⋃ i, s i) = L ∪ Z) (sep : Disjoint L Z)
    (ok : Accept U P S T m L (R ∪ Z)) :
    ∃ A ∈ optimum (keep U (pool P S T R s)) S (T ∪ R) m, L ⊆ A ∧ Disjoint A Z := by
  obtain ⟨D,sub,price⟩ := ok
  let A := (S ∪ L) ∪ D
  have left : S ⊆ A := Set.subset_union_left.trans Set.subset_union_left
  have free := h.free
  have rest := h.rest
  rw [split] at free rest
  have off : Disjoint A (T ∪ R) := by
    apply Set.disjoint_left.mpr
    rintro e ((hs|hl)|hd) ht
    · exact Set.disjoint_left.mp h.left hs ht
    · exact Set.disjoint_left.mp rest (.inl hl) (ht.imp_left Or.inr)
    exact Set.disjoint_left.mp free (sub hd) (.inl (ht.imp_left Or.inr))
  have avoid : Disjoint A Z := by
    apply Set.disjoint_left.mpr
    rintro e ((hs|hl)|hd) hz
    · exact Set.disjoint_left.mp rest (.inr hz) (.inl (.inl hs))
    · exact Set.disjoint_left.mp sep hl hz
    exact Set.disjoint_left.mp free (sub hd) (.inr (.inr hz))
  refine ⟨A,⟨left,off,le_antisymm ?_ (connected h _ left off)⟩,
    Set.subset_union_right.trans Set.subset_union_left,avoid⟩
  have cover : Aᶜ ∩ pool P S T R s ⊆ T ∪ (R ∪ Z) ∪ (P \ D) := by
    rw [pool,split]
    rintro e ⟨out,hp|(((hs|ht)|hr)|(hl|hz))⟩
    · exact .inr ⟨hp,fun hd ↦ out (.inr hd)⟩
    · exact (out (left hs)).elim
    · exact .inl (.inl ht)
    · exact .inl (.inr (.inl hr))
    · exact (out (.inl (.inr hl))).elim
    exact .inl (.inr (.inr hz))
  have bound := Nat.add_le_add (Linking.mono U
    (show A ∩ pool P S T R s ⊆ A from Set.inter_subset_left)) (Linking.mono U cover)
  rw [← order_pool h A] at bound
  unfold cost at price
  exact Nat.le_of_add_le_add_right (bound.trans_eq (price.trans (add_comm _ _)))

theorem available : Available := by
  intro E I _ U P S T R m s h
  refine ⟨connected h,?_,?_⟩
  · obtain ⟨A,opt,_,dis⟩ := accepted h ∅ (⋃ i, s i) (Set.empty_union _).symm
      (by simp) h.zero
    exact ⟨A,opt,fun i ↦ dis.mono_right (Set.subset_iUnion s i)⟩
  intro i
  let Z := ⋃ j, ⋃ (_ : j ≠ i), s j
  have incl (j) (ne : j ≠ i) : s j ⊆ Z :=
    fun _ hj ↦ Set.mem_iUnion.mpr ⟨j,Set.mem_iUnion.mpr ⟨ne,hj⟩⟩
  have split : (⋃ j, s j) = s i ∪ Z := by
    ext e
    constructor
    · intro he
      obtain ⟨j,hj⟩ := Set.mem_iUnion.mp he
      by_cases eq : j = i
      · exact .inl (eq ▸ hj)
      exact .inr (incl j eq hj)
    rintro (hi|hz)
    · exact Set.mem_iUnion.mpr ⟨i,hi⟩
    obtain ⟨j,hj⟩ := Set.mem_iUnion.mp hz
    exact Set.mem_iUnion.mpr ⟨j,(Set.mem_iUnion.mp hj).choose_spec⟩
  have sep : Disjoint (s i) Z := by
    refine Set.disjoint_left.mpr fun e hi hz ↦ ?_
    obtain ⟨j,hj⟩ := Set.mem_iUnion.mp hz
    obtain ⟨ne,mem⟩ := Set.mem_iUnion.mp hj
    exact Set.disjoint_left.mp (h.apart _ _ ne) mem hi
  obtain ⟨A,opt,sub,off⟩ := accepted h _ _ split sep (h.single i)
  exact ⟨A,opt,sub,fun j ne ↦ off.mono_right (incl j ne.symm)⟩

end GroupOptimization.GeneralDeltaIP.TableCut
