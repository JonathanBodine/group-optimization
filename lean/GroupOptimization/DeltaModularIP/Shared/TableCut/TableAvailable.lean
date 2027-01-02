import GroupOptimization.DeltaModularIP.Shared.Grid.Extract
import GroupOptimization.DeltaModularIP.Shared.TableCut.TableTags

/-! # Bounding the cost of every partition of the common columns -/

namespace GroupOptimization.DeltaModularIP.Shared.TableCut

open Module Binary Relations Mark

private theorem missing {E : Type} [Fintype E] {U : Space E} {S H : Set E}
    (full : Spans U (S ∪ H)) (D A : Set E) (cover : H ⊆ D ∪ A) :
    finrank (ZMod 2) U ≤ rk U (S ∪ D) + A.ncard := by
  obtain ⟨J,sub,same,eq⟩ := Grid.Maximum.basis U (S ∪ D) A
  have bound := Linking.mono U (Set.union_subset_union_right S cover)
  rw [← Set.union_assoc,← same,eq,show rk U (S ∪ H) = _ from full] at bound
  exact bound.trans (Nat.add_le_add_left (Set.ncard_le_ncard sub) _)

theorem converse :
    open Finset Matrix Function Cap Saturation in
    open scoped Classical in
    open Block in
    ∀ {E : Type} [Fintype E] (U : Space E) (P S T H : Set E) (m : ℕ),
      Shows U P S T m H → Lower U P S T m := by
  rintro E _ U P S T H m ⟨sub,ind,size,left,right⟩ D _
  have a := missing left D (H \ D) (fun i hi ↦ by
    by_cases h : i ∈ D
    · exact .inl h
    exact .inr ⟨hi,h⟩)
  have b := missing right (P \ D) (H ∩ D) (fun i hi ↦ by
    by_cases h : i ∈ D
    · exact .inr ⟨hi,h⟩
    exact .inl ⟨sub hi,h⟩)
  have := Set.ncard_inter_add_ncard_sdiff_eq_ncard H D
  unfold cost
  omega

theorem exactOrder :
    open Finset Matrix Function Cap Saturation in
    open scoped Classical in
    open Block in
    ∀ {E : Type} [Fintype E] (U : Space E) (P S T : Set E),
      Spans U (P ∪ S) → Spans U (P ∪ T) → ∃ m, MinimumOrder U P S T m := by
  intro E _ U P S T full _
  let F := {D : Set E | D ⊆ P}
  obtain ⟨D,sub,least⟩ := Set.exists_min_image F (cost U P S T) F.toFinite ⟨P,Set.Subset.rfl⟩
  have cover : P ∪ S ⊆ (S ∪ D) ∪ (T ∪ (P \ D)) := by
    rintro i (hi|hi)
    · by_cases h : i ∈ D
      · exact .inl (.inr h)
      exact .inr (.inr ⟨hi,h⟩)
    exact .inl (.inl hi)
  have bound : finrank (ZMod 2) U ≤ cost U P S T D := by
    rw [← show rk U (P ∪ S) = _ from full]
    exact (Linking.mono U cover).trans ((Nat.le_add_right _ _).trans
      (finrank_project_submodular U (S ∪ D) (T ∪ (P \ D))))
  refine ⟨cost U P S T D - finrank (ZMod 2) U,?_,D,sub,?_⟩
  · intro A ha
    rw [Nat.add_sub_of_le bound]
    exact least A ha
  exact (Nat.add_sub_of_le bound).symm

end GroupOptimization.DeltaModularIP.Shared.TableCut

/-! # Completing a linkage to a common set of spanning pins

After eliminating the free labels, the linking bound uses the rank of
the surviving labels. Extending one side by a relative basis preserves
that bound, since the increase in total rank is at most the increase
on the other side.
-/

namespace GroupOptimization.DeltaModularIP.Shared.TableCut

open Binary Relations Mark Module Grid Grid.Maximum

variable {E : Type} [Fintype E] {U : Space E} {P S T H : Set E} {m : ℕ}

private theorem empty_rank (U : Space E) : rk U ∅ = 0 :=
  Nat.eq_zero_of_le_zero (by simpa using Capacity.card U ∅)

private theorem start (lo : Lower U P S T m) :
    ∃ H ⊆ P, Attains U S T H m := by
  have bound : Linking.Bound U S T P ∅ m := by
    intro A C sa tc _ _ cover
    have left : S ∪ (P ∩ A) ⊆ A := Set.union_subset sa Set.inter_subset_right
    have right : T ∪ (P \ (P ∩ A)) ⊆ C := by
      refine Set.union_subset tc ?_
      exact fun _ hi ↦ (cover hi.1).resolve_left (fun ha ↦ hi.2 ⟨hi.1,ha⟩)
    have rank : rk U (S ∪ T ∪ (P ∪ ∅)) ≤ finrank (ZMod 2) U := finrank_project_le U _
    rw [empty_rank,add_zero,add_comm]
    exact (Nat.add_le_add_right rank m).trans ((lo _ Set.inter_subset_left).trans
      (Nat.add_le_add (Linking.mono U left) (Linking.mono U right)))
  obtain ⟨H,sub,h⟩ := bound.finish
  rw [Set.union_empty] at sub
  refine ⟨H,sub,?_⟩
  have ok := h (S ∪ H) (T ∪ H) Set.subset_union_left Set.subset_union_left
    Set.subset_union_right Set.subset_union_right (Set.empty_subset _)
  rwa [Set.empty_union] at ok

private theorem fill (full : Spans U (P ∪ S)) (sub : H ⊆ P) (att : Attains U S T H m) :
    ∃ J ⊆ P, H ⊆ J ∧ Attains U S T J m ∧ Spans U (S ∪ J) := by
  obtain ⟨A,inside,eq,inc⟩ := basis U (S ∪ H) P
  refine ⟨H ∪ A,Set.union_subset sub inside,Set.subset_union_left,?_,?_⟩
  · have pins := (Capacity.subadd U H A).trans (Nat.add_le_add_left (Capacity.card U A) _)
    have gain := rank_gain U A (show T ∪ H ⊆ S ∪ T ∪ H from
      Set.union_subset_union_left _ Set.subset_union_right)
    unfold Attains at *
    rw [← Set.union_assoc,← Set.union_assoc S,← Set.union_assoc T]
    omega
  unfold Spans at *
  rw [← Set.union_assoc,eq,Set.union_assoc,Set.union_eq_self_of_subset_left sub,
    Set.union_comm,full]

theorem expose :
    open Finset Matrix Function Cap Saturation in
    open scoped Classical in
    open Block in
    ∀ {E : Type} [Fintype E] (U : Space E) (P S T : Set E) (m : ℕ),
      Spans U (P ∪ S) → Spans U (P ∪ T) → MinimumOrder U P S T m →
        ∃ H, Shows U P S T m H := by
  rintro E _ U P S T m left right ⟨lo,D,sub,tight⟩
  obtain ⟨H,inside,att⟩ := start lo
  obtain ⟨J,js,_,att',sj⟩ := fill left inside att
  obtain ⟨L,ls,jl,ok,tl⟩ := fill right js att'.swap
  obtain ⟨B,bs,span,ind⟩ := basis U ∅ L
  simp only [Set.empty_union] at span ind
  rw [empty_rank,zero_add] at ind
  have sl : Spans U (S ∪ L) := by
    refine le_antisymm (finrank_project_le U _) ?_
    exact sj.ge.trans (Linking.mono U (Set.union_subset_union_right _ jl))
  have keep (X : Set E) (h : Spans U (X ∪ L)) : Spans U (X ∪ B) := by
    have gain := rank_gain U X bs
    rw [Set.union_comm L,Set.union_comm B,span] at gain
    unfold Spans at *
    exact le_antisymm (finrank_project_le U _) (by omega)
  have total : Spans U (T ∪ S ∪ L) := by
    refine le_antisymm (finrank_project_le U _) ?_
    exact sl.ge.trans (Linking.mono U (Set.union_subset_union_left _ Set.subset_union_right))
  unfold Attains at ok
  rw [show rk U (T ∪ S ∪ L) = _ from total,show rk U (T ∪ L) = _ from tl,
    show rk U (S ∪ L) = _ from sl] at ok
  have showB : Shows U P S T (finrank (ZMod 2) U - rk U B) B :=
    ⟨bs.trans ls,ind,by omega,keep _ sl,keep _ tl⟩
  have limit := converse U P S T B _ showB D sub
  rw [tight] at limit
  exact ⟨B,by rwa [show m = finrank (ZMod 2) U - rk U B by omega]⟩

end GroupOptimization.DeltaModularIP.Shared.TableCut

/-! # Terminal witnesses and the kernel of the physical pins -/

namespace GroupOptimization.DeltaModularIP.Shared.TableCut

open Binary Module Relations Mark Block

/-- Extend the same physical pins to a basis from each list of demands.
Both extensions have size equal to the rank left after pinning. -/
theorem witnesses :
    open Finset Matrix Function Cap Saturation in
    open scoped Classical in
    ∀ {E : Type} [Fintype E] (U : Space E) (P S T H : Set E) (m : ℕ),
      Shows U P S T m H →
        ∃ A ⊆ S, ∃ B ⊆ T, A.ncard = m ∧ B.ncard = m ∧ Shows U P A B m H := by
  rintro E _ U P S T H m ⟨sub,ind,rank,left,right⟩
  have choose (D : Set E) (span : Spans U (D ∪ H)) :
      ∃ A ⊆ D, A.ncard = m ∧ Spans U (A ∪ H) := by
    obtain ⟨A,hA,same,count⟩ := Grid.Maximum.basis U H D
    unfold Spans at span ⊢
    rw [Set.union_comm D H] at span
    refine ⟨A,hA,Nat.add_left_cancel (count.symm.trans ((same.trans span).trans rank.symm)),?_⟩
    rw [Set.union_comm A H,same,span]
  obtain ⟨A,ha,num,sa⟩ := choose S left
  obtain ⟨B,hb,count,sb⟩ := choose T right
  exact ⟨A,ha,B,hb,num,count,sub,ind,rank,sa,sb⟩

/-- Each demand list still spans after the physical pins are set to zero. -/
theorem kernel :
    open Finset Matrix Function Cap Saturation in
    open scoped Classical in
    ∀ {E : Type} [Fintype E] (U : Space E) (P S T H : Set E) (m : ℕ),
      Shows U P S T m H →
        finrank (ZMod 2) (center U H) = m ∧ Spans (center U H) S ∧ Spans (center U H) T := by
  rintro E _ U P S T H m ⟨_,_,rank,left,right⟩
  have dim : rk U H + finrank (ZMod 2) (center U H) = finrank (ZMod 2) U :=
    finrank_map_add_finrank_inf_ker U (restrictCoords (ZMod 2) H)
  have spans (D : Set E) (h : Spans U (D ∪ H)) : Spans (center U H) D := by
    unfold Spans at h ⊢
    apply Nat.add_right_cancel (m := rk U H)
    rw [Outside.pin_rank,h,add_comm,dim]
  exact ⟨Nat.add_left_cancel (dim.trans rank.symm),spans S left,spans T right⟩

end GroupOptimization.DeltaModularIP.Shared.TableCut

/-! # Maximizing the minimum cost of two allowed demand lists -/

namespace GroupOptimization.DeltaModularIP.Shared.TableCut

open Binary Relations Mark Module
open scoped Classical

variable {E : Type} [Fintype E] {U : Space E} {P S T A B : Set E} {m : ℕ}

private theorem spans_more (full : Spans U P) (S : Set E) : Spans U (P ∪ S) :=
  le_antisymm (finrank_project_le U _) (full.ge.trans (Linking.mono U Set.subset_union_left))

private theorem cost_mono (U : Space E) (P D : Set E) (sa : S ⊆ A) (tb : T ⊆ B) :
    cost U P S T D ≤ cost U P A B D :=
  Nat.add_le_add (Linking.mono U (Set.union_subset_union_left _ sa))
    (Linking.mono U (Set.union_subset_union_left _ tb))

theorem best :
    open Finset Matrix Function Cap Saturation in
    open Block in
    ∀ {E : Type} [Fintype E] (U : Space E) (P : Set E) (allow : Set E → Set E → Prop),
      Spans U P → allow ∅ ∅ →
      (∀ A B, allow A B → ∀ S ⊆ A, ∀ T ⊆ B, allow S T) →
        ∃ S T m, Record U P allow S T m := by
  intro E _ U P allow full empty closed
  choose order minimum using fun p : Set E × Set E ↦
    exactOrder U P p.1 p.2 (spans_more full _) (spans_more full _)
  let F := {p : Set E × Set E | allow p.1 p.2}
  obtain ⟨⟨A,B⟩,ok,top⟩ := Set.exists_max_image F order F.toFinite ⟨(∅,∅),empty⟩
  let m := order (A,B)
  obtain ⟨H,shows⟩ := expose U P A B m (spans_more full _) (spans_more full _) (minimum (A,B))
  obtain ⟨S,sa,T,tb,ms,mt,shrink⟩ := witnesses U P A B H m shows
  have lower := converse U P S T H m shrink
  refine ⟨S,T,m,closed A B ok S sa T tb,ms,mt,⟨lower,?_⟩,?_⟩
  · obtain ⟨D,sub,eq⟩ := (minimum (A,B)).2
    exact ⟨D,sub,le_antisymm ((cost_mono U P D sa tb).trans_eq eq) (lower D sub)⟩
  intro L R valid n bound
  obtain ⟨D,sub,eq⟩ := (minimum (L,R)).2
  exact (Nat.le_of_add_le_add_left ((bound D sub).trans_eq eq)).trans (top (L,R) valid)

theorem fullAssignment_of_demands (demands : (
    open Finset Matrix Function Cap Saturation in
    open Block in
    ∀ {E : Type} [Fintype E] (U : Space E) (P S T A B : Set E) (m : ℕ),
      Lower U P S T m →
      (∀ L ⊆ A, L.ncard ≤ 1 → ∀ R ⊆ B, R.ncard ≤ 1 → Accept U P S T m L R) →
        Accept U P S T m A B)) :
    open Finset Matrix Function Cap Saturation in
    open Block in
    ∀ {E : Type} [Fintype E] (U : Space E) (P S T A B : Set E)
      (allow : Set E → Set E → Prop) (m : ℕ),
        Spans U P → Record U P allow S T m →
        (∀ L ⊆ A, L.ncard ≤ 1 → ∀ R ⊆ B, R.ncard ≤ 1 → allow (S ∪ L) (T ∪ R)) →
          Accept U P S T m A B := by
  rintro E _ U P S T A B allow m _ ⟨_,_,_,⟨lower,_⟩,top⟩ valid
  apply demands U P S T A B m lower
  intro L la left R rb right
  by_contra miss
  apply Nat.not_succ_le_self m
  apply top (S ∪ L) (T ∪ R) (valid L la left R rb right)
  intro D sub
  have le := (lower D sub).trans (cost_mono U P D (Set.subset_union_left (t := L))
    (Set.subset_union_left (t := R)))
  have ne : cost U P (S ∪ L) (T ∪ R) D ≠ finrank (ZMod 2) U + m :=
    fun eq ↦ miss ⟨D,sub,eq⟩
  omega

end GroupOptimization.DeltaModularIP.Shared.TableCut

/-! # Realizing accepted assignments as minimum cuts in the pool -/

namespace GroupOptimization.DeltaModularIP.Shared.TableCut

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

theorem available :
    open Finset Matrix Function Cap Saturation in
    open scoped Classical in
    ∀ {E I : Type} [Fintype E] (U : Space E) (P S T R : Set E) (m : ℕ) (s : I → Set E),
      Family U P S T R m s → Bands (keep U (pool P S T R s)) S (T ∪ R) m s := by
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

end GroupOptimization.DeltaModularIP.Shared.TableCut

/-! # Uncrossing cuts with extra demands on both sides

The two unions of labels coincide with the corresponding unions of
shores, but the new intersections can be smaller when labels play
several roles. Rank monotonicity gives the needed inequality.
-/

namespace GroupOptimization.DeltaModularIP.Shared.TableCut

open Binary Relations Mark Module

variable {E : Type} [Fintype E] {U : Space E} {P S T D : Set E} {m : ℕ}

private theorem rank_bound (U : Space E) (A B X Y : Set E)
    (large : X ⊆ A ∪ B) (small : Y ⊆ A ∩ B) :
    rk U X + rk U Y ≤ rk U A + rk U B :=
  (Nat.add_le_add (Linking.mono U large) (Linking.mono U small)).trans
    (finrank_project_submodular U A B)

private theorem demand_bound (lower : Lower U P S T m) (L R : Set E) (sub : D ⊆ P) :
    finrank (ZMod 2) U + m ≤ cost U P (S ∪ L) (T ∪ R) D := by
  apply (lower D sub).trans
  exact Nat.add_le_add (Linking.mono U (Set.union_subset_union_left _ Set.subset_union_left))
    (Linking.mono U (Set.union_subset_union_left _ Set.subset_union_left))

theorem uncross :
    open Finset Matrix Function Cap Saturation in
    open scoped Classical in
    open Block in
    ∀ {E : Type} [Fintype E] (U : Space E) (P S T : Set E) (m : ℕ),
      Lower U P S T m → ∀ L R L' R' D D',
        Tight U P (S ∪ L) (T ∪ R) m D → Tight U P (S ∪ L') (T ∪ R') m D' →
          Tight U P (S ∪ (L ∪ L')) (T ∪ (R ∩ R')) m (D ∪ D') ∧
          Tight U P (S ∪ (L ∩ L')) (T ∪ (R ∪ R')) m (D ∩ D') := by
  rintro E _ U P S T m lower L R L' R' D D' ⟨sub,eq⟩ ⟨sub',eq'⟩
  have un := Set.union_subset sub sub'
  have both : D ∩ D' ⊆ P := Set.inter_subset_left.trans sub
  have x := demand_bound lower (L ∪ L') (R ∩ R') un
  have y := demand_bound lower (L ∩ L') (R ∪ R') both
  have a := rank_bound U (S ∪ L ∪ D) (S ∪ L' ∪ D')
    (S ∪ (L ∪ L') ∪ (D ∪ D')) (S ∪ (L ∩ L') ∪ (D ∩ D'))
    (by grind) (by grind)
  have b := rank_bound U (T ∪ R ∪ (P \ D)) (T ∪ R' ∪ (P \ D'))
    (T ∪ (R ∪ R') ∪ (P \ (D ∩ D'))) (T ∪ (R ∩ R') ∪ (P \ (D ∪ D')))
    (by grind) (by grind)
  refine ⟨⟨un,?_⟩,⟨both,?_⟩⟩ <;> unfold cost at x y eq eq' ⊢ <;> omega

/-- A family containing the empty and singleton demands and closed under
unions contains every finite demand set. -/
private theorem grow (F : Set E → Prop) (join : ∀ A B, F A → F B → F (A ∪ B))
    (D : Set E) (small : ∀ J ⊆ D, J.ncard ≤ 1 → F J) : F D := by
  induction D, Set.toFinite D using Set.Finite.induction_on with
  | empty => exact small _ Set.Subset.rfl (by simp)
  | @insert i D _ _ ih =>
    have one := small {i} (Set.singleton_subset_iff.mpr (Set.mem_insert i D)) (by simp)
    have rest := ih (fun J sub ↦ small J (sub.trans (Set.subset_insert i D)))
    rw [Set.insert_eq]
    exact join _ _ one rest

theorem allDemands :
    open Finset Matrix Function Cap Saturation in
    open scoped Classical in
    open Block in
    ∀ {E : Type} [Fintype E] (U : Space E) (P S T A B : Set E) (m : ℕ),
      Lower U P S T m →
      (∀ L ⊆ A, L.ncard ≤ 1 → ∀ R ⊆ B, R.ncard ≤ 1 → Accept U P S T m L R) →
        Accept U P S T m A B := by
  intro E _ U P S T A B m lower small
  refine grow (fun L ↦ Accept U P S T m L B) ?_ A ?_
  · rintro L L' ⟨D,h⟩ ⟨D',h'⟩
    exact ⟨D ∪ D',by simpa only [Set.inter_self] using
      (uncross U P S T m lower L B L' B D D' h h').1⟩
  intro L sub le
  refine grow (Accept U P S T m L) ?_ B (small L sub le)
  rintro R R' ⟨D,h⟩ ⟨D',h'⟩
  exact ⟨D ∩ D',by simpa only [Set.inter_self] using
    (uncross U P S T m lower L R L R' D D' h h').2⟩

end GroupOptimization.DeltaModularIP.Shared.TableCut

/-! # Simultaneous attainment of all admissible singleton extensions -/

namespace GroupOptimization.DeltaModularIP.Shared.TableCut

theorem fullAssignment :
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open Relations Mark Block in
    ∀ {E : Type} [Fintype E] (U : Space E) (P S T A B : Set E)
      (allow : Set E → Set E → Prop) (m : ℕ),
        Spans U P → Record U P allow S T m →
        (∀ L ⊆ A, L.ncard ≤ 1 → ∀ R ⊆ B, R.ncard ≤ 1 → allow (S ∪ L) (T ∪ R)) →
          Accept U P S T m A B := fullAssignment_of_demands allDemands

end GroupOptimization.DeltaModularIP.Shared.TableCut

/-! # Independent projections in an interval of equal-order cuts -/

namespace GroupOptimization.DeltaModularIP.Shared.TableCut

open Binary Relations Mark Block
open scoped Classical

/-- Equality of the cut orders forces rank submodularity to be tight
on both shores, since its two nonnegative slacks sum to zero. -/
private theorem exact_rank {E : Type} [Fintype E] (U : Space E) (X Y : Set E) (m : ℕ)
    (hx : cutOrder U X = m) (hy : cutOrder U Y = m)
    (hu : cutOrder U (X ∪ Y) = m) (hi : cutOrder U (X ∩ Y) = m) :
    rk U X + rk U Y = rk U (X ∪ Y) + rk U (X ∩ Y) := by
  have := finrank_project_submodular U X Y
  have opp := finrank_project_submodular U Xᶜ Yᶜ
  rw [← Set.compl_inter,← Set.compl_union] at opp
  have := cutOrder_add_finrank U X
  have := cutOrder_add_finrank U Y
  have := cutOrder_add_finrank U (X ∪ Y)
  have := cutOrder_add_finrank U (X ∩ Y)
  unfold rk
  omega

theorem intervals :
    open Finset Matrix Module Function Cap Saturation in
    ∀ {E : Type} [Fintype E] (U : Space E) (A D R : Set E) (m : ℕ),
      A ⊆ D → R ⊆ D \ A → cutOrder U A = m → cutOrder U D = m →
      cutOrder U (A ∪ R) = m → cutOrder U (D \ R) = m →
        rk (center U A) R + rk (center U A) ((D \ A) \ R) = rk (center U A) (D \ A) := by
  intro E _ U A D R m sub inside base top left right
  have un : (A ∪ R) ∪ (D \ R) = D := by grind
  have both : (A ∪ R) ∩ (D \ R) = A := by grind
  have ranks := exact_rank U _ _ m left right (un.symm ▸ top) (by rw [both,base])
  rw [un,both] at ranks
  have a := Outside.pin_rank U A R
  have b := Outside.pin_rank U A ((D \ A) \ R)
  have c := Outside.pin_rank U A (D \ A)
  rw [Set.union_comm] at a
  rw [show (D \ A) \ R ∪ A = D \ R by grind] at b
  rw [show D \ A ∪ A = D by grind] at c
  omega

/-- When the two parts have additive rank, pinning the second does
not reduce the projection on the first. Lift there to retain the
prescribed values on the first part and zero out the second. -/
theorem parts {E : Type} [Fintype E] (U : Space E) (D R : Set E) (sub : R ⊆ D)
    (eq : rk U R + rk U (D \ R) = rk U D) (x : Relations.Bits E) (hx : x ∈ U) :
    ∃ y ∈ U, Set.EqOn (R.indicator x) y D := by
  have pin := Outside.pin_rank U (D \ R) R
  rw [show R ∪ (D \ R) = D by grind] at pin
  have same : project (center U (D \ R)) R = project U R :=
    Submodule.eq_of_le_of_finrank_eq (project_mono inf_le_left _)
      (Nat.add_right_cancel (pin.trans eq.symm))
  have mem : restrictCoords (ZMod 2) R x ∈ project (center U (D \ R)) R := by
    rw [same]
    exact mem_project.mpr ⟨x,hx,rfl⟩
  obtain ⟨y,⟨hy,hz⟩,read⟩ := mem_project.mp mem
  refine ⟨y,hy,?_⟩
  intro i hi
  by_cases hit : i ∈ R
  · rw [Set.indicator_of_mem hit]
    exact (congrFun read ⟨i,hit⟩).symm
  rw [Set.indicator_of_notMem hit]
  exact (congrFun (LinearMap.mem_ker.mp hz) ⟨i,hi,hit⟩).symm

end GroupOptimization.DeltaModularIP.Shared.TableCut

/-! # Coordinates in a table split at nested cuts -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.TableCut

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Mark Block

variable {E I M J : Type} {U W : Space E} {P S T A B C D L R H Q : Set E} {k m n : ℕ}

theorem middleWords :
    ∀ {E : Type} (U : Space E) (A D : Set E), A ⊆ D → ∀ x,
      x ∈ middle U A D ↔ (∃ a ∈ U, Set.EqOn x a A) ∧
        (∃ b ∈ U, Set.EqOn x b Dᶜ) ∧ (∃ c ∈ center U A, Set.EqOn x c (D \ A)) := by
  intro E U A D sub x
  rw [middle,isolate,mem_cutSum,mem_project,mem_sectionSpace,compl_compl]
  constructor
  · rintro ⟨⟨y,hy,left⟩,z,hz,zero,right⟩
    obtain ⟨a,ha,ya⟩ := mem_project.mp (mem_cutSum.mp hy).1
    obtain ⟨c,hc,zc⟩ := mem_project.mp (mem_cutSum.mp hz).1
    obtain ⟨b,hb,zb⟩ := mem_project.mp (mem_cutSum.mp hz).2
    refine ⟨⟨a,ha,fun i h ↦ (congrFun left ⟨i,h⟩).symm.trans
        (congrFun ya ⟨i,sub h⟩).symm⟩,
      ⟨b,hb,fun i h ↦ (congrFun right ⟨i,fun ha ↦ h (sub ha)⟩).symm.trans
        (congrFun zb ⟨i,h⟩).symm⟩,
      c,Wing.mem_center_iff.mpr ⟨hc,fun i h ↦ (congrFun zc ⟨i,sub h⟩).trans
        (congrFun zero ⟨i,h⟩)⟩,fun i h ↦
        (congrFun right ⟨i,h.2⟩).symm.trans (congrFun zc ⟨i,h.1⟩).symm⟩
  rintro ⟨⟨a,ha,xa⟩,⟨b,hb,xb⟩,c,hc,xc⟩
  obtain ⟨cu,cz⟩ := Wing.mem_center_iff.mp hc
  refine ⟨⟨a,le_cutSum_project _ _ ha,funext fun i ↦ (xa i.property).symm⟩,
    D.piecewise c b,mem_cutSum.mpr ⟨mem_project.mpr ⟨c,cu,?_⟩,
      mem_project.mpr ⟨b,hb,?_⟩⟩,?_,?_⟩
  · exact funext fun i ↦ (Set.piecewise_eq_of_mem D c b i.property).symm
  · exact funext fun i ↦ (Set.piecewise_eq_of_notMem D c b i.property).symm
  · exact funext fun i ↦ (Set.piecewise_eq_of_mem D c b (sub i.property)).trans (cz i i.property)
  funext i
  change D.piecewise c b i.val = x i.val
  by_cases h : i.val ∈ D
  · rw [Set.piecewise_eq_of_mem _ _ _ h,xc ⟨h,i.property⟩]
  rw [Set.piecewise_eq_of_notMem _ _ _ h,xb h]

end GroupOptimization.DeltaModularIP.Shared.TableCut

end

/-! # A nested minimum-cut interval gives independent middle blocks -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.TableCut

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Mark Block

variable {E I M J : Type} {U W : Space E} {P S T A B C D L R H Q : Set E} {k m n : ℕ}

theorem middleClosed :
    ∀ {E I : Type} [Fintype E] (U : Space E) (m : ℕ) (s : I → Set E) (A D : Set E)
      (R : I → Set E), Pieces U m s A D R →
        ∀ i, ∀ x ∈ middle U A D, (R i).indicator x ∈ middle U A D := by
  intro E I _ U m s A D R h i x hx
  have inside : R i ⊆ D \ A := h.all ▸ Set.subset_iUnion R i
  obtain ⟨_,_,c,hc,same⟩ := (middleWords U A D h.base x).mp hx
  have add := intervals U A D (R i) m h.base inside h.order h.top (h.tight i).1 (h.tight i).2
  obtain ⟨y,hy,eq⟩ := parts (center U A) _ _ inside add c hc
  refine (middleWords U A D h.base _).mpr ⟨⟨0,U.zero_mem,?_⟩,⟨0,U.zero_mem,?_⟩,y,hy,?_⟩
  · exact fun _ hi ↦ Set.indicator_of_notMem (fun h ↦ (inside h).2 hi) _
  · exact fun _ hi ↦ Set.indicator_of_notMem (fun h ↦ hi (inside h).1) _
  intro j hj
  rw [← eq hj]
  by_cases hit : j ∈ R i
  · rw [Set.indicator_of_mem hit,Set.indicator_of_mem hit,same hj]
  rw [Set.indicator_of_notMem hit,Set.indicator_of_notMem hit]

end GroupOptimization.DeltaModularIP.Shared.TableCut

end

/-! # The cost of isolating the middle of two nested cuts -/

namespace GroupOptimization.DeltaModularIP.Shared.TableCut

open Binary Module Relations
open scoped Classical

variable {E : Type} {A D : Set E}

theorem project_separate (U : Space E) (sub : A ⊆ D) :
    project (separate U D) A = project U A := by
  apply le_antisymm _ (project_mono (le_cutSum_project U D) A)
  rintro _ ⟨x,hx,rfl⟩
  obtain ⟨y,hy,eq⟩ := mem_project.mp (mem_cutSum.mp hx).1
  exact ⟨y,hy,funext fun i ↦ congrFun eq ⟨i,sub i.property⟩⟩

variable [Fintype E]

theorem separate_order (U : Space E) (sub : A ⊆ D) :
    cutOrder (separate U D) A ≤ cutOrder U A := by
  have sec := Submodule.finrank_mono
    (sectionSpace_mono (show U ≤ separate U D from le_cutSum_project U D) A)
  have old := cutOrder_add_finrank_sectionSpace U A
  have new := cutOrder_add_finrank_sectionSpace (separate U D) A
  rw [project_separate U sub] at new
  omega

theorem separate_distance (U : Space E) (D : Set E) :
    distance U (separate U D) = cutOrder U D := by
  rw [separate,distance_of_le (le_cutSum_project U D),finrank_cutSum,cutOrder]

/-- Isolating a shore preserves total rank. Both spaces contain the
sum of the two supported sections. -/
theorem isolate_distance (U : Space E) (A : Set E) :
    distance U (isolate U A) ≤ cutOrder U A := by
  have sub : cutSum A (sectionSpace U A) (sectionSpace U Aᶜ) ≤ U ⊓ isolate U A := by
    refine le_inf (cutSum_sectionSpace_le U A) ?_
    intro x hx
    obtain ⟨left,right⟩ := mem_cutSum.mp hx
    exact mem_cutSum.mpr ⟨sectionSpace_le_project U A left,right⟩
  have common := Submodule.finrank_mono sub
  rw [finrank_cutSum] at common
  have gap := cutOrder_add_finrank_sectionSpace U A
  have total := finrank_sectionSpace_add_finrank_project U Aᶜ
  rw [compl_compl] at total
  have dim : finrank (ZMod 2) (isolate U A) = finrank (ZMod 2) U := by
    rw [isolate,finrank_cutSum,add_comm]
    exact total
  rw [distance,dim,max_self,Nat.sub_le_iff_le_add]
  linarith! only [common,gap,total]

theorem middleDistance :
    open Finset Matrix Function Cap Saturation in
    open Mark Block in
    ∀ {E : Type} [Fintype E] (U : Space E) (A D : Set E), A ⊆ D →
      distance U (middle U A D) ≤ cutOrder U A + cutOrder U D := by
  intro E _ U A D sub
  rw [middle,add_comm]
  exact (distance_triangle U (separate U D) _).trans
    (Nat.add_le_add (separate_distance U D).le
      ((isolate_distance _ _).trans (separate_order U sub)))

end GroupOptimization.DeltaModularIP.Shared.TableCut
