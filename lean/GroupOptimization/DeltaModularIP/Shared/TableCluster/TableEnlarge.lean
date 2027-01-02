import GroupOptimization.DeltaModularIP.Shared.TableCluster.TableCommon
import GroupOptimization.DeltaModularIP.Shared.TableEdit.TableSection

/-! # Assigning untouched mark clusters to the two sides of a cut -/

namespace GroupOptimization.DeltaModularIP.Shared.TableCluster

open TableCut Relations
open scoped Classical

variable {E W : Type} {P S T A B : Set E} {s : W → Set E} {L D : Set W} {i : W} {e : E}

private theorem cluster_eq (layout : Layout P s) {j : W} (hi : e ∈ s i) (hj : e ∈ s j) :
    i = j := by
  by_contra ne
  exact Set.disjoint_left.mp (layout.apart i j ne) hi hj

private theorem group_mem (h : e ∈ group s L D i) : i ∈ L ∧ i ∉ D ∧ e ∈ s i := by
  unfold group at h
  split at h
  · rename_i good
    exact ⟨good.1,good.2,h⟩
  exact h.elim

private theorem right_mem (h : e ∈ right s L D) : ∃ i, i ∉ L ∧ i ∉ D ∧ e ∈ s i := by
  obtain ⟨i,hi,mem⟩ := Set.mem_iUnion₂.mp h
  exact ⟨i,fun yes ↦ hi (.inl yes),fun yes ↦ hi (.inr yes),mem⟩

/-- The two lists can each grow by one mark if the new clusters are
untouched and disjoint from one another. -/
private theorem add_marks [Fintype E] {X : Set W} (layout : Layout P s)
    (old : Allowed s L S T)
    (left : ∀ e ∈ A, ∃ i, i ∈ X ∧ i ∈ L ∧ i ∉ touched s S T ∧ e ∈ s i)
    (right : ∀ e ∈ B, ∃ i, i ∉ X ∧ i ∉ touched s S T ∧ e ∈ s i)
    (smallA : A.ncard ≤ 1) (smallB : B.ncard ≤ 1) : Allowed s L (S ∪ A) (T ∪ B) := by
  refine ⟨Set.union_subset old.1 ?_,Set.union_subset old.2.1 ?_,Set.disjoint_left.mpr ?_,?_⟩
  · intro e he
    obtain ⟨i,_,hi,_,mem⟩ := left e he
    exact Set.mem_iUnion₂.mpr ⟨i,hi,mem⟩
  · intro e he
    obtain ⟨i,_,_,mem⟩ := right e he
    exact Set.mem_iUnion.mpr ⟨i,mem⟩
  · rintro e (hs|ha) (ht|hb)
    · exact Set.disjoint_left.mp old.2.2.1 hs ht
    · obtain ⟨i,_,fresh,mem⟩ := right e hb
      exact fresh ⟨e,.inl hs,mem⟩
    · obtain ⟨i,_,_,fresh,mem⟩ := left e ha
      exact fresh ⟨e,.inr ht,mem⟩
    obtain ⟨i,hi,_,_,mem⟩ := left e ha
    obtain ⟨j,hj,_,mem'⟩ := right e hb
    exact hj (cluster_eq layout mem mem' ▸ hi)
  intro i
  have la (e) (ha : e ∈ A) (mem : e ∈ s i) : i ∈ X ∧ i ∉ touched s S T := by
    obtain ⟨j,hj,_,fresh,mem'⟩ := left e ha
    obtain rfl := cluster_eq layout mem mem'
    exact ⟨hj,fresh⟩
  have rb (e) (hb : e ∈ B) (mem : e ∈ s i) : i ∉ X ∧ i ∉ touched s S T := by
    obtain ⟨j,hj,fresh,mem'⟩ := right e hb
    obtain rfl := cluster_eq layout mem mem'
    exact ⟨hj,fresh⟩
  by_cases hit : i ∈ touched s S T
  · refine le_trans (Set.ncard_le_ncard ?_) (old.2.2.2 i)
    rintro e ⟨(hs|ha)|(ht|hb),mem⟩
    · exact ⟨.inl hs,mem⟩
    · exact ((la e ha mem).2 hit).elim
    · exact ⟨.inr ht,mem⟩
    exact ((rb e hb mem).2 hit).elim
  have fresh : (S ∪ A ∪ (T ∪ B)) ∩ s i ⊆ (A ∩ s i) ∪ (B ∩ s i) := by
    rintro e ⟨(hs|ha)|(ht|hb),mem⟩
    · exact (hit ⟨e,.inl hs,mem⟩).elim
    · exact .inl ⟨ha,mem⟩
    · exact (hit ⟨e,.inr ht,mem⟩).elim
    exact .inr ⟨hb,mem⟩
  by_cases side : i ∈ X
  · refine le_trans (Set.ncard_le_ncard (fresh.trans ?_)) smallA
    exact fun e he ↦ he.elim And.left fun h ↦ ((rb e h.1 h.2).1 side).elim
  refine le_trans (Set.ncard_le_ncard (fresh.trans ?_)) smallB
  exact fun e he ↦ he.elim (fun h ↦ (side (la e h.1 h.2).1).elim) And.left

theorem enlarge :
    open Finset Matrix Module Binary Function Cap Saturation in
    open TableEdit in
    ∀ {E W : Type} [Fintype E] (U : Space E) (P S T : Set E)
      (s : W → Set E) (L : Set W) (m : ℕ),
      Spans U P → Layout P s → Record U P (Allowed s L) S T m →
        let D := touched s S T
        TableCut.Family U P S T (right s L D) m (group s L D) := by
  intro E W _ U P S T s L m span layout record D
  have old := record.1
  have marks : S ∪ T ⊆ ⋃ i, s i := by
    refine Set.union_subset ?_ old.2.1
    intro e he
    obtain ⟨i,_,mem⟩ := Set.mem_iUnion₂.mp (old.1 he)
    exact Set.mem_iUnion.mpr ⟨i,mem⟩
  have grouped (e) (h : e ∈ ⋃ i, group s L D i) : ∃ i, i ∈ L ∧ i ∉ D ∧ e ∈ s i := by
    obtain ⟨i,hi⟩ := Set.mem_iUnion.mp h
    exact ⟨i,group_mem hi⟩
  refine ⟨span,record.2.2.2.1.1,Set.disjoint_left.mpr ?_,layout.privateMarks.mono_right ?_,
    Set.disjoint_left.mpr ?_,?_,?_,?_⟩
  · rintro e he (ht|hr)
    · exact Set.disjoint_left.mp old.2.2.1 he ht
    obtain ⟨i,_,fresh,mem⟩ := right_mem hr
    exact fresh ⟨e,.inl he,mem⟩
  · rintro e ((h|hr)|hg)
    · exact marks h
    · obtain ⟨i,_,_,mem⟩ := right_mem hr
      exact Set.mem_iUnion.mpr ⟨i,mem⟩
    obtain ⟨i,_,_,mem⟩ := grouped e hg
    exact Set.mem_iUnion.mpr ⟨i,mem⟩
  · intro e hg other
    obtain ⟨i,hi,fresh,mem⟩ := grouped e hg
    rcases other with h|hr
    · exact fresh ⟨e,h,mem⟩
    obtain ⟨j,hj,_,mem'⟩ := right_mem hr
    exact hj (cluster_eq layout mem mem' ▸ hi)
  · intro i j ne
    exact (layout.apart i j ne).mono (fun _ h ↦ (group_mem h).2.2)
      (fun _ h ↦ (group_mem h).2.2)
  · apply fullAssignment U P S T _ _ _ m span record
    intro A ha sa B hb sb
    refine add_marks (X := ∅) layout old (fun _ h ↦ (ha h).elim) ?_ sa sb
    intro e he
    rcases hb he with hr|hg
    · obtain ⟨i,_,fresh,mem⟩ := right_mem hr
      exact ⟨i,Set.notMem_empty _,fresh,mem⟩
    obtain ⟨i,_,fresh,mem⟩ := grouped e hg
    exact ⟨i,Set.notMem_empty _,fresh,mem⟩
  intro i
  apply fullAssignment U P S T _ _ _ m span record
  intro A ha sa B hb sb
  refine add_marks (X := {i} ∩ L) layout old
    (fun _ h ↦ ⟨i,⟨rfl,(group_mem (ha h)).1⟩,group_mem (ha h)⟩) ?_ sa sb
  intro e he
  rcases hb he with hr|hg
  · obtain ⟨j,hj,fresh,mem⟩ := right_mem hr
    exact ⟨j,fun hit ↦ hj hit.2,fresh,mem⟩
  obtain ⟨j,ne,hj⟩ := Set.mem_iUnion₂.mp hg
  exact ⟨j,fun hit ↦ ne hit.1,(group_mem hj).2⟩

end GroupOptimization.DeltaModularIP.Shared.TableCluster

/-! # Selecting two lists of marks and counting their clusters -/

namespace GroupOptimization.DeltaModularIP.Shared.TableCluster

open TableCut Binary Function

/-- Removing demands preserves admissibility, so a maximizing record
exists. Its common spanning pins give the required bound on its order. -/
theorem select :
    open Finset Matrix Module Cap Saturation in
    open scoped Classical in
    open Relations TableEdit in
    ∀ {E W : Type} [Fintype E] (U : Space E) (P : Set E) (s : W → Set E)
      (L : Set W) (k : ℕ), Spans U P → Bounded U P s L k →
        ∃ S T m, Record U P (Allowed s L) S T m ∧ m ≤ k := by
  intro E W _ U P s L k full bound
  have empty : Allowed s L ∅ ∅ := by simp [Allowed]
  have closed (A B : Set E) (h : Allowed s L A B) (S : Set E) (sa : S ⊆ A)
      (T : Set E) (tb : T ⊆ B) : Allowed s L S T := by
    refine ⟨sa.trans h.1,tb.trans h.2.1,h.2.2.1.mono sa tb,fun i ↦ ?_⟩
    exact (Set.ncard_le_ncard (Set.inter_subset_inter (Set.union_subset_union sa tb)
      Set.Subset.rfl)).trans (h.2.2.2 i)
  obtain ⟨S,T,m,record⟩ := best U P (Allowed s L) full empty closed
  have spans (D : Set E) : Spans U (P ∪ D) :=
    le_antisymm (finrank_project_le U _) (full.ge.trans (Mark.Linking.mono U Set.subset_union_left))
  obtain ⟨H,pins⟩ := expose U P S T m (spans S) (spans T) record.2.2.2.1
  exact ⟨S,T,m,record,bound S T H m record.1 record.2.1 record.2.2.1 pins⟩

/-- Charge each touched cluster to a distinct mark from one of the lists. -/
theorem count :
    open Finset Matrix Module Cap Saturation in
    open scoped Classical in
    open Relations TableEdit in
    ∀ {E W : Type} [Fintype E] [Fintype W] (P S T : Set E) (s : W → Set E),
      Layout P s → (touched s S T).ncard ≤ S.ncard + T.ncard := by
  intro E W _ _ P S T s layout
  choose e hit using fun i : touched s S T ↦
    (show ∃ x, x ∈ (S ∪ T) ∩ s i.val from i.property)
  let mark : touched s S T → ↥(S ∪ T) := fun i ↦ ⟨e i,(hit i).1⟩
  have inj : Injective mark := by
    intro i j same
    apply Subtype.ext
    by_contra ne
    have eq : e i = e j := congrArg Subtype.val same
    exact Set.disjoint_left.mp (layout.apart _ _ ne) (hit i).2 (eq.symm ▸ (hit j).2)
  have le := Nat.card_le_card_of_injective mark inj
  rw [Nat.card_coe_set_eq,Nat.card_coe_set_eq] at le
  exact le.trans (Set.ncard_union_le _ _)

end GroupOptimization.DeltaModularIP.Shared.TableCluster

/-! # One cluster test with a bounded set of exceptions -/

namespace GroupOptimization.DeltaModularIP.Shared.TableCluster

open Binary TableEdit TableCut
open scoped Classical

theorem pivotSpan :
    open Finset Matrix Module Function Cap Saturation in
    open Relations in
    ∀ {E I : Type} [Fintype E] [Fintype I] (p : I → E) (f : Chart I E) (P : Set E),
      Identity p f → Set.range p ⊆ P → Spans (LinearMap.range f) P := by
  intro E I _ _ p f P identity inside
  have zero : LinearMap.range f ⊓ LinearMap.ker (restrictCoords (ZMod 2) P) = ⊥ := by
    apply eq_bot_iff.mpr
    rintro _ ⟨⟨x,rfl⟩,off⟩
    have eq : x = 0 := by
      funext i
      rw [← identity x i]
      exact congrFun (LinearMap.mem_ker.mp off) ⟨p i,inside (Set.mem_range_self i)⟩
    rw [Submodule.mem_bot,eq,map_zero]
  have rank := finrank_map_add_finrank_inf_ker (LinearMap.range f) (restrictCoords (ZMod 2) P)
  rw [zero,finrank_bot,add_zero] at rank
  exact rank

/-- The two alternatives for an untouched cluster are exactly the
individual groups and the common right side of the chart construction. -/
private theorem split_group {E W : Type} {s : W → Set E} {L D : Set W} {i : W} {e : E}
    (fresh : i ∉ D) (hit : e ∈ s i) :
    (i ∈ L ∧ e ∈ group s L D i) ∨ (i ∉ L ∧ e ∈ right s L D) := by
  by_cases h : i ∈ L
  · exact .inl ⟨h,by simpa [group,h,fresh] using hit⟩
  exact .inr ⟨h,Set.mem_iUnion₂.mpr ⟨i,fun bad ↦ bad.elim h fresh,hit⟩⟩

theorem oneTest :
    open Finset Matrix Module Function Cap Saturation in
    open Relations in
    ∀ {E I W : Type} [Fintype E] [Fintype I] [Fintype W]
      (p : I → E) (f : Chart I E) (P : Set E) (s : W → Set E) (L : Set W) (k : ℕ),
      Identity p f → Set.range p ⊆ P → Layout P s → Bounded (LinearMap.range f) P s L k →
        ∃ (D : Set W) (t : E → Option W) (g : Chart I E),
          D.ncard ≤ 2*k ∧ Assigned s L D t ∧ Identity p g ∧ loss f g ≤ 4*k ∧
            ∀ i e, e ∈ checked P s D → t (p i) ≠ t e → entry g i e = 0 := by
  intro E I W _ _ _ p f P s L k identity inside layout bounded
  have full := pivotSpan p f P identity inside
  obtain ⟨S,T,m,record,le⟩ := select _ P s L k full bounded
  let D := touched s S T
  have family := enlarge _ P S T s L m full layout record
  obtain ⟨t,g,groups,rest,keep,cost,obey⟩ :=
    chartCost f p P S T (right s L D) m (group s L D) identity inside family
  refine ⟨D,t,g,?_,?_,keep,cost.trans (Nat.mul_le_mul_left _ le),?_⟩
  · have bound := count P S T s layout
    rw [record.2.1,record.2.2.1] at bound
    exact bound.trans (by omega)
  · intro i fresh e hit
    rcases split_group (L := L) fresh hit with ⟨h,mem⟩|⟨h,mem⟩
    · simpa [desired,h] using groups i e mem
    simpa [desired,h] using rest e mem
  intro i e checked
  apply obey i e
  rcases checked with physical|mark
  · exact .inl physical
  obtain ⟨j,fresh,hit⟩ := Set.mem_iUnion₂.mp mark
  rcases split_group (L := L) (D := D) fresh hit with ⟨_,mem⟩|⟨_,mem⟩
  · exact .inr (.inr (Set.mem_iUnion.mpr ⟨j,mem⟩))
  exact .inr (.inl (.inr mem))

end GroupOptimization.DeltaModularIP.Shared.TableCluster

/-! # One edit respecting every surviving group test -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.TableCluster

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations TableEdit TableCut

variable {E I W J : Type} {U : Space E} {p : I → E} {P S T A B X Y : Set E}
    {k m n : ℕ} {s : W → Set E} {L D : Set W} {i : W} {f : Chart I E}

theorem allTests :
    ∀ {E I W J : Type} [Fintype E] [Fintype I] [Fintype W] [Fintype J]
      (p : I → E) (f : Chart I E) (P : Set E)
      (s : J → W → Set E) (L : J → Set W) (k : ℕ),
      Identity p f → Set.range p ⊆ P → (∀ j, Layout P (s j)) →
      (∀ j, Bounded (LinearMap.range f) P (s j) (L j) k) →
        ∃ (D : J → Set W) (t : E → J → Option W) (g : Chart I E),
          Identity p g ∧ loss f g ≤ mergeBudget (4*k) (Fintype.card J) ∧
          (∀ i, ∀ e ∈ P, entry g i e ≠ 0 → t (p i) = t e) ∧
          (∀ j, (D j).ncard ≤ 2*k) ∧
          ∀ j i, i ∉ D j → ∀ e ∈ s j i, ∀ r, entry g r e ≠ 0 →
            t (p r) j = desired (L j) i := by
  intro E I W J _ _ _ _ p f P s L k id pivots lay bound
  choose D t g few assigned _ fixed ok using
    fun j ↦ oneTest p f P (s j) (L j) k id pivots (lay j) (bound j)
  let X := fun j ↦ checked P (s j) (D j)
  have each (j) : ∃ g, loss f g ≤ 4*k ∧
      ∀ i e, Denied p X t j i e → entry g i e = 0 :=
    ⟨g j,fixed j,fun i e h ↦ ok j i e h.1 h.2⟩
  obtain ⟨h,ident,all,rank⟩ := TableEdit.merge p X t f (4*k) id each
  have same (j i e) (he : e ∈ X j) (nz : entry h i e ≠ 0) :
      t j (p i) = t j e := by
    by_contra ne
    exact nz (all j i e ⟨he,ne⟩)
  refine ⟨D,fun e j ↦ t j e,h,ident,rank,?_,few,?_⟩
  · exact fun i e he nz ↦ funext fun j ↦ same j i e (.inl he) nz
  intro j i live e he r nz
  exact (same j r e (.inr (Set.mem_iUnion₂.mpr ⟨i,live,he⟩)) nz).trans
    (assigned j i live e he)

end GroupOptimization.DeltaModularIP.Shared.TableCluster

end
