import GeneralDeltaIP.Paper2.TUPivotRun

/-! # Closed shores and the directed reachability test -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Paper.S2.PivotSearch

variable {r n : ℕ} {K : Type} [Field K] [DecidableEq K]
    {P U V : Chart K r n} {S : Family n} {A B X : Set (Fin n)}

def GraphClosed (Q : Query n) (X : Set (Fin n)) :=
  ∀ i ∈ X, ∀ j, Q.arc i j = true → j ∈ X

theorem reached_closed (Q : Query n) (A : Set (Fin n)) : GraphClosed Q (Q.reached A) := by
  rintro i ⟨u,hu,path⟩ j edge
  exact ⟨u,hu,path.tail edge⟩

theorem Query.subset {Q : Query n} (accept : Q.accepts A B) :
    A ⊆ Q.reached A ∧ B ⊆ (Q.reached A)ᶜ :=
  ⟨fun i hi ↦ ⟨i,.inl hi,.refl⟩,fun _ hi e ↦ Set.disjoint_left.mp accept e (.inl hi)⟩

theorem Query.of_closed {Q : Query n} (closed : GraphClosed Q X) (ha : A ⊆ X) (hb : B ⊆ Xᶜ)
    (src : (Q.sources : Set (Fin n)) ⊆ X) (tgt : (Q.targets : Set (Fin n)) ⊆ Xᶜ) :
    Q.accepts A B := by
  apply Set.disjoint_left.mpr
  rintro i ⟨u,hu,path⟩ hi
  apply (Set.union_subset hb tgt hi)
  clear hi
  induction path with
  | refl => exact Set.union_subset ha src hu
  | tail _ e ih => exact closed _ ih _ e

def graph (P : Chart K r n) (S : Family n) (p : Plan r n) (U V : Chart K r n) :=
  network S p P.base U.base V.base (support U).val (support V).val

theorem graph_arc {p : Plan r n} {i j : Fin n} :
    (graph P S p U V).arc i j = true ↔
      (∃ k, U.base k = i ∧ U.table k j ≠ 0) ∨
      (∃ k, V.base k = j ∧ V.table k i ≠ 0) ∨
      ∃ T ∈ S, i ∈ T ∧ j ∈ T := by
  simp [graph,network,support,Counted.dense,Counted.nz]

theorem graph_iff {p : Plan r n} :
    GraphClosed (graph P S p U V) X ↔ Closed U Xᶜ ∧ Closed V X ∧
      ∀ T ∈ S, (T : Set (Fin n)) ⊆ X ∨ (T : Set (Fin n)) ⊆ Xᶜ := by
  constructor
  · intro h
    refine ⟨?_,?_,?_⟩
    · intro i j hj nz hi
      exact hj (h _ hi j (graph_arc.mpr (.inl ⟨i,rfl,nz⟩)))
    · intro i j hj nz
      exact h _ hj _ (graph_arc.mpr (.inr (.inl ⟨i,rfl,nz⟩)))
    · intro T ht
      by_cases any : ∃ i ∈ T, i ∈ X
      · obtain ⟨i,hi,hx⟩ := any
        exact .inl fun j hj ↦ h _ hx _ (graph_arc.mpr (.inr (.inr ⟨T,ht,hi,hj⟩)))
      exact .inr fun j hj hx ↦ any ⟨j,hj,hx⟩
  rintro ⟨left,right,whole⟩ i hi j arc
  rcases graph_arc.mp arc with ⟨k,rfl,nz⟩|⟨k,rfl,nz⟩|⟨T,ht,ti,tj⟩
  · exact Classical.byContradiction fun off ↦ left k j off nz hi
  · exact right k i hi nz
  · exact (whole T ht).elim (fun h ↦ h tj) (fun h ↦ (h ti hi).elim)

def combine (p q : List (Pivot r n)) : Plan r n :=
  p.map (Prod.mk true) ++ q.map (Prod.mk false)

@[simp] theorem combine_side (p q : List (Pivot r n)) :
    side (combine p q) true = p ∧ side (combine p q) false = q := by
  simp [side,combine,List.filter_map,Function.comp_def]

theorem combine_anchors {p q : List (Pivot r n)} (left : Across P Xᶜ p) (right : Across P X q)
    (S : Family n) (U V : Chart K r n) :
    let Q := graph P S (combine p q) U V
    (Q.sources : Set (Fin n)) ⊆ X ∧ (Q.targets : Set (Fin n)) ⊆ Xᶜ := by
  constructor
  · intro i hi
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hi)
    rcases List.mem_append.mp ha with hp|hq
    · obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hp
      exact Classical.byContradiction (left b hb).1
    · obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hq
      exact (right b hb).2
  intro i hi
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hi)
  rcases List.mem_append.mp ha with hp|hq
  · obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hp
    exact (left b hb).2
  · obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hq
    exact (right b hb).1

end GroupOptimization.GeneralDeltaIP.Paper.S2.PivotSearch
