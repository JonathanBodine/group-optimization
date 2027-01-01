import GeneralDeltaIP.RouteMain.Results
import GeneralDeltaIP.RouteLargest.Results
import GeneralDeltaIP.SignedTwins.Results

/-!
# Extending routed branches to a partition of a connected graph
-/

noncomputable section

set_option autoImplicit false

namespace GroupOptimization.GeneralDeltaIP.Paper.S3

namespace Kp.Toggle

open Signed Routing Function
open Module (finrank)
open scoped Classical


variable {V I : Type} {G : Net V} {A B S R : Set V} {z x y : V}

/-- External adjacency, with the sign immaterial. -/
def touch (G : Net V) (A B : Set V) := ∃ b, Joins G A B b

theorem touch.symm (h : touch G A B) : touch G B A := by
  obtain ⟨b,u,hu,v,hv,e⟩ := h
  exact ⟨b,v,hv,u,hu,G.symm e⟩

theorem touch.mono (h : touch G A B) (a : A ⊆ S) (b : B ⊆ R) : touch G S R := by
  obtain ⟨c,u,hu,v,hv,e⟩ := h
  exact ⟨c,u,a hu,v,b hv,e⟩

theorem touch.join (h : touch G A B) (a : Connected G A) (b : Connected G B) :
    Connected G (A ∪ B) := by
  obtain ⟨_,e⟩ := h
  exact a.join b e

theorem conn_single (z : V) : Connected G {z} := by
  rintro x (rfl : x = z) y (rfl : y = x)
  exact Signed.Joined.refl (Set.mem_singleton _)

theorem traverse (h : Joined G S x y) (a : x ∈ A)
    (step : ∀ u ∈ A, ∀ v ∈ S, ∀ b, G.adj u v b → v ∈ A) : y ∈ A := by
  have walk := h.reaches
  clear h
  induction walk with
  | refl => exact a
  | tail _ edge ih =>
    obtain ⟨⟨b,e⟩,v⟩ := edge
    exact step _ ih _ v b e

theorem crossing (c : Connected G S) (hx : x ∈ S) (a : x ∈ A) (hy : y ∈ S) (b : y ∉ A) :
    touch G A (S \ A) := by
  by_contra h
  apply b
  apply traverse (c x hx y hy) a
  intro u hu v hv k e
  by_contra n
  exact h ⟨k,u,hu,v,⟨hv,n⟩,e⟩

/-- Grow disjoint connected seeds in any connected induced subgraph.
No adjacency between seeds is required. -/
theorem extend [Fintype V] [Fintype I] [Nonempty I] (c : Connected G S)
    (C : I → Set V) (ne : ∀ i, (C i).Nonempty) (sub : ∀ i, C i ⊆ S)
    (conn : ∀ i, Connected G (C i)) (apart : Pairwise fun i j ↦ Disjoint (C i) (C j)) :
    ∃ D : I → Set V, (∀ i, C i ⊆ D i) ∧ (∀ i, Connected G (D i)) ∧
      Pairwise (fun i j ↦ Disjoint (D i) (D j)) ∧ (⋃ i, D i) = S := by
  let good (D : I → Set V) := (∀ i, C i ⊆ D i) ∧ (∀ i, Connected G (D i)) ∧
      Pairwise (fun i j ↦ Disjoint (D i) (D j)) ∧ (∀ i, D i ⊆ S)
  let F := Finset.univ.filter good
  have fmem (D) : D ∈ F ↔ good D := by simp [F]
  obtain ⟨D,hD,maxD⟩ := Finset.exists_max_image F (fun D ↦ (⋃ i, D i).ncard)
    ⟨C,(fmem _).mpr ⟨fun _ ↦ Set.Subset.rfl,conn,apart,sub⟩⟩
  obtain ⟨subset,cD,pD,inS⟩ := (fmem _).mp hD
  refine ⟨D,subset,cD,pD,Set.Subset.antisymm (Set.iUnion_subset inS) ?_⟩
  intro y hy
  by_contra out
  let i₀ := Classical.arbitrary I
  obtain ⟨x,hx⟩ := ne i₀
  obtain ⟨b,u,hu,v,hv,e⟩ :=
    crossing c (sub i₀ hx) (Set.mem_iUnion.mpr ⟨i₀,subset i₀ hx⟩) hy out
  obtain ⟨i,hi⟩ := Set.mem_iUnion.mp hu
  have avoid (j) : v ∉ D j := fun hj ↦ hv.2 (Set.mem_iUnion.mpr ⟨j,hj⟩)
  let E (j) := if i = j then D j ∪ {v} else D j
  have le (j) : D j ⊆ E j := by unfold E; split; exact Set.subset_union_left; exact Set.Subset.rfl
  have goodE : good E := by
    refine ⟨fun j ↦ (subset j).trans (le j),?_,?_,?_⟩
    · intro j
      by_cases ij : i = j
      · subst j
        simp only [E, ite_true]
        exact (cD i).join (conn_single v) (show Joins G (D i) {v} b from ⟨u,hi,v,rfl,e⟩)
      simpa only [E, ij, ite_false] using cD j
    · intro j k jk
      by_cases ij : i = j
      · subst j
        simp only [E, ite_true, jk]
        exact Disjoint.sup_left (pD jk) (Set.disjoint_singleton_left.mpr (avoid _))
      by_cases ik : i = k
      · subst k
        simp only [E, ite_true, ij]
        exact Disjoint.sup_right (pD jk) (Set.disjoint_singleton_right.mpr (avoid _))
      simpa only [E, ij, ik, ite_false] using pD jk
    intro j
    unfold E
    split
    · exact Set.union_subset (inS j) (Set.singleton_subset_iff.mpr hv.1)
    exact inS j
  have grow : (⋃ j, D j) ⊂ (⋃ j, E j) := by
    refine ⟨Set.iUnion_mono le,fun bad ↦ hv.2 (bad (Set.mem_iUnion.mpr ⟨i,?_⟩))⟩
    simp [E]
  exact (Set.ncard_lt_ncard grow).not_ge (maxD E ((fmem _).mpr goodE))

theorem extendFull [Fintype V] [Fintype I] [Nonempty I] (c : Connected G Set.univ)
    {C : I → Set V} (h : Full G C) :
    ∃ D : I → Set V, Full G D ∧ (⋃ i, D i) = Set.univ ∧ ∀ i, C i ⊆ D i := by
  obtain ⟨D,sub,conn,apart,cover⟩ :=
    extend c C h.1 (fun _ ↦ Set.subset_univ _) h.2.2.1 h.2.1
  refine ⟨D,⟨fun i ↦ (h.1 i).mono (sub i),apart,conn,?_⟩,cover,sub⟩
  exact fun i j ij ↦ touch.mono (h.2.2.2 i j ij) (sub i) (sub j)

theorem extendPair [Fintype V] (c : Connected G S) (a : A.Nonempty) (b : B.Nonempty)
    (ha : A ⊆ S) (hb : B ⊆ S) (ca : Connected G A) (cb : Connected G B) (d : Disjoint A B) :
    ∃ X Y, A ⊆ X ∧ B ⊆ Y ∧ Connected G X ∧ Connected G Y ∧ Disjoint X Y ∧ X ∪ Y = S := by
  let C : Bool → Set V := fun i ↦ if i then B else A
  have apart : Pairwise fun i j ↦ Disjoint (C i) (C j) := by
    intro i j ij
    cases i <;> cases j <;> simp_all only [C, Bool.false_eq_true, ite_false, ite_true,
      not_true_eq_false, ne_eq, d.symm]
  obtain ⟨D,sub,conn,apart,cover⟩ := extend c C
    (by rintro (_|_); exact a; exact b)
    (by rintro (_|_); exact ha; exact hb)
    (by rintro (_|_); exact ca; exact cb) apart
  refine ⟨D false,D true,sub false,sub true,conn false,conn true,apart (by decide),?_⟩
  rw [← cover]
  ext x
  simp

end Kp.Toggle

end GroupOptimization.GeneralDeltaIP.Paper.S3
