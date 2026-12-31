import GeneralDeltaIP.MarkInside.Basic
import GeneralDeltaIP.MarkArms.Results

/-! # Disjoint routes to the exits of a single piece -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Mark

open Finset Matrix Module Binary Function Block Wing
open scoped Classical

variable {ι C V : Type} {G : Ends ι V} {r : Fin 3 → ι} {a : Fin 3 → V}
    {cog : Bool} {Y L E : Set ι} {x y : V} {A : Set V}

theorem Pieces.inj {z : Fin 3 → V} {U : Fin 3 → Set V} (p : Pieces G Y L r a z U) :
    Injective z := by
  intro i j eq
  by_contra ne
  exact Set.disjoint_left.mp (p.disjoint i j ne) (p.each i).finish
    (eq.symm ▸ (p.each j).finish)

private theorem cover [Fintype V] {z : Fin 3 → V} {T B : Set V} (size : T.ncard = 2)
    (inj : Injective z) (ends : ∀ i, z i ∈ T ∪ B)
    (alone : ∀ i j, z i ∈ B → z j ∈ B → i = j) : T ⊆ Set.range z := by
  have sub : Set.range z \ B ⊆ T := by
    rintro _ ⟨⟨i,rfl⟩,h⟩
    exact (ends i).resolve_right h
  have small : (Set.range z ∩ B).ncard ≤ 1 := by
    apply Set.ncard_le_one_iff_subsingleton.mpr
    rintro _ ⟨⟨i,rfl⟩,a⟩ _ ⟨⟨j,rfl⟩,b⟩
    exact congrArg z (alone i j a b)
  have tot := Set.ncard_inter_add_ncard_sdiff_eq_ncard (Set.range z) B
  rw [Set.ncard_range_of_injective inj,Nat.card_fin] at tot
  exact (Set.eq_of_subset_of_ncard_le sub (by omega)).symm.le.trans Set.sdiff_subset

theorem inner_of_test (test : InnerTest) : InnerArms := by
  intro ι V C _ _ _ G cog e a s d Y F T L c hs big net pool out sub hc
  have hform := net.form c
  have onL : Set.range (e c) ⊆ L c := by
    obtain ⟨clean,marks,_⟩ := pool.pieces c (sub hc)
    have h : c ∈ side e univ (L c) := by rw [marks]; exact mem_singleton_self _
    rintro _ ⟨i,rfl⟩
    exact (clean c (mem_univ _) i).mpr (mem_filter.mp h).2
  have n := out.count c hc
  rcases pool.degree with rfl|rfl
  · have safe := test G cog e a s Y F T L c hs big net pool out sub hc
    obtain ⟨y,A,h,dis,alone⟩ := arms G (interior (L c) (e c)) ∅ (exits G Y (L c))
      (border G Y) (a c) hform.inj (Set.disjoint_left.mpr fun _ hv ↦ hv.2)
      (by simp) (by simpa using safe)
    have inj : Injective y := by
      intro i j eq
      by_contra ne
      exact Set.disjoint_left.mp (dis i j ne) (h i).1.finish (eq.symm ▸ (h j).1.finish)
    have ys := fun i ↦ (h i).2.2.1
    exact ⟨y,A,fun i ↦ (h i).1,fun i ↦ (h i).1.inside Set.sdiff_subset
      (hform.corner onL i),dis,ys,cover n inj ys alone,fun i ↦ (h i).2.2.2⟩
  have eq : exits G Y (L c) = Set.range (a c) := by
    refine Set.eq_of_subset_of_ncard_le ?_ ?_
    · rw [(pool.three rfl).1,(pool.three rfl).2 c (sub hc)]
      simpa [exits,border,touches] using Selection.boundary hform
    rw [Set.ncard_range_of_injective hform.inj,Nat.card_fin,n]
  refine ⟨a c,fun i ↦ {a c i},fun i ↦ Arm.trivial _ _ _,
    fun i ↦ Set.singleton_subset_iff.mpr (hform.corner onL i),?_,?_,eq.le,?_⟩
  · exact fun i j ne ↦ Set.disjoint_singleton.mpr (hform.inj.ne ne)
  · exact fun i ↦ Or.inl (eq.symm ▸ Set.mem_range_self i)
  exact fun _ _ h _ ↦ h

end GroupOptimization.GeneralDeltaIP.Mark
