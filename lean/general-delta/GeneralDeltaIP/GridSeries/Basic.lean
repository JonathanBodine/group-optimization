import GeneralDeltaChallenges.GridSeries
import GeneralDeltaIP.GridShorten.Results
import GeneralDeltaIP.GridPrune.Results

/-! # Copies within a bundle

Each strand of a bundle of size at least three has two different
partners. Intersecting those pair supports isolates the strand. It
therefore contains all copies of each of its labels.
-/

namespace GroupOptimization.GeneralDeltaIP.Grid.Series

open Binary Relations Mark Block
open scoped Classical

variable {E : Type} [Fintype E] {U V : Space E} {P : Set (Set E)}
    {C D S : Set E} {i : E}

theorem partners (many : 3 ≤ P.ncard) (C : Set E) :
    ∃ A ∈ P, ∃ B ∈ P, C ≠ A ∧ C ≠ B ∧ A ≠ B := by
  have one : ¬ P ⊆ {C} := by
    intro sub
    have := Set.ncard_le_ncard sub
    rw [Set.ncard_singleton] at this
    omega
  obtain ⟨A,a,out⟩ := Set.not_subset.mp one
  have ca : C ≠ A := Ne.symm out
  have two : ¬ P ⊆ {C,A} := by
    intro sub
    have := Set.ncard_le_ncard sub
    rw [Set.ncard_pair ca] at this
    omega
  obtain ⟨B,b,off⟩ := Set.not_subset.mp two
  refine ⟨A,a,B,b,ca,?_,?_⟩
  · exact fun eq ↦ off (Set.mem_insert_iff.mpr (.inl eq.symm))
  exact fun eq ↦ off (Set.mem_insert_iff.mpr (.inr eq.symm))

theorem avoid (p : Bundle (free U D) P) (many : 3 ≤ P.ncard) : Disjoint (⋃₀ P) D := by
  apply Set.disjoint_left.mpr
  rintro i ⟨C,c,hi⟩ hd
  obtain ⟨A,a,_,_,ne,_⟩ := partners many C
  obtain ⟨x,hx,supp⟩ := p.pair C c A a ne
  rw [free,dual_dual] at hx
  exact (supp.symm.subset (.inl hi)).2 ((Wing.mem_center_iff.mp hx).2 i hd)

theorem same (sub : dual U ≤ V) (dep : Dep U S) (hi : i ∈ S) : copies V i ⊆ S := by
  obtain ⟨x,hx,rfl⟩ := dep
  intro j hj
  exact ⟨Set.mem_univ _,(hj x (sub hx)).trans_ne hi.2⟩

theorem contains (sub : dual U ≤ V) (p : Bundle U P) (many : 3 ≤ P.ncard)
    (c : C ∈ P) (hi : i ∈ C) : copies V i ⊆ C := by
  obtain ⟨A,a,B,b,ca,cb,ab⟩ := partners many C
  have left := same sub (p.pair C c A a ca) (show i ∈ C ∪ A from .inl hi)
  have right := same sub (p.pair C c B b cb) (show i ∈ C ∪ B from .inl hi)
  intro j hj
  exact (left hj).resolve_right fun ja ↦ (right hj).elim
    (Set.disjoint_left.mp (p.apart A a C c ca.symm) ja)
    (Set.disjoint_left.mp (p.apart A a B b ab) ja)

theorem meets (detect : center (dual U) S = ⊥) (dep : Dep U C) (ne : C.Nonempty) :
    ∃ i ∈ C, i ∈ S := by
  obtain ⟨x,hx,rfl⟩ := dep
  by_contra! miss
  have pin : x ∈ center (dual U) S := by
    refine Wing.mem_center_iff.mpr ⟨hx,fun i his ↦ ?_⟩
    by_contra nz
    exact miss i ⟨Set.mem_univ _,nz⟩ his
  rw [detect,Submodule.mem_bot] at pin
  obtain ⟨i,_,nz⟩ := ne
  exact nz (congrFun pin i)

end GroupOptimization.GeneralDeltaIP.Grid.Series
