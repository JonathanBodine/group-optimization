import GeneralDeltaChallenges.PatchworkFlags
import GeneralDeltaIP.FlagChain.Results

/-! # Counting exceptional projections and sections on two flags -/

namespace GroupOptimization.GeneralDeltaIP.Patchwork

open Binary Relations Finset GroupOptimization.GeneralDeltaIP.Flag
open scoped Classical

variable {E : Type} {n : ℕ} {S : Fin n → Set E} {U : Space E}

private def stages (S : Fin n → Set E) (A : Set E) (t : ℕ) :=
  A ∪ {e | ∃ i, i.val < t ∧ e ∈ S i}

private theorem stage_bound [Fintype E] (U : Space E) (S : Fin n → Set E) (A : Set E) :
    (bad U (stages S A) n).card ≤ nonregularity U := by
  have mono : Monotone (stages S A) := by
    rintro i j le e (h|⟨k,lt,mem⟩)
    · exact .inl h
    exact .inr ⟨k,lt.trans_le le,mem⟩
  obtain ⟨G,ordered,all⟩ := chain_of_bad U mono n
  exact chain_le U G _ ordered all

private theorem difference (dis : Pairwise (fun i j ↦ Disjoint (S i) (S j)))
    (A : Set E) (off : ∀ i, Disjoint (S i) A) (i : Fin n) :
    stages S A (i.val+1) \ stages S A i.val = S i := by
  ext e
  constructor
  · rintro ⟨h|⟨j,lt,mem⟩,out⟩
    · exact (out (.inl h)).elim
    rcases lt_or_eq_of_le (Nat.le_of_lt_succ lt) with hj|eq
    · exact (out (.inr ⟨j,hj,mem⟩)).elim
    exact Fin.ext eq ▸ mem
  intro mem
  refine ⟨.inr ⟨i,Nat.lt_succ_self _,mem⟩,?_⟩
  rintro (ha|⟨j,lt,hj⟩)
  · exact Set.disjoint_left.mp (off i) mem ha
  exact Set.disjoint_left.mp (dis (show j ≠ i from (show j < i from lt).ne)) hj mem

private theorem projected (dis : Pairwise (fun i j ↦ Disjoint (S i) (S j)))
    (ind : IndependentProjections U S) (i : Fin n)
    (ok : Regular (grade U (stages S ∅ i.val) (stages S ∅ (i.val+1)))) :
    Regular (project U (S i)) := by
  rw [Flag.grade,difference dis ∅ (fun _ ↦ by simp)] at ok
  suffices project (U ⊓ LinearMap.ker (restrictCoords (ZMod 2) (stages S ∅ i.val))) (S i) =
      project U (S i) by rwa [← this]
  refine le_antisymm (project_mono inf_le_left _) ?_
  rintro _ ⟨x,hx,rfl⟩
  obtain ⟨y,hy,read⟩ := ind i x hx
  refine mem_project.mpr ⟨y,⟨hy,LinearMap.mem_ker.mpr ?_⟩,?_⟩
  · funext e
    obtain h|⟨j,lt,hj⟩ := e.property
    · exact h.elim
    exact (read j _ hj).trans (Set.indicator_of_notMem
      (Set.disjoint_left.mp (dis (show j ≠ i from (show j < i from lt).ne)) hj) x)
  exact funext fun e ↦ (read i _ e.property).trans (Set.indicator_of_mem e.property x)

private theorem sectioned (dis : Pairwise (fun i j ↦ Disjoint (S i) (S j)))
    (ind : IndependentSections U S) (i : Fin n)
    (ok : Regular (grade U (stages S (⋃ j, S j)ᶜ i.val)
      (stages S (⋃ j, S j)ᶜ (i.val+1)))) : Regular (sectionSpace U (S i)) := by
  let A := (⋃ j, S j)ᶜ
  have off (j) : Disjoint (S j) A := Set.disjoint_left.mpr
    fun _ h out ↦ out (Set.mem_iUnion.mpr ⟨j,h⟩)
  have diff := difference dis A off i
  have before : stages S A i.val ⊆ (S i)ᶜ := by
    intro e he mem
    exact (show e ∈ stages S A (i.val+1) \ stages S A i.val from diff.symm ▸ mem).2 he
  rw [Flag.grade,diff] at ok
  suffices project (U ⊓ LinearMap.ker (restrictCoords (ZMod 2) (stages S A i.val))) (S i) =
      sectionSpace U (S i) by rwa [← this]
  apply le_antisymm
  · rintro _ ⟨x,⟨hx,h⟩,rfl⟩
    have valid := ind i x hx (fun e he ↦ congrFun (LinearMap.mem_ker.mp h) ⟨e,.inl he⟩)
    exact mem_sectionSpace.mpr ⟨_,valid,funext fun e ↦ Set.indicator_of_notMem e.property x,
      funext fun e ↦ Set.indicator_of_mem e.property x⟩
  intro y hy
  obtain ⟨x,hx,zero,rfl⟩ := mem_sectionSpace.mp hy
  exact mem_project.mpr ⟨x,⟨hx,LinearMap.mem_ker.mpr
    (funext fun e ↦ congrFun zero ⟨e,before e.property⟩)⟩,rfl⟩

theorem selection : Selection := by
  intro E _ U n S dis proj sect many
  let P := bad U (stages S ∅) n
  let Q := bad U (stages S (⋃ j, S j)ᶜ) n
  by_contra miss
  have cover : range n ⊆ P ∪ Q := by
    intro i hi
    by_contra out
    apply miss
    let j : Fin n := ⟨i,mem_range.mp hi⟩
    exact ⟨j,projected dis proj j (by_contra fun bad ↦
      out (mem_union.mpr (.inl (mem_filter.mpr ⟨hi,bad⟩)))),
      sectioned dis sect j (by_contra fun bad ↦
      out (mem_union.mpr (.inr (mem_filter.mpr ⟨hi,bad⟩))))⟩
  have bound := (card_le_card cover).trans (card_union_le P Q)
  rw [card_range] at bound
  exact many.not_ge (bound.trans (by
    rw [two_mul]
    exact Nat.add_le_add (stage_bound U S _) (stage_bound U S _)))

end GroupOptimization.GeneralDeltaIP.Patchwork
