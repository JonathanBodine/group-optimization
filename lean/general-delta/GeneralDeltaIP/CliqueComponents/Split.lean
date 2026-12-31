import GeneralDeltaChallenges.CliqueComponents
import GeneralDeltaIP.BlockTable.Indicators

/-! # Partitioning coordinates into minimal closed sets -/

namespace GroupOptimization.GeneralDeltaIP.Clique

open Relations
open scoped Classical

variable {E : Type} {A : Space E} {S T : Set E}

private theorem closed_inter (hs : ClosedOn A S) (ht : ClosedOn A T) :
    ClosedOn A (S ∩ T) := by
  intro x hx
  have eq : (S ∩ T).indicator x = S.indicator (T.indicator x) := by
    funext i
    by_cases hi : i ∈ S <;> simp [Set.indicator, hi]
  rw [eq]
  exact hs _ (ht x hx)

private theorem closed_diff (hs : ClosedOn A S) (ht : ClosedOn A T) :
    ClosedOn A (S \ T) := by
  intro x hx
  have eq : (S \ T).indicator x = S.indicator x - (S ∩ T).indicator x := by
    funext i
    by_cases hi : i ∈ S <;> by_cases hj : i ∈ T <;> simp [Set.indicator, hi, hj]
  rw [eq]
  exact A.sub_mem (hs x hx) (closed_inter hs ht x hx)

private theorem component_at [Fintype E] (A : Space E) (e : E) :
    ∃ S, e ∈ S ∧ Component A S := by
  let family := {S : Set E | e ∈ S ∧ ClosedOn A S}
  have full : Set.univ ∈ family := ⟨Set.mem_univ _, fun x hx ↦ by simpa using hx⟩
  obtain ⟨S, ⟨he, hs⟩, least⟩ :=
    Set.exists_min_image family Set.ncard family.toFinite ⟨_, full⟩
  refine ⟨S, he, ⟨e, he⟩, hs, ?_⟩
  intro R sub ne hr
  by_cases her : e ∈ R
  · exact Set.eq_of_subset_of_ncard_le sub (least R ⟨her, hr⟩)
  obtain ⟨i, hi⟩ := ne
  have strict : S \ R ⊂ S := ⟨Set.sdiff_subset, fun h ↦ (h (sub hi)).2 hi⟩
  exact ((Set.ncard_lt_ncard strict).not_ge
    (least _ ⟨⟨he, her⟩, closed_diff hs hr⟩)).elim

private theorem same_component (hs : Component A S) (ht : Component A T)
    (meet : (S ∩ T).Nonempty) : S = T := by
  have cl := closed_inter hs.2.1 ht.2.1
  exact (hs.2.2 _ Set.inter_subset_left meet cl).symm.trans
    (ht.2.2 _ Set.inter_subset_right meet cl)

theorem splitComponents : SplitComponents := by
  intro E _ A
  choose C mem comp using component_at A
  let rep : {S : Set E // S.Nonempty} → E := fun S ↦ S.property.choose
  let tag := fun i ↦ rep ⟨C i, (comp i).1⟩
  have hit (i) : tag i ∈ C i := (comp i).1.choose_spec
  have fiber (i) : tag ⁻¹' {tag i} = C i := by
    ext j
    change tag j = tag i ↔ j ∈ C i
    constructor
    · intro eq
      have he := same_component (comp j) (comp i) ⟨tag j, hit j, eq.symm ▸ hit i⟩
      exact he ▸ mem j
    intro hj
    exact congrArg rep (Subtype.ext (same_component (comp j) (comp i) ⟨j, mem j, hj⟩))
  refine ⟨tag, ?_, fun i ↦ by rw [fiber]; exact comp i⟩
  intro S x hx
  have eq : tag ⁻¹' S = Block.region tag S.toFinset := by
    simp [Block.region]
  rw [eq]
  apply Block.Table.on_union
  intro c
  by_cases h : c.val ∈ Set.range tag
  · obtain ⟨i, hi⟩ := h
    rw [Block.fiber, ← hi, fiber]
    exact (comp i).2.1 x hx
  have empty : Block.fiber tag c.val = ∅ :=
    Set.eq_empty_iff_forall_notMem.mpr fun i hi ↦ h ⟨i, hi⟩
  rw [empty, Set.indicator_empty]
  exact A.zero_mem

end GroupOptimization.GeneralDeltaIP.Clique
