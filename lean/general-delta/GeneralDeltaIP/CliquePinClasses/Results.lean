import GeneralDeltaIP.CliquePinClasses.Paths

/-! # The pinned trace consists of the sums within identified classes -/

namespace GroupOptimization.GeneralDeltaIP.Clique

open Relations Block Function Relation
open scoped Classical

namespace Pins

variable {E M C : Type} [Fintype M] {A : Space E} {P : Set E} {tag : E → C}
    {f : Bits E →ₗ[ZMod 2] Bits M}

/-- A word from one cell has at most three public coordinates and even
parity, so every nonzero trace identifies a pair of contacts. -/
theorem local_pair (cells : Pair.Cells A tag f) {c : C} {x : Bits E} (hx : x ∈ A)
    (sub : support x ⊆ tag ⁻¹' {c}) (nz : f x ≠ 0) : ∃ a b, a ≠ b ∧ f x = pair a b := by
  obtain ⟨W,small,bound⟩ := cells.2.2 c
  have even := cells.2.1 x hx
  have size : Nat.card (support (f x)) ≤ 3 :=
    (Nat.card_le_card_of_injective (Set.inclusion (bound x hx sub))
      (Set.inclusion_injective _)).trans small
  have light := Pair.support_le_two even size
  rw [Nat.card_coe_set_eq] at light
  obtain ⟨b,hit⟩ := Function.ne_iff.mp nz
  obtain ⟨a,ne,eq⟩ := light_pair even light hit
  exact ⟨a,b,ne,eq⟩

theorem vanish [Fintype C] (cells : Pair.Cells A tag f) (p : M → M)
    (link : ∀ i j, Identifies A P tag f i j → p i = p j) :
    pinTrace A P f ≤ LinearMap.ker (collapse p) := by
  rintro _ ⟨x,hx,rfl⟩
  let part := fun c ↦ (tag ⁻¹' {c}).indicator x
  have sum : (∑ c, part c) = x := by
    funext i
    rw [Finset.sum_apply,Finset.sum_eq_single_of_mem (tag i) (Finset.mem_univ _)]
    · exact Set.indicator_of_mem (show i ∈ tag ⁻¹' {tag i} from rfl) _
    intro c _ ne
    exact Set.indicator_of_notMem (show i ∉ tag ⁻¹' {c} from Ne.symm ne) _
  rw [LinearMap.mem_ker,← sum,map_sum,map_sum]
  apply Finset.sum_eq_zero
  intro c _
  by_cases zero : f (part c) = 0
  · rw [zero,map_zero]
  have mem : part c ∈ A := cells.1 {c} x hx.1
  have sub : support (part c) ⊆ tag ⁻¹' {c} := Set.support_indicator_subset ..
  obtain ⟨i,j,_,eq⟩ := local_pair cells mem sub zero
  have pinned : support (part c) ⊆ P := by
    intro e he
    by_contra miss
    apply he
    exact (Set.indicator_of_mem (sub he) x).trans ((Wing.mem_center_iff.mp hx).2 e miss)
  rw [eq,collapse_pair,link i j ⟨c,_,mem,Set.subset_inter pinned sub,eq⟩,loop]

end Pins

theorem pinClasses : PinClasses := by
  intro E M C _ _ _ A P tag f cells
  obtain ⟨p,mem,same⟩ := Pins.representatives A P tag f
  have ker := le_antisymm (Pins.kernel p mem)
    (Pins.vanish cells p fun i j link ↦ (same i j).mpr (.single link))
  refine ⟨p,ker,fun i j ↦ ⟨fun eq ↦ Pins.trace ((same i j).mp eq),?_⟩,fun i j ↦ (same i j).mp⟩
  rw [← ker,LinearMap.mem_ker,collapse_pair]
  intro zero
  by_contra ne
  have live : p i ∈ support (pair (p i) (p j)) := mem_pair.mpr (.inl ⟨rfl,ne⟩)
  exact live (congrFun zero _)

end GroupOptimization.GeneralDeltaIP.Clique
