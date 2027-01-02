import GroupOptimization.DeltaModularIP.Shared.OddChart.Properties
import GroupOptimization.DeltaModularIP.Shared.Replication.Read

/-! # Choosing compatible rational and binary coordinates at a cut -/

namespace GroupOptimization.DeltaModularIP.Shared.Separation

open Saturation Binary Replication Module

variable {K X Y : Type} [Field K]

def leftIn (K X Y : Type) [Field K] : (X → K) →ₗ[K] (X ⊕ Y → K) where
  toFun x := Sum.elim x 0
  map_add' _ _ := by funext i; cases i <;> simp
  map_smul' _ _ := by funext i; cases i <;> simp

def rightIn (K X Y : Type) [Field K] : (Y → K) →ₗ[K] (X ⊕ Y → K) where
  toFun y := Sum.elim 0 y
  map_add' _ _ := by funext i; cases i <;> simp
  map_smul' _ _ := by funext i; cases i <;> simp

/-- Supported words, indexed by the original left labels. -/
def left (U : Submodule K (X ⊕ Y → K)) : Submodule K (X → K) :=
  U.comap (leftIn K X Y)

/-- Supported words, indexed by the original right labels. -/
def right (U : Submodule K (X ⊕ Y → K)) : Submodule K (Y → K) :=
  U.comap (rightIn K X Y)

/-- Clear all private coordinates, retaining their labels. -/
def cleared {p q : ℕ} (L : Submodule K (X ⊕ Y → K)) (I : Fin p → X) (J : Fin q → Y) :
    Submodule K (X ⊕ Y → K) :=
  L ⊓ LinearMap.ker (read K (Sum.map I J))

def Exact (L : Submodule ℚ (X ⊕ Y → ℚ)) : Prop :=
  modTwo (left L) = left (modTwo L) ∧ modTwo (right L) = right (modTwo L)

end GroupOptimization.DeltaModularIP.Shared.Separation

/-! # Clearing the private coordinates on both shores

Independent private words realize every pair of assignments. Rank–nullity
therefore gives the same dimension after clearing in both fields. Reduction
of an integral cleared word then gives equality of the two binary spaces.
-/

set_option autoImplicit false

namespace GroupOptimization.DeltaModularIP.Shared.Separation

open Module Replication Saturation

variable {X Y K : Type} [Field K] {p q t : ℕ}

theorem reads_of_chart {U : Submodule ℚ (X → ℚ)} {I : Fin p → X}
    (hi : OddChart.At U I) :
    U.map (read ℚ I) = ⊤ ∧ (modTwo U).map (read (ZMod 2) I) = ⊤ := by
  obtain ⟨A, hp, he, hx, _⟩ := hi
  constructor
  · apply OddChart.read_onto_of_rows
    intro i
    refine ⟨A.row i, ?_, ?_⟩
    · rw [← he]
      exact Submodule.subset_span ⟨i, rfl⟩
    · intro j
      change A.submatrix id I i j = _
      rw [hp, Matrix.one_apply]
  · apply OddChart.read_onto_of_rows
    intro i
    obtain ⟨x, hm, _, hu⟩ := hx i
    exact ⟨x, hm, hu⟩

theorem read_private (U : Submodule K (X ⊕ Y → K)) (I : Fin p → X) (J : Fin q → Y)
    (hi : (left U).map (read K I) = ⊤) (hj : (right U).map (read K J) = ⊤) :
    U.map (read K (Sum.map I J)) = ⊤ := by
  apply top_unique
  intro v _
  have hl : v ∘ Sum.inl ∈ (left U).map (read K I) := by rw [hi]; exact Submodule.mem_top
  have hr : v ∘ Sum.inr ∈ (right U).map (read K J) := by rw [hj]; exact Submodule.mem_top
  obtain ⟨x, hx, he⟩ := hl
  obtain ⟨y, hy, hf⟩ := hr
  refine ⟨leftIn K X Y x + rightIn K X Y y, U.add_mem hx hy, ?_⟩
  funext i
  cases i with
  | inl a =>
    change x (I a) + 0 = _
    exact (add_zero _).trans (congrFun he a)
  | inr b =>
    change 0 + y (J b) = _
    exact (zero_add _).trans (congrFun hf b)

theorem modTwo_cleared_le (L : Submodule ℚ (X ⊕ Y → ℚ)) (I : Fin p → X) (J : Fin q → Y) :
    modTwo (cleared L I J) ≤ cleared (modTwo L) I J := by
  intro x hx
  obtain ⟨z, ⟨hz, hk⟩, rfl⟩ := mem_modTwo.mp hx
  refine ⟨mem_modTwo.mpr ⟨z, hz, rfl⟩, LinearMap.mem_ker.mpr ?_⟩
  funext i
  have he : (z (Sum.map I J i) : ℚ) = 0 := congrFun (LinearMap.mem_ker.mp hk) i
  change (z (Sum.map I J i) : ZMod 2) = 0
  rw [Int.cast_eq_zero.mp he, Int.cast_zero]

variable [Fintype X] [Fintype Y]

theorem finrank_cleared (U : Submodule K (X ⊕ Y → K)) (I : Fin p → X) (J : Fin q → Y)
    (ht : finrank K U = p + q + t)
    (hi : (left U).map (read K I) = ⊤) (hj : (right U).map (read K J) = ⊤) :
    finrank K (cleared U I J) = t := by
  have h := Binary.finrank_map_add_finrank_inf_ker U (read K (Sum.map I J))
  rw [read_private U I J hi hj, finrank_top, finrank_pi, Fintype.card_sum,
    Fintype.card_fin, Fintype.card_fin, ht] at h
  exact Nat.add_left_cancel h

theorem clear (L : Submodule ℚ (X ⊕ Y → ℚ)) (I : Fin p → X) (J : Fin q → Y)
    (h : Exact L) (_hp : finrank ℚ (left L) = p) (_hq : finrank ℚ (right L) = q)
    (ht : finrank ℚ L = p + q + t) (hI : OddChart.At (left L) I) (hJ : OddChart.At (right L) J) :
    finrank ℚ (cleared L I J) = t ∧ modTwo (cleared L I J) = cleared (modTwo L) I J := by
  obtain ⟨hi, hi'⟩ := reads_of_chart hI
  obtain ⟨hj, hj'⟩ := reads_of_chart hJ
  rw [h.1] at hi'
  rw [h.2] at hj'
  have hd := finrank_cleared L I J ht hi hj
  refine ⟨hd, Submodule.eq_of_le_of_finrank_eq (modTwo_cleared_le L I J) ?_⟩
  rw [finrank_modTwo, hd, finrank_cleared _ I J ((finrank_modTwo L).trans ht) hi' hj']

end GroupOptimization.DeltaModularIP.Shared.Separation

/-! # The two supported spaces as ordinary sections

Passing from labels in the range of each injection to the original
shore labels preserves cap and commutes with saturated reduction.
-/

set_option autoImplicit false

namespace GroupOptimization.DeltaModularIP.Shared.Separation

open Binary Saturation Replication

variable {K X Y : Type} [Field K]

theorem left_range (U : Submodule K (X ⊕ Y → K)) :
    left U = copies (sectionSpace U (Set.range Sum.inl)) (Set.rangeFactorization Sum.inl) := by
  ext x
  change leftIn K X Y x ∈ U ↔ _
  constructor
  · intro hx
    refine ⟨_, mem_sectionSpace.mpr ⟨_, hx, ?_, rfl⟩, rfl⟩
    funext j
    rcases j with ⟨i | i, hj⟩
    · exact False.elim (hj ⟨i, rfl⟩)
    · rfl
  · rintro ⟨y, hy, rfl⟩
    obtain ⟨u, hu, h0, rfl⟩ := mem_sectionSpace.mp hy
    suffices leftIn K X Y (fun i => u (.inl i)) = u by
      rw [← this] at hu
      exact hu
    funext j
    cases j with
    | inl i => rfl
    | inr i => exact (congrFun h0 ⟨.inr i, by simp⟩).symm

theorem right_range (U : Submodule K (X ⊕ Y → K)) :
    right U = copies (sectionSpace U (Set.range Sum.inr)) (Set.rangeFactorization Sum.inr) := by
  ext y
  change rightIn K X Y y ∈ U ↔ _
  constructor
  · intro hy
    refine ⟨_, mem_sectionSpace.mpr ⟨_, hy, ?_, rfl⟩, rfl⟩
    funext j
    rcases j with ⟨i | i, hj⟩
    · rfl
    · exact False.elim (hj ⟨i, rfl⟩)
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨u, hu, h0, rfl⟩ := mem_sectionSpace.mp hx
    suffices rightIn K X Y (fun i => u (.inr i)) = u by
      rw [← this] at hu
      exact hu
    funext j
    cases j with
    | inl i => exact (congrFun h0 ⟨.inl i, by simp⟩).symm
    | inr i => rfl

theorem of_cap_one [Fintype X] [Fintype Y] {L : Submodule ℚ (X ⊕ Y → ℚ)}
    (h : Cap.AtMost L 1) :
    Exact L ∧ Cap.AtMost (left L) 1 ∧ Cap.AtMost (right L) 1 := by
  classical
  have hl : Function.Surjective (Set.rangeFactorization (Sum.inl : X → X ⊕ Y)) :=
    Set.rangeFactorization_surjective
  have hr : Function.Surjective (Set.rangeFactorization (Sum.inr : Y → X ⊕ Y)) :=
    Set.rangeFactorization_surjective
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · rw [left_range, left_range, modTwo_copies hl, modTwo_sectionSpace_of_atMost_one h]
  · rw [right_range, right_range, modTwo_copies hr, modTwo_sectionSpace_of_atMost_one h]
  · rw [left_range, atMost_copies_iff hl]
    exact h.sectionSpace _
  · rw [right_range, atMost_copies_iff hr]
    exact h.sectionSpace _

end GroupOptimization.DeltaModularIP.Shared.Separation

/-! # Either shore determines a cleared word

Two words agreeing on one shore differ by a private word on the other.
After clearing, that private word has zero readings on a coordinate basis.
-/

set_option autoImplicit false

namespace GroupOptimization.DeltaModularIP.Shared.Separation

open Replication Saturation

variable {X Y K : Type} [Field K] {p q : ℕ}

theorem cleared_injOn_inr (U : Submodule K (X ⊕ Y → K)) (I : Fin p → X) (J : Fin q → Y)
    (hi : Set.InjOn (read K I) (↑(left U))) :
    Set.InjOn (read K (Sum.inr : Y → X ⊕ Y)) (↑(cleared U I J)) := by
  intro u hu v hv he
  have hd := (cleared U I J).sub_mem hu hv
  let x := read K (Sum.inl : X → X ⊕ Y) (u - v)
  have hs : leftIn K X Y x = u - v := by
    funext i
    cases i with
    | inl => rfl
    | inr j => exact (sub_eq_zero.mpr (congrFun he j)).symm
  have hx : x ∈ left U := by
    change leftIn K X Y x ∈ U
    rw [hs]
    exact hd.1
  have h0 : read K I x = 0 :=
    funext fun i ↦ congrFun (LinearMap.mem_ker.mp hd.2) (.inl i)
  have hz : x = 0 := hi hx (left U).zero_mem (h0.trans (map_zero _).symm)
  apply sub_eq_zero.mp
  rw [← hs, hz, map_zero]

theorem cleared_injOn_inl (U : Submodule K (X ⊕ Y → K)) (I : Fin p → X) (J : Fin q → Y)
    (hj : Set.InjOn (read K J) (↑(right U))) :
    Set.InjOn (read K (Sum.inl : X → X ⊕ Y)) (↑(cleared U I J)) := by
  intro u hu v hv he
  have hd := (cleared U I J).sub_mem hu hv
  let y := read K (Sum.inr : Y → X ⊕ Y) (u - v)
  have hs : rightIn K X Y y = u - v := by
    funext i
    cases i with
    | inl j => exact (sub_eq_zero.mpr (congrFun he j)).symm
    | inr => rfl
  have hy : y ∈ right U := by
    change rightIn K X Y y ∈ U
    rw [hs]
    exact hd.1
  have h0 : read K J y = 0 :=
    funext fun i ↦ congrFun (LinearMap.mem_ker.mp hd.2) (.inr i)
  have hz : y = 0 := hj hy (right U).zero_mem (h0.trans (map_zero _).symm)
  apply sub_eq_zero.mp
  rw [← hs, hz, map_zero]

theorem injOn_inr (L : Submodule ℚ (X ⊕ Y → ℚ)) (I : Fin p → X) (J : Fin q → Y)
    (h : Exact L) (hI : OddChart.At (left L) I) :
    Set.InjOn (read (ZMod 2) (Sum.inr : Y → X ⊕ Y)) (↑(cleared (modTwo L) I J)) := by
  obtain ⟨_, _, _, _, _, hi⟩ := hI
  rw [h.1] at hi
  exact cleared_injOn_inr _ I J hi

theorem injOn_inl (L : Submodule ℚ (X ⊕ Y → ℚ)) (I : Fin p → X) (J : Fin q → Y)
    (h : Exact L) (hJ : OddChart.At (right L) J) :
    Set.InjOn (read (ZMod 2) (Sum.inl : X → X ⊕ Y)) (↑(cleared (modTwo L) I J)) := by
  obtain ⟨_, _, _, _, _, hj⟩ := hJ
  rw [h.2] at hj
  exact cleared_injOn_inl _ I J hj

end GroupOptimization.DeltaModularIP.Shared.Separation

/-! # Two private dimensions and one common cut order -/

set_option autoImplicit false

namespace GroupOptimization.DeltaModularIP.Shared.Separation

open Binary Replication Module

variable {K X Y ι : Type} [Field K]

theorem rank_sections [Fintype ι] (U : Submodule K (ι → K)) (S : Set ι) :
    finrank K U = finrank K (sectionSpace U S) + finrank K (sectionSpace U Sᶜ) +
      cutOrder U S := by
  have h := cutOrder_add_finrank_sectionSpace U Sᶜ
  rw [cutOrder_compl] at h
  have := finrank_sectionSpace_add_finrank_project U S
  omega

theorem rank_eq [Fintype X] [Fintype Y] (L : Submodule K (X ⊕ Y → K)) :
    finrank K L = finrank K (left L) + finrank K (right L) +
      cutOrder L (Set.range Sum.inl) := by
  have hc : (Set.range (Sum.inl : X → X ⊕ Y))ᶜ = Set.range Sum.inr := by
    ext i
    cases i <;> simp
  have hr := rank_sections L (Set.range Sum.inl)
  rw [hc] at hr
  have h {α β : Type} (U : Submodule K (β → K)) (f : α → β) :
      finrank K (copies (sectionSpace U (Set.range f)) (Set.rangeFactorization f)) =
        finrank K (sectionSpace U (Set.range f)) :=
    (Submodule.equivMapOfInjective _
      (read_injective (π := Set.rangeFactorization f) Set.rangeFactorization_surjective) _).finrank_eq.symm
  rw [left_range, right_range, h, h]
  exact hr

end GroupOptimization.DeltaModularIP.Shared.Separation

/-! # Selecting all shared coordinates on one shore

The restriction to the right labels is injective after clearing. Its
binary image therefore has full dimension, so saturation of the rational
image contributes no additional words. Choose a chart on this image.
-/

set_option autoImplicit false

namespace GroupOptimization.DeltaModularIP.Shared.Separation

open Module Replication Saturation

variable {X Y : Type} [Fintype X] [Fintype Y]

/-- Any list of labels determining the binary word contains a coordinate
basis suitable for normalizing the rational space. -/
theorem choose_on_labels (L : Submodule ℚ (X → ℚ)) {t : ℕ} (hd : finrank ℚ L = t)
    (f : Y → X) (hf : Set.InjOn (read (ZMod 2) f) (↑(modTwo L))) :
    ∃ H : Fin t → Y, OddChart.At L (f ∘ H) := by
  have hk : modTwo L ⊓ LinearMap.ker (read (ZMod 2) f) = ⊥ := by
    apply eq_bot_iff.mpr
    intro x hx
    exact hf hx.1 (modTwo L).zero_mem ((LinearMap.mem_ker.mp hx.2).trans (map_zero _).symm)
  have hd₂ := Binary.finrank_map_add_finrank_inf_ker (modTwo L) (read (ZMod 2) f)
  rw [hk, finrank_bot, add_zero, finrank_modTwo, hd] at hd₂
  have he : copies (modTwo L) f = modTwo (copies L f) := by
    apply Submodule.eq_of_le_of_finrank_le (copies_modTwo_le f L)
    rw [finrank_modTwo, copies, copies, hd₂, ← hd]
    exact Submodule.finrank_map_le _ _
  have hdim : finrank ℚ (copies L f) = t := by
    rw [← finrank_modTwo, ← he]
    exact hd₂
  obtain ⟨H, hH⟩ := OddChart.choose (copies L f) hdim
  have htop := (reads_of_chart hH).2
  rw [← he] at htop
  refine ⟨H, OddChart.atBasis L hd _ ?_⟩
  change copies (modTwo L) (f ∘ H) = ⊤
  rw [← copies_comp (modTwo L) f H]
  exact htop

theorem select (L : Submodule ℚ (X ⊕ Y → ℚ)) {t p q : ℕ} (I : Fin p → X) (J : Fin q → Y)
    (h : Exact L) (hp : finrank ℚ (left L) = p) (hq : finrank ℚ (right L) = q)
    (ht : finrank ℚ L = p + q + t) (hI : OddChart.At (left L) I) (hJ : OddChart.At (right L) J) :
    finrank ℚ (cleared L I J) = t ∧ modTwo (cleared L I J) = cleared (modTwo L) I J ∧
      ∃ H : Fin t → Y, OddChart.At (cleared L I J) (Sum.inr ∘ H) := by
  obtain ⟨hd, he⟩ := clear L I J h hp hq ht hI hJ
  refine ⟨hd, he, choose_on_labels _ hd Sum.inr ?_⟩
  rw [he]
  exact injOn_inr L I J h hI

end GroupOptimization.DeltaModularIP.Shared.Separation

/-! # Relabelling an arbitrary cut by its two shores

The maps on sections are the actual coordinate restrictions. This allows
the two exactness assumptions to pass directly to the disjoint sum.
-/

set_option autoImplicit false

namespace GroupOptimization.DeltaModularIP.Shared.Separation

open Binary Saturation Replication Module

variable {K ι : Type} [Field K] (L : Submodule K (ι → K)) (X : Set ι)
  [DecidablePred (· ∈ X)]

theorem left_relabel : left (copies L (Equiv.Set.sumCompl X)) = sectionSpace L X := by
  ext x
  rw [left, Submodule.mem_comap, mem_copies, mem_sectionSpace]
  constructor
  · rintro ⟨u, hu, he⟩
    exact ⟨u, hu, funext fun i => congrFun he (.inr i), funext fun i => congrFun he (.inl i)⟩
  · rintro ⟨u, hu, h0, rfl⟩
    refine ⟨u, hu, ?_⟩
    funext i
    cases i with
    | inl i => rfl
    | inr i => exact congrFun h0 i

theorem right_relabel : right (copies L (Equiv.Set.sumCompl X)) = sectionSpace L Xᶜ := by
  ext x
  rw [right, Submodule.mem_comap, mem_copies, mem_sectionSpace, compl_compl]
  constructor
  · rintro ⟨u, hu, he⟩
    exact ⟨u, hu, funext fun i => congrFun he (.inl i), funext fun i => congrFun he (.inr i)⟩
  · rintro ⟨u, hu, h0, rfl⟩
    refine ⟨u, hu, ?_⟩
    funext i
    cases i with
    | inl i => exact congrFun h0 i
    | inr i => rfl

theorem copies_inl_relabel :
    copies (copies L (Equiv.Set.sumCompl X)) Sum.inl = project L X := by
  rw [copies_comp]
  rfl

theorem copies_inr_relabel :
    copies (copies L (Equiv.Set.sumCompl X)) Sum.inr = project L Xᶜ := by
  rw [copies_comp]
  rfl

theorem rank_relabel [Fintype ι] :
    finrank K (copies L (Equiv.Set.sumCompl X)) =
      finrank K (left (copies L (Equiv.Set.sumCompl X))) +
      finrank K (right (copies L (Equiv.Set.sumCompl X))) + cutOrder L X := by
  rw [left_relabel, right_relabel, ← rank_sections]
  exact (Submodule.equivMapOfInjective _
    (read_injective (Equiv.Set.sumCompl X).surjective) L).finrank_eq.symm

theorem exact_relabel (L : Submodule ℚ (ι → ℚ)) (X : Set ι) [DecidablePred (· ∈ X)]
    (hleft : sectionSpace (modTwo L) X = modTwo (sectionSpace L X))
    (hright : sectionSpace (modTwo L) Xᶜ = modTwo (sectionSpace L Xᶜ)) :
    Exact (copies L (Equiv.Set.sumCompl X)) := by
  rw [Exact, modTwo_copies (Equiv.Set.sumCompl X).surjective, left_relabel, left_relabel,
    right_relabel, right_relabel, hleft, hright]
  exact ⟨rfl, rfl⟩

end GroupOptimization.DeltaModularIP.Shared.Separation
