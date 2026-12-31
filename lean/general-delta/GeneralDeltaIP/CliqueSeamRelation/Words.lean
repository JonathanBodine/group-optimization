import GeneralDeltaIP.CliqueSeamRelation.Rows

/-! # The physical annihilator on each side of the seam -/

namespace GroupOptimization.GeneralDeltaIP.Clique.Pasting

open Relations Matrix Binary Function Block
open scoped Classical

variable {E T V : Type} [Fintype E] {X : Space E} {I : Set E}
    {H : Relations.Rel E T} {a c : Bits E → T ⊕ V} {p : T → T}
    {x y : Bits E}

theorem dot_eq {z : Bits E} (sub : support y ⊆ I) (eq : Set.EqOn x z I) :
    y ⬝ᵥ x = y ⬝ᵥ z := by
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : y i = 0
  · rw [h,zero_mul,zero_mul]
  rw [eq (sub h)]

theorem dot_cut (I : Set E) (y x : Bits E) :
    I.indicator y ⬝ᵥ x = y ⬝ᵥ I.indicator x := by
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : i ∈ I <;> simp [hi]

theorem zero_row {z : Bits (E ⊕ T)} (hz : z ∈ H) (zero : marks E T z = 0)
    (same : Set.EqOn (phys E T z) x I) (ann : x ∈ dual X) :
    Sum.elim x (0 : Bits (T ⊕ V)) ∈ rows I X a c H p := by
  refine ⟨z,hz,same,fun i ↦ congrFun zero i,?_⟩
  intro w hw
  change w ⬝ᵥ x = 0 + 0
  rw [add_zero]
  exact mem_dual.mp ann _ hw.1

variable [Fintype T] [Fintype V]

theorem parts (ext : Pair.Supported X Iᶜ) (hy : y ∈ insideWords (rows I X a c H p)) :
    I.indicator y ∈ center (insideWords H) Iᶜ ∧ Iᶜ.indicator y ∈ X := by
  have cap := (mem_insideWords _ _).mp hy
  constructor
  · refine Wing.mem_center_iff.mpr ⟨(mem_insideWords _ _).mpr ?_,
      fun _ out ↦ Set.indicator_of_notMem out y⟩
    intro z hz zero
    let w := I.indicator (phys E T z)
    have ann : w ∈ dual X := by
      apply mem_dual.mpr
      intro u hu
      exact (dot_eq (ext u hu) (show Set.EqOn w 0 Iᶜ from
        fun _ out ↦ Set.indicator_of_notMem out _)).trans (dotProduct_zero _)
    have same : Set.EqOn (phys E T z) w I := fun _ hi ↦ (Set.indicator_of_mem hi _).symm
    rw [dot_cut]
    exact cap _ (zero_row hz zero same ann) rfl
  rw [← dual_dual X]
  apply mem_dual.mpr
  intro u hu
  let w := Iᶜ.indicator u
  have ann : w ∈ dual X := by
    apply mem_dual.mpr
    intro z hz
    exact (dot_eq (ext z hz) (show Set.EqOn w u Iᶜ from
      fun _ hi ↦ Set.indicator_of_mem hi _)).trans (mem_dual.mp hu _ hz)
  have same : Set.EqOn (phys E T (0 : Bits (E ⊕ T))) w I := by
    intro i hi
    exact (Set.indicator_of_notMem (show i ∉ Iᶜ from fun out ↦ out hi) u).symm
  rw [dotProduct_comm,dot_cut]
  exact cap _ (zero_row (H.zero_mem) (map_zero _) same ann) rfl

theorem include_parts (I : Set E) (X : Space E) (a c : Bits E → T ⊕ V)
    (H : Relations.Rel E T) (p : T → T) :
    center (insideWords H) Iᶜ ⊔ X ≤ insideWords (rows I X a c H p) := by
  apply sup_le
  · intro w hw
    apply (mem_insideWords _ _).mpr
    rintro u ⟨z,hz,s,m,_⟩ zero
    have old : marks E T z = 0 := funext fun i ↦ (m i).trans (congrFun zero (.inl (p i)))
    rw [← dot_eq (Pair.mem_onSet.mp hw).2 s]
    exact (mem_insideWords _ _).mp hw.1 _ hz old
  apply (span_elementary X).trans
  apply Submodule.span_le.mpr
  intro y hy
  apply (mem_insideWords _ _).mpr
  rintro w ⟨_,_,_,_,check⟩ zero
  have off (i : T ⊕ V) : w (.inr i) = 0 := congrFun zero i
  rw [check _ hy,off,off,add_zero]

theorem words (ext : Pair.Supported X Iᶜ) :
    insideWords (rows I X a c H p) = center (insideWords H) Iᶜ ⊔ X := by
  refine le_antisymm ?_ (include_parts _ _ _ _ _ _)
  intro y hy
  obtain ⟨inside,outside⟩ := parts ext hy
  refine Submodule.mem_sup.mpr ⟨_,inside,_,outside,?_⟩
  funext i
  by_cases h : i ∈ I <;> simp [h]

end GroupOptimization.GeneralDeltaIP.Clique.Pasting
