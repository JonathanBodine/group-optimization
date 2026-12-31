import GeneralDeltaIP.GridCellDensity.Rank

/-! # Reading the circuit and the cell of each label in the restricted dual -/

namespace GroupOptimization.GeneralDeltaIP.Grid.Cells

open Binary Relations Mark Block Function
open scoped Classical

variable {E : Type} [Fintype E] {U : Space E} {P Q : Set (Set E)}
    {I A S : Set E} {M : E → Set E} {a : ℕ}

theorem word (dep : Dep U S) (sub : S ⊆ A) :
    ∃ y ∈ center (dual U) Aᶜ, ∀ i, y i ≠ 0 ↔ i ∈ S := by
  obtain ⟨y,hy,support⟩ := dep.word
  refine ⟨y,⟨hy,LinearMap.mem_ker.mpr ?_⟩,support⟩
  funext i
  change y i = 0
  by_contra nz
  exact i.property (sub ((support i).mp nz))

theorem same_signs (desc : Describes U (⋃₀ P) I M) {i j : E}
    (hi : i ∈ ⋃₀ P) (hj : j ∈ ⋃₀ P)
    (same : ∀ x ∈ center (dual U) ((⋃₀ P) ∪ I)ᶜ, x i = x j) :
    signsAt M I i = signsAt M I j := by
  ext e
  by_cases he : e ∈ I
  · obtain ⟨off,sub,dep⟩ := desc e he
    obtain ⟨y,hy,atLabel⟩ := word dep
      (Set.insert_subset (show e ∈ (⋃₀ P) ∪ I from .inr he) (sub.trans Set.subset_union_left))
    have ie : i ≠ e := fun eq ↦ off (eq ▸ hi)
    have je : j ≠ e := fun eq ↦ off (eq ▸ hj)
    have iff : i ∈ insert e (M e) ↔ j ∈ insert e (M e) := by
      rw [← atLabel,← atLabel,same y hy]
    simpa [signsAt,he,ie,je] using iff
  simp [signsAt,he]

/-- Pick one label per selected pattern. Equality of dual readings first
identifies the circuit, then the pattern within that circuit. -/
theorem labels (dir : Direct U P) (desc : Describes U (⋃₀ P) I M)
    (sub : Q ⊆ P) (many : ∀ C ∈ Q, a < (patternsAt M I C).ncard) :
    ∃ f : Q × Fin (a+1) → E, (∀ i, f i ∈ i.1.val) ∧
      ∀ i j, (∀ x ∈ center (dual U) ((⋃₀ P) ∪ I)ᶜ, x (f i) = x (f j)) → i = j := by
  have choice (C : Q) : Nonempty (Fin (a+1) ↪ ↥(patternsAt M I C.val)) := by
    apply Embedding.nonempty_of_card_le
    rw [Fintype.card_fin,← Nat.card_eq_fintype_card,Nat.card_coe_set_eq]
    exact many C.val C.property
  let patternOf (C : Q) := Classical.choice (choice C)
  choose rep inside eq using fun (C : Q) (i : Fin (a+1)) ↦
    (show ∃ x ∈ C.val, signsAt M I x = (patternOf C i).val from (patternOf C i).property)
  refine ⟨fun i ↦ rep i.1 i.2,fun i ↦ inside _ _,?_⟩
  rintro ⟨C,i⟩ ⟨D,j⟩ same
  have c := sub C.property
  have d := sub D.property
  obtain ⟨y,hy,hit⟩ := word (dir.circuit _ c).dependency
    (show C.val ⊆ (⋃₀ P) ∪ I from (Set.subset_sUnion_of_mem c).trans Set.subset_union_left)
  have live := (hit _).mpr (inside C i)
  change ∀ x ∈ center (dual U) ((⋃₀ P) ∪ I)ᶜ, x (rep C i) = x (rep D j) at same
  rw [same y hy] at live
  have sameCircuit : C = D := by
    apply Subtype.ext
    by_contra ne
    exact Set.disjoint_left.mp (dir.apart _ c _ d ne) ((hit _).mp live) (inside D j)
  subst D
  have signs := same_signs desc (Set.subset_sUnion_of_mem c (inside C i))
    (Set.subset_sUnion_of_mem c (inside C j)) same
  rw [eq,eq] at signs
  have ij := (patternOf C).injective (Subtype.ext signs)
  rw [ij]

end GroupOptimization.GeneralDeltaIP.Grid.Cells
