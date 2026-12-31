import GeneralDeltaChallenges.RepairBlocks
import GeneralDeltaIP.RepairMaximum.Results
import GeneralDeltaIP.RepairThree.Results
import GeneralDeltaIP.RepairPins.Results

/-! # Opening all pair blocks by adjoining one flag -/

namespace GroupOptimization.GeneralDeltaIP.PairRepair

open Relations Block Module
open scoped Classical

/-- Every double flag is already available, so one new flag supplies all
single flags. Each is constant on each block and vanishes off the blocks. -/
theorem addFlag : AddFlag := by
  intro I J _ _ U O P blocks i V
  refine ⟨⟨blocks.toLayout, ?_, ?_⟩, Submodule.finrank_sup_span_singleton (blocks.missing i)⟩
  · intro j
    have base : U ≤ V := le_sup_left
    have unit : flag (P i) ∈ V :=
      (show Submodule.span (ZMod 2) {flag (P i)} ≤ V from le_sup_right)
        (Submodule.mem_span_singleton_self _)
    exact (add_sub_cancel_right (flag (P j)) (flag (P i))) ▸ V.sub_mem (base (blocks.doubles j i)) unit
  intro x hx
  obtain ⟨mem, pins⟩ := mem_cut.mp hx
  obtain ⟨u, hu, z, hz, rfl⟩ := Submodule.mem_sup.mp mem
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hz
  have clear : zeroOn (exterior P) u := by
    intro k hk
    have out : k ∉ P i := fun h ↦ hk (Set.mem_iUnion.mpr ⟨i, h⟩)
    simpa [flag, out] using pins k hk
  intro j a ha b hb
  have same : flag (P i) a = flag (P i) b := by
    by_cases eq : i = j
    · subst j
      simp [flag, ha, hb]
    have off (v) (hv : v ∈ P j) : v ∉ P i :=
      fun hit ↦ Set.disjoint_left.mp (blocks.apart eq) hit hv
    simp [flag, off a ha, off b hb]
  simp only [Pi.add_apply, Pi.smul_apply, same,
    blocks.rigid u (mem_cut.mpr ⟨hu, clear⟩) j a ha b hb]

theorem blockStep_of_drops (cnt : BlockCount) (drop : DropTwo) : BlockStep := by
  intro I J _ _ U O P n lim blocks many
  unfold blockNeed at many
  obtain ⟨i⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card J by omega)
  let V := U ⊔ Submodule.span (ZMod 2) {flag (P i)}
  have sub : U ≤ V := le_sup_left
  obtain ⟨opened, rank⟩ := addFlag U O P blocks i
  obtain ⟨u, atU, best⟩ := maximumExists V O 0
  have le : u ≤ n+1 := by
    obtain ⟨L, sectionL, three, _, rfl⟩ := atU
    exact increase U V O n 1 sub rank.le lim L sectionL three
  obtain ⟨H, D, few⟩ := reducePins V O (exterior P) u atU
  let Y := center (center V H) D
  obtain ⟨B, listsB, charts, cost⟩ := threeCharts_of_basis chartOn Y O few.valid.2.2.1
  have dim : finrank (ZMod 2) Y = u := few.valid.2.2.2
  rw [dim] at cost
  let good := {j | usable (P j) D (⋃ i, B i)}
  have bad : goodᶜ.ncard ≤ budget u := cnt V O P opened u H D few B listsB charts cost
  have mono : budget u ≤ budget (n+1) := by
    unfold budget
    have triple := Nat.mul_le_mul_left 3 le
    exact Nat.add_le_add (Nat.add_le_add triple (Nat.pow_le_pow_right (by decide) le))
      (Nat.pow_le_pow_right (by decide) triple)
  have total := Set.ncard_add_ncard_compl good
  rw [Nat.card_eq_fintype_card] at total
  have pair : ¬good.Subsingleton :=
    fun one ↦ by have := Set.ncard_le_one_iff_subsingleton.mpr one; omega
  obtain ⟨a, ha, b, hb, ne⟩ := Set.not_subsingleton_iff.mp pair
  obtain ⟨Z, sec, three, high⟩ := drop U V O P blocks opened sub rank u H D few B listsB a b ne ha hb
  have gain := high.trans (lim Z sec three)
  refine ⟨by omega, i, ?_⟩
  intro L secL info
  exact (best _ ⟨L, secL, info, (threeLarge _ _ info).lower (by decide), rfl⟩).trans (by omega)

end GroupOptimization.GeneralDeltaIP.PairRepair
