import GeneralDeltaChallenges.RepairInterval
import GeneralDeltaIP.RepairThree.Results
import GeneralDeltaIP.RepairChart.Results
import GeneralDeltaIP.RepairUnits.Results
import GeneralDeltaIP.RepairBasics.Results
import GeneralDeltaIP.GroupFresh.Basic

/-! # Exact ranks and the extra dimension from a long projected atom -/

namespace GroupOptimization.GeneralDeltaIP.PairRepair

open Module Function Relations Block
open scoped Classical

theorem exactRank : ExactRank := by
  rintro I _ U O n ⟨V,sec,three,le⟩
  have detect : sees V Set.univ := fun x _ zero ↦ funext fun i ↦ zero i trivial
  obtain ⟨B,_,basis,card⟩ := chartOn V Set.univ detect
  obtain ⟨D,sub,hd⟩ := Set.exists_subset_card_eq
    (show finrank (ZMod 2) V - n ≤ B.ncard by omega)
  have free : onto V D := by
    intro y
    obtain ⟨x,hx,eq⟩ := basis.2 y
    exact ⟨x,hx,fun i hi ↦ eq i (sub hi)⟩
  have good := three.restrict (cut_le V D)
  refine ⟨center V D,section_cut sec D,good,(threeLarge _ _ good).lower (by decide),?_⟩
  have rank := (rankRules V D).2.2
  rw [(rankRules V D).2.1.mp free,hd] at rank
  exact Nat.add_left_cancel (rank.trans (Nat.sub_add_cancel le).symm)

/-- Pinning the zeros of an atom on K leaves exactly one dimension
above the section pinned on K. Its new words all lift that atom. -/
private theorem atom_line {I : Type} [Fintype I] {U : Space I} {K O : Set I}
    {x : Bits I} {m s : ℕ} (atom : Atom U K x)
    (rank : finrank (ZMod 2) (center U K) = s) (large : Large (center U K) O m)
    (bound : 2*s+2 ≤ m) (long : ∀ y ∈ U, (∀ i ∈ K, x i = y i) → m < size O y) :
    rankAt U O m (s+1) := by
  let V := center U (K \ support x)
  have fiber (y) (hy : y ∈ V) (nz : ¬ zeroOn K y) : ∀ i ∈ K, x i = y i := by
    have sub : support y ∩ K ⊆ support x ∩ K := by
      rintro j ⟨hit,hj⟩
      exact ⟨by_contra fun miss ↦ hit ((mem_cut.mp hy).2 j ⟨hj,miss⟩),hj⟩
    exact fun i hi ↦ (atom.2.2 y (cut_le _ _ hy) nz sub i hi).symm
  have heavy : Large V O m := by
    intro y hy live
    by_cases zero : zeroOn K y
    · exact large y (mem_cut.mpr ⟨cut_le _ _ hy,zero⟩) live
    exact long y (cut_le _ _ hy) (fiber y hy zero)
  obtain ⟨i,hi,hit⟩ : ∃ i ∈ K, x i ≠ 0 := by
    by_contra! miss
    exact atom.2.1 miss
  have eq : center V {i} = center U K := by
    apply le_antisymm
    · intro y hy
      obtain ⟨hv,zero⟩ := mem_cut.mp hy
      refine mem_cut.mpr ⟨cut_le _ _ hv,?_⟩
      by_contra nz
      exact hit ((fiber y hv nz i hi).trans (zero i rfl))
    intro y hy
    exact mem_cut.mpr ⟨cut_sub le_rfl Set.sdiff_subset hy,
      fun j hj ↦ (mem_cut.mp hy).2 j (Set.singleton_subset_iff.mpr hi hj)⟩
  have free : onto V {i} := by
    apply (onUnits V {i}).mpr
    rintro _ rfl
    have mem : x ∈ V := mem_cut.mpr ⟨atom.1,fun j hj ↦ by_contra fun h ↦ hj.2 h⟩
    refine ⟨x,mem,?_⟩
    rintro _ rfl
    rw [ite_eq_left rfl]
    exact (by decide : ∀ a : ZMod 2, a ≠ 0 → a = 1) _ hit
  have dim := (rankRules V {i}).2.2
  rw [(rankRules V {i}).2.1.mp free,Set.ncard_singleton,eq,rank,add_comm] at dim
  refine ⟨V,⟨K \ support x,rfl⟩,?_,heavy,dim.symm⟩
  have three := wideThree_of_basis chartOn V O ∅
    (heavy.lower (by rw [Set.ncard_empty,← dim]; omega))
  simpa using three

theorem elementaryLine : ElementaryLine := by
  intro I _ U O m bound x elem long
  have atom : Atom U Set.univ x := by
    refine ⟨elem.1,fun zero ↦ elem.2.1 (funext fun i ↦ zero i trivial),?_⟩
    intro y hy nz sub
    have live : y ≠ 0 := fun h ↦ nz (fun i _ ↦ congrFun h i)
    simp only [Set.inter_univ] at sub
    have eq := bits_equal (Set.Subset.antisymm sub (elem.2.2 y hy live sub))
    exact fun i _ ↦ congrFun eq i
  refine atom_line (s := 0) atom ?_ ?_ bound ?_
  · rw [cut_all,finrank_bot]
  · rw [cut_all]
    exact fun y hy ny ↦ (ny hy).elim
  intro y _ eq
  rwa [← show x = y from funext fun i ↦ eq i trivial]

theorem shortOnFlat : ShortOnFlat := by
  intro I _ U O K m s bound limit rank large x atom
  by_contra! long
  exact (Nat.lt_irrefl s) (limit.2 _ (atom_line atom rank large bound long))

end GroupOptimization.GeneralDeltaIP.PairRepair
