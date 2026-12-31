import GeneralDeltaChallenges.RepairBlocks
import GeneralDeltaIP.RepairCount.Results
import GeneralDeltaIP.RepairPins.Results

/-! # Counting the blocks that cannot be released individually -/

namespace GroupOptimization.GeneralDeltaIP.PairRepair

open Relations Block Module
open scoped Classical

variable {I J : Type} [Fintype I] [Fintype J] {V : Space I} {O H D : Set I}
    {P : J → Set I} {u : ℕ} {B : Fin 3 → Set I}

omit [Fintype J] in
private theorem touching (layout : Layout O P) (A : Set I) :
    {j | ¬ Disjoint (P j) A}.ncard ≤ A.ncard := by
  let L := {j | ¬ Disjoint (P j) A}
  have pick (j : L) : ∃ i : A, i.val ∈ P j.val := by
    obtain ⟨i, hi, ha⟩ := Set.not_disjoint_iff.mp j.property
    exact ⟨⟨i, ha⟩, hi⟩
  choose f mem using pick
  have inj : Function.Injective f := by
    intro i j eq
    apply Subtype.ext
    by_contra ne
    exact Set.disjoint_left.mp (layout.apart ne) (mem i) (eq.symm ▸ mem j)
  simpa only [Nat.card_coe_set_eq, L] using Nat.card_le_card_of_injective f inj

/-- A block away from all chart positions and exceptional pins leaves its
own pair of marks in the readings of the pinned space. -/
private theorem ordinary (blocks : OpenBlocks V O P)
    (few : FewPins V O (exterior P) u H D)
    (charts : ∀ i, chart (center (center V H) D) (B i)) :
    {j | Disjoint (P j) (⋃ i, B i) ∧ Disjoint (P j) (excSet (center V H) D O B)}.ncard
      ≤ 2^u := by
  let W := center V H
  let Y := center W D
  let A := ⋃ i, B i
  let L := {j | Disjoint (P j) A ∧ Disjoint (P j) (excSet W D O B)}
  have pick (j) (hj : j ∈ L) : ∃ y ∈ Y, ∀ i ∈ O \ A, flag (P j) i = y i := by
    have mem : flag (P j) ∈ W := by
      refine mem_cut.mpr ⟨blocks.singles j, fun i hi ↦ ?_⟩
      exact Set.indicator_of_notMem (fun h ↦ few.valid.1 hi (Set.mem_iUnion.mpr ⟨j, h⟩)) _
    apply clearPins W D O B (freePins V O _ u H D few) _ mem
    intro i hi
    exact Set.indicator_of_notMem (fun h ↦ Set.disjoint_left.mp hj.2 h hi) _
  choose! y mem agree using pick
  have rank : finrank (ZMod 2) Y = u := few.valid.2.2.2
  have card : (B 0).ncard = u :=
    ((rankRules Y _).2.1.mp (charts 0).2).symm.trans
      (((rankRules Y _).1.mp (charts 0).1).trans rank)
  rw [← card]
  apply countPatterns (B 0) L y
  intro j hj k hk same
  have eq := (charts 0).1.agree (mem j hj) (mem k hk) same
  by_contra ne
  obtain ⟨i, hi, ho⟩ := (Set.ncard_pos (P j ∩ O).toFinite).mp (by rw [blocks.pair]; decide)
  have hit : i ∈ O \ A := ⟨ho, Set.disjoint_left.mp hj.1 hi⟩
  have diff := (agree j hj i hit).trans ((congrFun eq i).trans (agree k hk i hit).symm)
  have out := Set.disjoint_left.mp (blocks.apart ne) hi
  simp [flag, hi, out] at diff

/-- Equal release patterns force the difference to be constant on the
first block. A second pin in that block would read zero instead of one. -/
private theorem exceptional (cmp : CompareReleases) (blocks : OpenBlocks V O P)
    (few : FewPins V O (exterior P) u H D)
    (valid : lists (center (center V H) D) O B)
    (charts : ∀ i, chart (center (center V H) D) (B i)) :
    {j | ¬ Disjoint (P j) (excSet (center V H) D O B) ∧ ¬ singlePin (P j) D}.ncard
      ≤ 2^(⋃ i, B i).ncard := by
  let W := center V H
  let L := {j | ¬ Disjoint (P j) (excSet W D O B) ∧ ¬ singlePin (P j) D}
  have pick (j) (hj : j ∈ L) : ∃ x, ∃ d ∈ P j, d ∈ D ∧ release W D d x ∧
      Exceptional (center W D) O B x := by
    obtain ⟨d, hd, hdD, x, rel, exc⟩ := Set.not_disjoint_iff.mp hj.1
    exact ⟨x, d, hd, hdD, rel, exc⟩
  choose! x chosen using pick
  apply countPatterns (⋃ i, B i) L x
  intro j hj k hk same
  obtain ⟨d, dj, hd, rx, ex⟩ := chosen j hj
  obtain ⟨f, fk, hf, rz, ez⟩ := chosen k hk
  have eq := cmp V O (exterior P) u H D few B valid charts d hd _ rx ex f hf _ rz ez same
  have diff : x j - x k ∈ center V (exterior P) :=
    mem_cut.mpr ⟨V.sub_mem (cut_le V H rx.1) (cut_le V H rz.1),
      fun i hi ↦ sub_eq_zero.mpr (eq i hi)⟩
  by_contra ne
  apply hj.2
  refine ⟨d, hd, dj, fun i hi ij ↦ ?_⟩
  by_contra nd
  have df : d ≠ f := fun e ↦ Set.disjoint_left.mp (blocks.apart ne) dj (e.symm ▸ fk)
  have nf : i ≠ f := fun e ↦ Set.disjoint_left.mp (blocks.apart ne) ij (e.symm ▸ fk)
  have bad := blocks.rigid _ diff j d dj i ij
  simp only [Pi.sub_apply, rx.2 d hd, rz.2 d hd, rx.2 i hi, rz.2 i hi,
    ite_eq_right df, ite_eq_right nd, ite_eq_right nf, sub_zero] at bad
  exact one_ne_zero bad

theorem blockCount_of_compare (cmp : CompareReleases) : BlockCount := by
  intro I J _ _ V O P blocks u H D few Y B valid charts small
  let A := ⋃ i, B i
  let F := excSet (center V H) D O B
  let L := {j | ¬ Disjoint (P j) A}
  let N := {j | Disjoint (P j) A ∧ Disjoint (P j) F}
  let Q := {j | ¬ Disjoint (P j) F ∧ ¬ singlePin (P j) D}
  have cover : {j | ¬usable (P j) D A} ⊆ (L ∪ N) ∪ Q := by
    intro j hj
    by_cases hit : Disjoint (P j) A
    · by_cases clear : Disjoint (P j) F
      · exact .inl (.inr ⟨hit, clear⟩)
      exact .inr ⟨clear, fun single ↦ hj ⟨hit, single⟩⟩
    exact .inl (.inl hit)
  have left : L.ncard ≤ 3*u := (touching blocks.toLayout A).trans small
  have middle : N.ncard ≤ 2^u := ordinary blocks few charts
  have right : Q.ncard ≤ 2^(3*u) :=
    (exceptional cmp blocks few valid charts).trans (Nat.pow_le_pow_right (by decide) small)
  exact (Set.ncard_le_ncard cover).trans ((Set.ncard_union_le _ _).trans
    (Nat.add_le_add ((Set.ncard_union_le _ _).trans (Nat.add_le_add left middle)) right))

end GroupOptimization.GeneralDeltaIP.PairRepair
