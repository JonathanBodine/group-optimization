import GeneralDeltaIP.AstraRegular.Quadratic
import GeneralDeltaIP.RepairFind.Results
import GeneralDeltaIP.RepairDrop.Results
import GeneralDeltaIP.RepairStep.Results
import GeneralDeltaIP.RepairMarks.Results
import GeneralDeltaIP.RepairCount.Results

/-! # Counting independent block readings in Appendix B.9 -/

set_option autoImplicit false
noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Astra.Regular.Pins

open Binary PairRepair Relations Block Module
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
    (few : FewPins V O (exterior P) u H D) :
    {j | Disjoint (P j) (⋃ i, B i) ∧ Disjoint (P j) (excSet (center V H) D O B)}.ncard
      ≤ u := by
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
  let v : L → Y := fun j ↦ ⟨y j.val,mem _ j.property⟩
  have ind : LinearIndependent (ZMod 2) v := by
    refine Fintype.linearIndependent_iff.mpr fun c eq j ↦ ?_
    obtain ⟨i, hi, ho⟩ := (Set.ncard_pos (P j.val ∩ O).toFinite).mp (by rw [blocks.pair]; decide)
    have hit : i ∈ O \ A := ⟨ho, Set.disjoint_left.mp j.property.1 hi⟩
    have read (a : L) : (v a).val i = if a = j then 1 else 0 := by
      rw [show (v a).val = y a.val from rfl, ← agree _ a.property i hit]
      split
      · subst a
        simp [flag,hi]
      next ne =>
        have out := Set.disjoint_left.mp (blocks.apart (mt Subtype.ext (Ne.symm ne))) hi
        simp [flag,out]
    have e := congrFun (congrArg Y.subtype eq) i
    simp only [map_sum,map_smul,Submodule.subtype_apply,Finset.sum_apply,Pi.smul_apply,read] at e
    simpa using e
  simpa only [Nat.card_eq_fintype_card,Nat.card_coe_set_eq,rank,L] using
    ((Nat.card_coe_set_eq L).symm.trans (Nat.card_eq_fintype_card)).trans_le
      ind.fintype_card_le_finrank

/-- Two pins on a block detect its release coefficient even after restriction. -/
private theorem exceptional (blocks : OpenBlocks V O P)
    (few : FewPins V O (exterior P) u H D)
    (valid : lists (center (center V H) D) O B)
    (charts : ∀ i, chart (center (center V H) D) (B i)) :
    {j | ¬ Disjoint (P j) (excSet (center V H) D O B) ∧ ¬ singlePin (P j) D}.ncard
      ≤ pairs u := by
  let W := center V H
  let L := {j | ¬ Disjoint (P j) (excSet W D O B) ∧ ¬ singlePin (P j) D}
  have pick (j) (hj : j ∈ L) : ∃ x, ∃ d ∈ P j, d ∈ D ∧ release W D d x ∧
      Exceptional (center W D) O B x := by
    obtain ⟨d, hd, hdD, x, rel, exc⟩ := Set.not_disjoint_iff.mp hj.1
    exact ⟨x, d, hd, hdD, rel, exc⟩
  choose! x d dj hd rel exc using pick
  let K := exterior P
  let f := restrictCoords (ZMod 2) K
  obtain ⟨Q,_,bound,irreg⟩ := (exchange.2 V O K u H D few).2 B valid charts
  let v : L → Q := fun j ↦ ⟨f (x j.val),
    (irreg _ (hd _ j.property) _ (rel _ j.property) (exc _ j.property)).1⟩
  have ind : LinearIndependent (ZMod 2) v := by
    refine Fintype.linearIndependent_iff.mpr fun c eq j ↦ ?_
    let z := ∑ a : L, c a • x a.val
    have zero : f z = 0 := by
      have e := congrArg Q.subtype eq
      rw [map_sum,map_zero] at e
      simpa only [v,z,map_sum,map_smul,Submodule.subtype_apply] using e
    have cut : z ∈ center V K := by
      refine mem_cut.mpr ⟨V.sum_mem fun a _ ↦ V.smul_mem _ (cut_le V H (rel _ a.property).1),
        fun i hi ↦ congrFun zero ⟨i,hi⟩⟩
    have read (i) (hi : i ∈ D) (ij : i ∈ P j.val) :
        z i = c j * if i = d j.val j.property then 1 else 0 := by
      simp only [z,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
      rw [Finset.sum_eq_single j, (rel _ j.property).2 i hi]
      · intro a _ ne
        have out : i ≠ d a.val a.property := fun e ↦
          Set.disjoint_left.mp (blocks.apart (mt Subtype.ext (Ne.symm ne))) ij
            (e.symm ▸ dj _ a.property)
        simp [(rel _ a.property).2 i hi,out]
      simp
    by_contra nz
    apply j.property.2
    refine ⟨_,hd _ j.property,dj _ j.property,fun i hi ij ↦ ?_⟩
    by_contra ne
    have e := blocks.rigid _ cut j.val _ (dj _ j.property) i ij
    rw [read _ (hd _ j.property) (dj _ j.property),read i hi ij] at e
    simp [ne,nz] at e
  exact ((Nat.card_coe_set_eq L).symm.trans Nat.card_eq_fintype_card).trans_le
    (ind.fintype_card_le_finrank.trans bound)

private theorem count :
  ∀ {I J : Type} [Fintype I] [Fintype J] (V : Space I) (O : Set I) (P : J → Set I),
    OpenBlocks V O P → ∀ (u : ℕ) (H D : Set I), FewPins V O (exterior P) u H D →
    let Y := center (center V H) D
    ∀ B, lists Y O B → (∀ i, chart Y (B i)) → (⋃ i, B i).ncard ≤ 3*u →
    {j | ¬usable (P j) D (⋃ i, B i)}.ncard ≤ 4*u+pairs u := by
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
  have middle : N.ncard ≤ u := ordinary blocks few
  have right : Q.ncard ≤ pairs u := exceptional blocks few valid charts
  rw [show 4*u = 3*u+u by omega]
  exact (Set.ncard_le_ncard cover).trans ((Set.ncard_union_le _ _).trans
    (Nat.add_le_add ((Set.ncard_union_le _ _).trans (Nat.add_le_add left middle)) right))

private theorem step :
  ∀ {I J : Type} [Fintype I] [Fintype J] (U : Space I) (O : Set I) (P : J → Set I) (n : ℕ),
    Limit U O n → Blocks U O P → limitBlocks n ≤ Fintype.card J →
    0 < n ∧ ∃ i, Limit (U ⊔ Submodule.span (ZMod 2) {flag (P i)}) O (n-1) := by
  intro I J _ _ U O P n lim blocks many
  unfold limitBlocks at many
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
  have bad : goodᶜ.ncard ≤ 4*u+pairs u := count V O P opened u H D few B listsB charts cost
  have mono := pairs_mono le
  have total := Set.ncard_add_ncard_compl good
  rw [Nat.card_eq_fintype_card] at total
  have pair : ¬good.Subsingleton :=
    fun one ↦ by have := Set.ncard_le_one_iff_subsingleton.mpr one; omega
  obtain ⟨a, ha, b, hb, ne⟩ := Set.not_subsingleton_iff.mp pair
  obtain ⟨Z, sec, three, high⟩ := dropTwo U V O P blocks opened sub rank u H D few B listsB a b ne ha hb
  have gain := high.trans (lim Z sec three)
  refine ⟨by omega, i, ?_⟩
  intro L secL info
  exact (best _ ⟨L, secL, info, (threeLarge _ _ info).lower (by decide), rfl⟩).trans (by omega)

theorem largeClean : LargeClean := by
  intro E M _ _ U n _ even lim V sec clean high
  let O := output E M
  have large : Large V O 3 := (markIdentities V).mp clean
  unfold limitClean at high
  have sep : sees V O := by
    intro x hx hz
    by_contra nz
    have h := large _ hx nz
    have empty : Function.support x ∩ O = ∅ := Set.eq_empty_of_forall_notMem
      (fun i hi ↦ hi.1 (hz i hi.2))
    simp [size,empty] at h
  obtain ⟨D,sub,ch,card⟩ := chartOn V O sep
  choose! f mem unit using (onUnits V D).mp ch.2
  have idn : IdentityRows V D f := ⟨ch,fun i hi ↦ ⟨mem i hi,unit i hi⟩⟩
  let b := 2*(n+1) + 2^(n+1)*limitBlocks n
  rw [← card] at high
  have pos : 1 ≤ b := by unfold b; omega
  have threshold : n + 2^(2*n+1)*b < D.ncard := by
    refine lt_of_le_of_lt ?_ high
    unfold b
    gcongr
    omega
  obtain ⟨S,p,g,double,big⟩ :=
    markCopies V O D f n b idn sub (lim.section sec) large pos threshold
  obtain ⟨T,ts,many,phys⟩ :=
    physicalClass O S f n (limitBlocks n) (boundPhysTwin _ _ _ _ _ _ _ _ idn
      (lim.section sec) double) big
  have three : 3 ≤ T.ncard := by unfold limitBlocks at many; omega
  obtain ⟨P,blocks⟩ := identifyBlocks U V O D S T f p g sec idn double ts three phys large
  have many' : limitBlocks n ≤ Fintype.card T := by
    rw [← Nat.card_eq_fintype_card,Nat.card_coe_set_eq]
    exact many.le
  obtain ⟨_,i,small⟩ := step U O P n lim blocks many'
  exact ⟨_,le_sup_left,evenFlag _ _ even (blocks.pair i),(addFlag U O P blocks i).2,small⟩

end GroupOptimization.GeneralDeltaIP.Astra.Regular.Pins
