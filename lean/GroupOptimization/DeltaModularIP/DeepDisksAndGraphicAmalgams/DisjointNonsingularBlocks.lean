import GroupOptimization.DeltaModularIP.DeepDisksAndGraphicAmalgams.Definitions

noncomputable section

namespace GroupOptimization.DeltaModularIP.Disk

open Module Function Filter GroupSFM.Machine
open scoped Classical

variable {K U E F I J O R C : Type} [Field K] {n r h : ℕ}

variable {G : Graph U E}

open PlaneWall (Sphere)

private def disjointNonsingularBlocks_aux_rows (A : Matrix I J K) (X : Set I) :=
  Submodule.span K (Set.range fun i : X ↦ A i.val)

private theorem disjointNonsingularBlocks_aux_interpolate [Fintype I] [Fintype J]
    (A : Matrix I J K) (X : Set I) (Y : Set J) (size : X.ncard = Y.ncard) :
    nonsingular A X Y ↔ ∀ y : Y → K, ∃ w ∈ disjointNonsingularBlocks_aux_rows A X,
      ∀ j : Y, w j.val = y j := by
  let V := disjointNonsingularBlocks_aux_rows A X
  have eq : (A.submatrix (Subtype.val : X → I) (Subtype.val : Y → J)).rank =
      finrank K (proj V Y) := by
    rw [Matrix.rank_eq_finrank_span_row]
    unfold proj V disjointNonsingularBlocks_aux_rows
    rw [Submodule.map_span, ← Set.range_comp]
    rfl
  rw [nonsingular, eq, and_iff_right size, size, ← disjointNonsingularBlocks_aux_card Y,
    ← finrank_pi K]
  constructor
  · intro h y
    have hy : y ∈ proj V Y := by rw [Submodule.eq_top_of_finrank_eq h]; trivial
    obtain ⟨w, hw, rfl⟩ := hy
    exact ⟨w, hw, fun _ ↦ rfl⟩
  · intro h
    have top : proj V Y = ⊤ := by
      apply top_unique
      intro y _
      obtain ⟨w, hw, he⟩ := h y
      exact ⟨w, hw, funext he⟩
    rw [top, finrank_top]

-- A nonzero residual supplies the new pivot for one of the blocks.
private theorem disjointNonsingularBlocks_aux_pivot [Fintype I] [Fintype J]
    {A : Matrix I J K} {X : Set I} {Y : Set J} (block : nonsingular A X Y)
    {i : I} (hi : i ∉ X) {d : J} (hd : d ∉ Y) {w : J → K}
    (hw : w ∈ disjointNonsingularBlocks_aux_rows A X) (agree : ∀ j : Y, w j.val = A i j.val)
    (ne : (A i - w) d ≠ 0) : nonsingular A (insert i X) (insert d Y) := by
  have sub : disjointNonsingularBlocks_aux_rows A X ≤
      disjointNonsingularBlocks_aux_rows A (insert i X) := by
    apply Submodule.span_mono
    rintro _ ⟨x, rfl⟩
    exact ⟨⟨x, Set.mem_insert_of_mem _ x.property⟩, rfl⟩
  have mem : A i ∈ disjointNonsingularBlocks_aux_rows A (insert i X) :=
    Submodule.subset_span ⟨⟨i, Set.mem_insert _ _⟩, rfl⟩
  apply (disjointNonsingularBlocks_aux_interpolate A _ _ (by
    rw [Set.ncard_insert_of_notMem hi, Set.ncard_insert_of_notMem hd, block.1])).mpr
  intro y
  obtain ⟨v, hv, eq⟩ := (disjointNonsingularBlocks_aux_interpolate A X Y block.1).mp block
    (fun j ↦ y ⟨j, Set.mem_insert_of_mem _ j.property⟩)
  let c := (y ⟨d, Set.mem_insert _ _⟩ - v d) / (A i - w) d
  refine ⟨v + c • (A i - w), Submodule.add_mem _ (sub hv)
    (Submodule.smul_mem _ _ (Submodule.sub_mem _ mem (sub hw))), ?_⟩
  rintro ⟨j, hj⟩
  change v j + c * (A i - w) j = _
  rcases hj with rfl | hj
  · rw [show c * (A i - w) j = _ from div_mul_cancel₀ _ ne, add_sub_cancel]
  · rw [Pi.sub_apply, agree ⟨j, hj⟩, sub_self, mul_zero, add_zero]
    exact eq ⟨j, hj⟩

private theorem disjointNonsingularBlocks_aux_choice [Fintype J] {q : ℕ}
    (S : Fin q → Set J) (large : ∀ i, q ≤ (S i).ncard) :
    ∃ d : Fin q → J, Injective d ∧ ∀ i, d i ∈ S i := by
  have hall : ∀ s : Finset (Fin q), s.card ≤ (s.biUnion fun i ↦ (S i).toFinset).card := by
    intro s
    rcases s.eq_empty_or_nonempty with rfl | ⟨i, hi⟩
    · simp
    have le := Finset.card_le_univ s
    rw [Fintype.card_fin] at le
    refine (le.trans (large i)).trans ?_
    rw [Set.ncard_eq_toFinset_card']
    exact Finset.card_le_card fun _ hx ↦ Finset.mem_biUnion.mpr ⟨i, hi, hx⟩
  obtain ⟨d, inj, mem⟩ :=
    (Finset.all_card_le_biUnion_card_iff_existsInjective' (fun i ↦ (S i).toFinset)).mp hall
  exact ⟨d, inj, fun i ↦ Set.mem_toFinset.mp (mem i)⟩

private theorem disjointNonsingularBlocks_aux_lower [Fintype I] [Fintype J]
    {A B : Matrix I J K} {q : ℕ} {X : Set I} {Y : Fin q → Set J}
    (disj : Pairwise (Disjoint on Y)) (blocks : ∀ j, nonsingular A X (Y j))
    (small : ∀ i, (support (B i)).ncard < q) : X.ncard ≤ q * (A-B).rank := by
  let Z := fun j ↦ {i ∈ X | ∀ d ∈ Y j, B i d = 0}
  have cover : X ⊆ ⋃ j, Z j := by
    intro i hi
    apply Set.mem_iUnion.mpr
    by_contra fail
    have pick : ∀ j, ∃ d ∈ Y j, B i d ≠ 0 := by
      intro j
      by_contra! h
      exact fail ⟨j, hi, h⟩
    choose d mem nz using pick
    have inj : Injective (fun j ↦ (⟨d j, nz j⟩ : support (B i))) := by
      intro j l he
      have eq : d j = d l := congrArg Subtype.val he
      by_contra ne
      exact Set.disjoint_left.mp (disj ne) (mem j) (eq.symm ▸ mem l)
    have le := Fintype.card_le_of_injective _ inj
    rw [Fintype.card_fin, disjointNonsingularBlocks_aux_card] at le
    exact (small i).not_ge le
  have bound (j : Fin q) : (Z j).ncard ≤ (A-B).rank := by
    let M := A.submatrix (Subtype.val : X → I) (Subtype.val : Y j → J)
    have li : LinearIndependent K M.row := by
      apply linearIndependent_iff_card_eq_finrank_span.mpr
      rw [Set.finrank, ← Matrix.rank_eq_finrank_span_row,
        disjointNonsingularBlocks_aux_card]
      exact (blocks j).2.symm
    let f : Z j → X := fun i ↦ ⟨i, i.property.1⟩
    have inj : Injective f := fun _ _ he ↦ Subtype.ext (congrArg (Subtype.val : X → I) he)
    let N := (A-B).submatrix (Subtype.val : Z j → I) (Subtype.val : Y j → J)
    have eq : N.row = M.row ∘ f := by
      funext i d
      change A i.val d.val - B i.val d.val = A i.val d.val
      rw [i.property.2 _ d.property, sub_zero]
    have li' : LinearIndependent K N.row := eq.symm ▸ li.comp f inj
    rw [← disjointNonsingularBlocks_aux_card, ← li'.rank_matrix]
    exact Matrix.rank_submatrix_le _ _ _
  refine (Set.ncard_le_ncard cover).trans ((Set.ncard_iUnion_le_of_fintype Z).trans ?_)
  simpa using Finset.sum_le_sum (s := Finset.univ) (fun j _ ↦ bound j)

private theorem disjointNonsingularBlocks_aux_rank [Fintype I] [Fintype J]
    {A : Matrix I J K} {X : Set I} {C : Set J} (w : I → J → K)
    (hw : ∀ i, w i ∈ disjointNonsingularBlocks_aux_rows A X)
    (B : Matrix I J K) (out : ∀ i j, j ∉ C → B i j = (A i - w i) j) :
    (A-B).rank ≤ X.ncard + C.ncard := by
  let V := disjointNonsingularBlocks_aux_rows A X
  let W := LinearMap.ker (read K (Subtype.val : ↥(Cᶜ) → J))
  have dimV : finrank K V ≤ X.ncard := by
    rw [← disjointNonsingularBlocks_aux_card X]
    exact finrank_range_le_card _
  have dimW : finrank K W ≤ C.ncard := by
    let f := (read K (Subtype.val : C → J)).comp W.subtype
    have inj : Injective f := by
      intro x y he
      ext j
      by_cases hj : j ∈ C
      · exact congrFun he ⟨j,hj⟩
      · have hx : x.val j = 0 := congrFun (LinearMap.mem_ker.mp x.property) ⟨j,hj⟩
        have hy : y.val j = 0 := congrFun (LinearMap.mem_ker.mp y.property) ⟨j,hj⟩
        exact hx.trans hy.symm
    simpa only [finrank_pi, disjointNonsingularBlocks_aux_card] using
      LinearMap.finrank_le_finrank_of_injective inj
  have sub : Submodule.span K (Set.range (A-B).row) ≤ V ⊔ W := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    refine Submodule.mem_sup.mpr ⟨w i, hw i, (A-B).row i - w i, ?_, add_sub_cancel _ _⟩
    apply LinearMap.mem_ker.mpr
    funext j
    change A i j.val - B i j.val - w i j.val = 0
    rw [out i _ j.property, Pi.sub_apply]
    ring
  rw [Matrix.rank_eq_finrank_span_row]
  refine (Submodule.finrank_mono sub).trans ?_
  have := Submodule.finrank_sup_add_finrank_inf_eq V W
  omega

/-- Lemma 8.2 (Disjoint nonsingular blocks). The largest common row set for q
disjoint blocks and the least rank of a change to sparse rows bound one another. -/
theorem disjointNonsingularBlocks [Fintype I] [Fintype J] (A : Matrix I J K)
    (q : ℕ) (hq : 1 ≤ q) :
    let t := witnessSize A q
    let ρ := sparseRank A q
    t ≤ q*ρ ∧ ρ ≤ (q+1)*t := by
  let sizes := {t | ∃ (X : Set I) (Y : Fin q → Set J), X.ncard = t ∧
    Pairwise (Disjoint on Y) ∧ ∀ j, nonsingular A X (Y j)}
  have bdd : BddAbove sizes := by
    refine ⟨Nat.card I, ?_⟩
    rintro _ ⟨X, _, rfl, _⟩
    exact Set.ncard_le_card X
  have ne : sizes.Nonempty := by
    refine ⟨0, ∅, fun _ ↦ ∅, Set.ncard_empty _, fun _ _ _ ↦ disjoint_bot_left, fun _ ↦ ?_⟩
    apply (disjointNonsingularBlocks_aux_interpolate A _ _ (by simp)).mpr
    exact fun _ ↦ ⟨0, Submodule.zero_mem _, fun j ↦ (Set.notMem_empty _ j.property).elim⟩
  obtain ⟨X, Y, size, disj, blocks⟩ := Nat.sSup_mem ne bdd
  change X.ncard = witnessSize A q at size
  dsimp only
  rw [← size]
  constructor
  · have sparse : {ρ | ∃ B : Matrix I J K, (∀ i, (support (B i)).ncard < q) ∧
        (A-B).rank = ρ}.Nonempty := by
      refine ⟨_, 0, fun i ↦ ?_, rfl⟩
      change (support (0 : J → K)).ncard < q
      simpa using (show 0 < q from hq)
    obtain ⟨B, small, rank⟩ := Nat.sInf_mem sparse
    change (A-B).rank = sparseRank A q at rank
    rw [← rank]
    exact disjointNonsingularBlocks_aux_lower disj blocks small
  let C := ⋃ j, Y j
  have card : C.ncard ≤ q * X.ncard := by
    refine (Set.ncard_iUnion_le_of_fintype Y).trans ?_
    simp [fun j ↦ (blocks j).1.symm]
  -- If every interpolation left at least q choices, all blocks could grow.
  have reduce (i : I) : ∃ w ∈ disjointNonsingularBlocks_aux_rows A X,
      (support (A i - w) \ C).ncard < q := by
    by_cases hi : i ∈ X
    · refine ⟨A i, Submodule.subset_span ⟨⟨i,hi⟩,rfl⟩, ?_⟩
      simpa using (show 0 < q from hq)
    have interp (j : Fin q) := (disjointNonsingularBlocks_aux_interpolate A X (Y j)
      (blocks j).1).mp (blocks j) (fun y ↦ A i y.val)
    choose w hw agree using interp
    by_contra! fail
    obtain ⟨d, inj, good⟩ := disjointNonsingularBlocks_aux_choice
      (fun j ↦ support (A i - w j) \ C) (fun j ↦ fail _ (hw j))
    have away (j l : Fin q) : d j ∉ Y l := fun h ↦ (good j).2 (Set.mem_iUnion.mpr ⟨l,h⟩)
    have bigger : (insert i X).ncard ∈ sizes := by
      refine ⟨_, fun j ↦ insert (d j) (Y j), rfl, ?_, fun j ↦
        disjointNonsingularBlocks_aux_pivot (blocks j) hi (away j j)
          (hw j) (agree j) (good j).1⟩
      intro j l hjl
      apply Set.disjoint_left.mpr
      rintro x (rfl | hx) hy
      · rcases hy with eq | mem
        · exact hjl (inj eq)
        · exact away _ _ mem
      · rcases hy with rfl | mem
        · exact away _ _ hx
        · exact Set.disjoint_left.mp (disj hjl) hx mem
    have le : (insert i X).ncard ≤ witnessSize A q := le_csSup bdd bigger
    rw [Set.ncard_insert_of_notMem hi, ← size] at le
    omega
  choose w hw small using reduce
  let B := Matrix.of fun i j ↦ if j ∈ C then 0 else (A i - w i) j
  have few (i : I) : (support (B i)).ncard < q := by
    refine lt_of_le_of_lt (Set.ncard_le_ncard ?_) (small i)
    intro j hj
    by_cases h : j ∈ C
    · exact (hj (ite_eq_left h)).elim
    · exact ⟨fun hz ↦ hj ((ite_eq_right h).trans hz), h⟩
  calc
    sparseRank A q ≤ (A-B).rank := Nat.sInf_le ⟨B, few, rfl⟩
    _ ≤ X.ncard + C.ncard :=
      disjointNonsingularBlocks_aux_rank w hw B (fun _ _ h ↦ ite_eq_right h)
    _ ≤ (q+1)*X.ncard := by rw [add_mul, one_mul, add_comm]; exact Nat.add_le_add_right card _

end GroupOptimization.DeltaModularIP.Disk
end
