import GeneralDeltaChallenges.InterpolationLocal

/-! # Local witnesses by changing one generator column at a time -/

namespace GroupOptimization.GeneralDeltaIP.Interpolation

open Relations PairRepair Binary Function
open scoped Classical

private theorem agree_codes {I : Type} {k : ℕ} {v w : Fin k → Bits I} {A : Set I}
    (miss : ¬ (A ∩ changes v w).Nonempty) {y : Bits I} (hy : y ∈ codes w) :
    ∃ x ∈ codes v, ∀ i ∈ A, x i = y i := by
  let p := restrictCoords (ZMod 2) A
  have agree : p ∘ v = p ∘ w := by
    funext j i
    exact Classical.byContradiction fun ne ↦ miss ⟨i.val, i.property, j, ne⟩
  have same : (codes v).map p = (codes w).map p := by
    rw [codes, codes, Submodule.map_span, Submodule.map_span, ← Set.range_comp,
      ← Set.range_comp, agree]
  have hit : p y ∈ (codes v).map p := same.symm ▸
    (show p y ∈ (codes w).map p from ⟨y, hy, rfl⟩)
  obtain ⟨x, hx, eq⟩ := hit
  exact ⟨x, hx, fun i hi ↦ congrFun eq ⟨i, hi⟩⟩

theorem failedRow_of_rank (cr : CodeRank) (ub : UnionBound) : FailedRow := by
  intro I J _ _ f D C k v bad
  have fail : ¬ fits f D C (codes v) := fun fit ↦ bad ⟨_, (cr k v).1, fit⟩
  unfold fits at fail
  push Not at fail
  obtain ⟨j, hj, far⟩ := fail
  have pick (x : codes v) : ∃ B ⊆ support (f j - x.val) ∩ C, B.ncard = 3 :=
    Set.exists_subset_card_eq (far x.val x.property)
  choose F sub card using pick
  let A := ⋃ x ∈ (Set.univ : Set (codes v)), F x
  have inc (x : codes v) : F x ⊆ A :=
    Set.subset_iUnion₂_of_subset x (Set.mem_univ x) Set.Subset.rfl
  refine ⟨j, hj, A, ?_, ?_, ?_⟩
  · exact Set.iUnion₂_subset fun x _ ↦ (sub x).trans Set.inter_subset_right
  · have count := ub Set.univ F 3 (fun x _ ↦ (card x).le)
    rw [Set.ncard_univ, Nat.card_eq_fintype_card, mul_comm] at count
    exact count.trans (Nat.mul_le_mul_left 3 (cr k v).2)
  intro w fit
  obtain ⟨y, hy, few⟩ := fit j rfl
  by_contra miss
  obtain ⟨x, hx, agree⟩ := agree_codes miss hy
  let u : codes v := ⟨x, hx⟩
  have le : F u ⊆ support (f j - y) ∩ C := by
    intro i hi
    obtain ⟨nz, inside⟩ := sub u hi
    refine ⟨?_, inside⟩
    change f j i - y i ≠ 0
    rw [← agree i (inc u hi)]
    exact nz
  have impossible := (Set.ncard_le_ncard le).trans few
  rw [card] at impossible
  omega

theorem localWitness_of_failure (h : FailedRow) (ub : UnionBound) : LocalWitness := by
  intro I J _ _ f D C k bad r
  induction r with
  | zero =>
    intro v
    obtain ⟨j, hj, A, _, _, detect⟩ := h f D C k v bad
    refine ⟨{j}, Set.singleton_subset_iff.mpr hj, by simp [rowTree], ?_⟩
    intro w few fit
    obtain ⟨i, _, change⟩ := detect w fit
    exact ((Set.ncard_pos (changes v w).toFinite).mpr ⟨i, change⟩).not_ge few
  | succ r ih =>
    intro v
    obtain ⟨j, hj, A, _, small, detect⟩ := h f D C k v bad
    let L := ↥A × (Fin k → ZMod 2)
    let next (a : L) (b : Fin k) (i : I) := if i = a.1.val then a.2 b else v b i
    choose R sub bound fail using fun a : L ↦ ih (next a)
    let S := ⋃ a ∈ (Set.univ : Set L), R a
    have inc (a : L) : R a ⊆ S :=
      Set.subset_iUnion₂_of_subset a (Set.mem_univ a) Set.Subset.rfl
    refine ⟨insert j S, Set.insert_subset hj (Set.iUnion₂_subset fun a _ ↦ sub a), ?_, ?_⟩
    · have count : S.ncard ≤ (Set.univ : Set L).ncard * rowTree k r :=
        ub Set.univ R _ (fun a _ ↦ bound a)
      rw [Set.ncard_univ, Nat.card_eq_fintype_card] at count
      have size : Fintype.card L ≤ samples k * 2^k := by
        unfold L
        rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, ZMod.card,
          ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
        exact Nat.mul_le_mul_right _ small
      have enough := count.trans (Nat.mul_le_mul_right _ size)
      rw [rowTree, add_comm]
      exact (Set.ncard_insert_le ..).trans (Nat.add_le_add_right enough 1)
    intro w few fit
    have row : fits f {j} C (codes w) := fun t ht ↦ fit t (.inl ht)
    obtain ⟨i, hi, different⟩ := detect w row
    let a : L := (⟨i, hi⟩, fun b ↦ w b i)
    have same (b) : next a b i = w b i := ite_eq_left rfl
    have strict : changes (next a) w ⊂ changes v w := by
      constructor
      · rintro l ⟨b, diff⟩
        have ne : l ≠ i := fun eq ↦ diff (eq.symm ▸ same b)
        exact ⟨b, by simpa only [next, a, ite_eq_right ne] using diff⟩
      · intro rev
        obtain ⟨b, diff⟩ := rev different
        exact diff (same b)
    have lt := (Set.ncard_lt_ncard strict).trans_le few
    exact fail a w (Nat.le_of_lt_succ lt) fun t ht ↦ fit t (.inr (inc a ht))

end GroupOptimization.GeneralDeltaIP.Interpolation
