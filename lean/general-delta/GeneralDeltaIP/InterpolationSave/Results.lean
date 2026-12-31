import GeneralDeltaChallenges.InterpolationSave

/-! # Folding two singleton errors into one protected coordinate -/

namespace GroupOptimization.GeneralDeltaIP.Interpolation

open Relations Function
open scoped Classical

variable {I J : Type} {u x : Bits I} {C : Set I} {a b c : I}

private theorem clip_agree (eq : ∀ i ∈ C, x i = u i) : clip C x = clip C u := by
  change C.indicator x = C.indicator u
  exact Set.indicator_congr eq

private theorem clip_support (C : Set I) (x : Bits I) :
    support (clip C x) ⊆ support x ∩ C := by
  intro i hi
  change C.indicator x i ≠ 0 at hi
  by_cases h : i ∈ C
  · exact ⟨by simpa [h] using hi,h⟩
  exact (hi (Set.indicator_of_notMem h _)).elim

private theorem fold_apply (C : Set I) (a b c : I) (x : Bits I) :
    foldPair C a b c x = clip C x + (x a + x b) • Pi.single c 1 := rfl

/-- A new nonzero bit at the target uses at least one discarded bit. -/
theorem foldCost : FoldCost := by
  intro I _ C a b c ha hb x
  rw [fold_apply]
  by_cases zero : x a + x b = 0
  · rw [zero,zero_smul,add_zero]
    exact Set.ncard_le_ncard ((clip_support C x).trans Set.inter_subset_left)
  have strict : support x ∩ C ⊂ support x := by
    refine ⟨Set.inter_subset_left,fun sub ↦ ?_⟩
    have za : x a = 0 := by_contra fun ne ↦ ha (sub ne).2
    have zb : x b = 0 := by_contra fun ne ↦ hb (sub ne).2
    exact zero (by rw [za,zb,add_zero])
  have sub : support (clip C x + (x a + x b) • Pi.single c 1) ⊆
      insert c (support x ∩ C) := by
    intro i hi
    by_cases hit : i = c
    · exact Or.inl hit
    exact Or.inr (clip_support C x (by simpa [hit] using hi))
  exact (Set.ncard_le_ncard sub).trans ((Set.ncard_insert_le _ _).trans
    (Set.ncard_lt_ncard strict))

private theorem fold_fixed (C : Set I) (c : I) (eq : x a = x b) :
    foldPair C a b c x = clip C x := by
  rw [fold_apply,eq,CharTwo.add_self_eq_zero,zero_smul,add_zero]

private theorem single_error [Fintype I] (hc : c ∈ support x) (size : wt x ≤ 1) :
    x = Pi.single c 1 := by
  funext i
  by_cases hit : i = c
  · subst i
    rw [Pi.single_eq_same]
    exact (by decide : ∀ z : ZMod 2, z ≠ 0 → z = 1) _ hc
  rw [Pi.single_eq_of_ne hit]
  exact by_contra fun ne ↦ hit (Set.ncard_le_one_iff_subsingleton.mp size ne hc)

private theorem fold_unit (ha : a ∉ C) (hb : b ∉ C) (hc : c ∈ C) :
    foldPair C a b c (Pi.single c 1) = Pi.single c 1 := by
  have ac : a ≠ c := fun eq ↦ ha (eq.symm ▸ hc)
  have bc : b ≠ c := fun eq ↦ hb (eq.symm ▸ hc)
  rw [fold_fixed C c (by simp [ac,bc])]
  change C.indicator (Pi.single c 1 : Bits I) = _
  funext i
  by_cases eq : i = c
  · simp [eq,hc]
  simp [eq]

/-- Select distinct error sites even when the two pivot rows coincide. -/
private theorem choose_partner [Fintype J] {X : Set J} {i j : J}
    (many : 2 ≤ X.ncard) (hj : j ∈ X) : ∃ k ∈ X, i ≠ k ∧ (j = i ∨ j = k) := by
  by_cases eq : i = j
  · by_contra! fail
    have small : X.Subsingleton := by
      have same (k) (hk : k ∈ X) : i = k := by_contra fun ne ↦ (fail k hk ne).1 eq.symm
      exact fun l hl k hk ↦ (same l hl).symm.trans (same k hk)
    have := Set.ncard_le_one_iff_subsingleton.mpr small
    omega
  exact ⟨j,hj,eq,.inr rfl⟩

/-- Clipping suffices unless the candidate disagrees on a protected
coordinate. In that case its entire remaining error is at this coordinate,
and folding the selected rows' errors onto it preserves the old rows. -/
theorem saveWitness : SaveWitness := by
  intro I J _ _ f R C X u p prep many i hi j hj e cost
  have same (l) (hl : l ∈ X) : clip C (f l) = clip C u := clip_agree (prep.avoid l hl)
  by_cases agree : ∀ c ∈ C, e c = u c
  · exact ⟨clip C,fun x ↦ Set.ncard_le_ncard ((clip_support C x).trans Set.inter_subset_left),
      fun _ _ ↦ rfl,(same i hi).trans (clip_agree agree).symm,
      (same j hj).trans (clip_agree agree).symm⟩
  push Not at agree
  obtain ⟨c,hc,ne⟩ := agree
  have hit : c ∈ support (e - (u + (f i + f j))) := by
    simp [prep.avoid i hi c hc,prep.avoid j hj c hc,CharTwo.add_self_eq_zero,sub_ne_zero,ne]
  have pos : 0 < wt (e - (u + (f i + f j))) := (Set.ncard_pos (Set.toFinite _)).mpr ⟨c,hit⟩
  have one : p = 1 := by have := prep.width; omega
  have form : e = Pi.single c 1 + (u + (f i + f j)) :=
    sub_eq_iff_eq_add.mp (single_error hit (by omega))
  obtain ⟨k,hk,diff,jk⟩ := choose_partner (i := i) many hj
  have pick (l) (hl : l ∈ X) : ∃ d ∈ support (f l - u), d ∉ C := by
    obtain ⟨d,hd⟩ := (Set.ncard_pos (support (f l - u)).toFinite).mp
      (show 0 < wt (f l - u) by rw [prep.errors.1 l hl,one]; decide)
    exact ⟨d,hd,fun mem ↦ hd (sub_eq_zero.mpr (prep.avoid l hl d mem))⟩
  obtain ⟨a,ai,ha⟩ := pick i hi
  obtain ⟨b,bk,hb⟩ := pick k hk
  obtain ⟨ab,unif⟩ := prep.uniform one i hi k hk a ai b bk
  have apart := Set.disjoint_left.mp (prep.errors.2 i hi k hk diff)
  have ib : f i b = u b := sub_eq_zero.mp (not_ne_iff.mp (fun h ↦ apart h bk))
  have ka : f k a = u a := sub_eq_zero.mp (not_ne_iff.mp (apart ai))
  have flip : ∀ r s : ZMod 2, r - s ≠ 0 → r + s = 1 := by decide
  let h := foldPair C a b c
  have fi : h (f i) = clip C u + Pi.single c 1 := by
    unfold h
    rw [fold_apply,same i hi,ib,← ab,flip _ _ ai,one_smul]
  have fj : h (f j) = clip C u + Pi.single c 1 := by
    rcases jk with rfl|rfl
    · exact fi
    unfold h
    rw [fold_apply,same j hj,ka,ab,add_comm (u b),flip _ _ bk,one_smul]
  have fe : h e = clip C u + Pi.single c 1 := by
    have dbl (z : Bits I) : z + z = 0 := funext fun i ↦ CharTwo.add_self_eq_zero (z i)
    rw [form,map_add,map_add,map_add,fi,fj,dbl,add_zero,
      show h u = clip C u from fold_fixed _ _ ab,
      show h (Pi.single c 1) = Pi.single c 1 from fold_unit ha hb hc,add_comm]
  exact ⟨h,foldCost _ _ _ _ ha hb,fun l hl ↦ fold_fixed _ _ (unif l hl),
    fi.trans fe.symm,fj.trans fe.symm⟩

end GroupOptimization.GeneralDeltaIP.Interpolation
