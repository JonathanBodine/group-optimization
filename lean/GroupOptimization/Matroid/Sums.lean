import GroupOptimization.Matroid.BinaryRegular

namespace GroupOptimization.BinaryMatroids

open Matrix Set
open scoped BigOperators symmDiff
open Classical

variable {α : Type} [Fintype α] {r : ℕ}

noncomputable def colSum {K V : Type} [Fintype K] [AddCommMonoid V] (v : K → V) (X : Set K) : V :=
  ∑ e ∈ X.toFinset, v e

section BinaryCycles

variable {A : Matrix (Fin r) α (ZMod 2)} {M : Matroid α}

private theorem colSum_union {V : Type} [AddCommMonoid V] (v : α → V) {X Y : Set α}
    (hd : Disjoint X Y) : colSum v (X ∪ Y) = colSum v X + colSum v Y := by
  unfold colSum
  rw [toFinset_union, Finset.sum_union]
  simpa using hd

theorem indep_iff_no_zero_sum {v : α → Fin r → ZMod 2} {X : Set α} :
    LinearIndepOn (ZMod 2) v X ↔ ∀ Y ⊆ X, Y.Nonempty → colSum v Y ≠ 0 := by
  constructor
  · intro h Y hY hne hz
    obtain ⟨i, hi⟩ := hne
    have hj := linearIndepOn_iff'.mp h Y.toFinset (fun _ ↦ 1)
      (by simpa using hY) (by simpa [colSum] using hz) i (by simpa)
    exact one_ne_zero hj
  · intro hn
    apply linearIndepOn_iff'.mpr
    intro t g hts hz i hi
    by_contra hne
    let u := t.filter (fun j ↦ g j ≠ 0)
    have hu : (u : Set α) ⊆ X := fun _ hj ↦ hts (Finset.mem_filter.mp hj).1
    apply hn u hu ⟨i, Finset.mem_filter.mpr ⟨hi, hne⟩⟩
    simp only [colSum, Finset.toFinset_coe]
    rw [← hz]
    calc
      ∑ j ∈ u, v j = ∑ j ∈ u, g j • v j := by
        apply Finset.sum_congr rfl
        intro j hj
        have hg : g j = 1 := by
          have hj' := (Finset.mem_filter.mp hj).2
          have hcases : ∀ x : ZMod 2, x ≠ 0 → x = 1 := by decide
          exact hcases _ hj'
        rw [hg, one_smul]
      _ = ∑ j ∈ t, g j • v j := by
        apply Finset.sum_subset (Finset.filter_subset ..)
        intro j hj hu
        have : g j = 0 := by simpa [u, hj] using hu
        rw [this, zero_smul]

theorem circuit_sum (hA : Represents A M) {D : Set α} (hD : M.IsCircuit D) :
    colSum A.col D = 0 := by
  have hn : ¬ LinearIndepOn (ZMod 2) A.col D := fun hi ↦ hD.not_indep ((hA _ hD.subset_ground).mpr hi)
  rw [indep_iff_no_zero_sum] at hn
  push Not at hn
  obtain ⟨Y, hYD, hne, hz⟩ := hn
  have hY : ¬ M.Indep Y := fun hi ↦
    (indep_iff_no_zero_sum.mp ((hA _ hi.subset_ground).mp hi)) Y Subset.rfl hne hz
  exact hD.eq_of_not_indep_subset hY hYD ▸ hz

private theorem cycle_sum (hA : Represents A M) {C : Set α} (hC : IsCycle M C) :
    C ⊆ M.E ∧ colSum A.col C = 0 := by
  obtain ⟨p, hp, hd, rfl⟩ := hC
  induction p using Finset.induction_on with
  | empty => simp [colSum]
  | @insert D p hn ih =>
    have hD := hp D (Finset.mem_insert_self ..)
    have hp' : ∀ Y ∈ p, M.IsCircuit Y := fun Y hy ↦ hp Y (Finset.mem_insert_of_mem hy)
    have hdp : (p : Set (Set α)).PairwiseDisjoint id :=
      fun _ ha _ hb ↦ hd (Finset.mem_insert_of_mem ha) (Finset.mem_insert_of_mem hb)
    obtain ⟨h₁, h₂⟩ := ih hp' hdp
    have hdis : Disjoint D (⋃ Y ∈ p, Y) := by
      rw [disjoint_iUnion_right]
      intro Y
      rw [disjoint_iUnion_right]
      intro hY
      exact hd (Finset.mem_insert_self ..) (Finset.mem_insert_of_mem hY) (fun he ↦ hn (he ▸ hY))
    simpa only [Finset.set_biUnion_insert] using
      And.intro (union_subset hD.subset_ground h₁) ((colSum_union A.col hdis).trans (by rw [circuit_sum hA hD, h₂, zero_add]))

private theorem cycle_of_sum (hA : Represents A M) (C : Set α)
    (hCE : C ⊆ M.E) (hz : colSum A.col C = 0) : IsCycle M C := by
  rcases C.eq_empty_or_nonempty with rfl | hne
  · exact ⟨∅, by simp, by simp, by simp⟩
  have hdep : M.Dep C := (Matroid.not_indep_iff hCE).mp fun hi ↦
    (indep_iff_no_zero_sum.mp ((hA _ hCE).mp hi)) C Subset.rfl hne hz
  obtain ⟨D, hDC, hD⟩ := hdep.exists_isCircuit_subset
  have he : D ∪ (C \ D) = C := union_sdiff_cancel hDC
  have hdis : Disjoint D (C \ D) := disjoint_sdiff_right
  have hz' := colSum_union A.col hdis
  rw [he, hz, circuit_sum hA hD, zero_add] at hz'
  obtain ⟨p, hp, hd, hparts⟩ := cycle_of_sum hA (C \ D) (sdiff_subset.trans hCE) hz'.symm
  have hsub {Y} (hy : Y ∈ p) : Y ⊆ C \ D := hparts ▸ subset_iUnion_of_subset Y (subset_iUnion_of_subset hy Subset.rfl)
  refine ⟨insert D p, ?_, ?_, ?_⟩
  · intro Y hy
    rcases Finset.mem_insert.mp hy with rfl | hy
    exact hD
    exact hp Y hy
  · rw [Finset.coe_insert, pairwiseDisjoint_insert]
    exact ⟨hd, fun Y hy _ ↦ hdis.mono_right (hsub hy)⟩
  · rw [Finset.set_biUnion_insert, ← hparts, he]
termination_by C.ncard
decreasing_by
  obtain ⟨d, hd⟩ := hD.nonempty
  apply Set.ncard_lt_ncard _ C.toFinite
  exact Set.ssubset_iff_subset_ne.mpr ⟨sdiff_subset, fun he ↦ (show d ∈ C \ D from he.symm ▸ hDC hd).2 hd⟩

theorem binaryCycles : BinaryCycles α := by
  intro r A M hA C
  exact ⟨cycle_sum hA, fun h ↦ cycle_of_sum hA C h.1 h.2⟩

end BinaryCycles

section SumConstruction

open Submodule
local notation "F" => ZMod 2

variable {V W : Type} [AddCommGroup V] [Module F V] [AddCommGroup W] [Module F W]

private theorem colSum_map (f : V →ₗ[F] W) (v : α → V) (X : Set α) :
    colSum (f ∘ v) X = f (colSum v X) := by simp [colSum]

private theorem colSum_pair (v : α → V) (w : α → W) (X : Set α) :
    colSum (fun e ↦ (v e, w e)) X = (colSum v X, colSum w X) := by
  apply Prod.ext
  · exact (map_sum (AddMonoidHom.fst V W) _ _ )
  · exact (map_sum (AddMonoidHom.snd V W) _ _ )

private theorem colSum_indicator (v : α → V) (S X : Set α) :
    colSum (S.indicator v) X = colSum v (X ∩ S) := by
  simp only [colSum, Set.indicator_apply, ← Finset.sum_filter]
  exact Finset.sum_congr (by ext; simp) fun _ _ ↦ rfl

private theorem add_eq_zero_iff_same (x y : V) : x + y = 0 ↔ x = y := by
  have hy : y + y = 0 := by
    rw [← two_smul F, show (2 : F) = 0 by decide, zero_smul]
  rw [← hy, add_left_inj]

private theorem mem_binary_span (v : α → V) {S : Set α} {x : V} :
    x ∈ span F (v '' S) ↔ ∃ T ⊆ S, colSum v T = x := by
  constructor
  · intro hx
    rw [← S.coe_toFinset, Submodule.mem_span_image_finset_iff_exists_fun'] at hx
    obtain ⟨c, rfl⟩ := hx
    refine ⟨{i ∈ S | c i ≠ 0}, sep_subset _ _, ?_⟩
    calc
      _ = ∑ j ∈ S.toFinset.filter (fun j ↦ c j ≠ 0), v j := by
        apply Finset.sum_congr _ fun _ _ ↦ rfl
        ext; simp
      _ = _ := ?_
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro i _
    by_cases h : c i = 0
    · simp [h]
    · have h' : c i = 1 := (by decide : ∀ t : F, t ≠ 0 → t = 1) _ h
      simp [h']
  · rintro ⟨T, hT, rfl⟩
    exact Submodule.sum_mem _ fun i hi ↦ subset_span ⟨i, hT (by simpa using hi), rfl⟩

private theorem exists_with_vectors [FiniteDimensional F V] (v : α → V) (E : Set α) :
    ∃ M : Matroid α, M.E = E ∧ Binary M ∧
      (∀ X ⊆ M.E, M.Indep X ↔ LinearIndepOn F v X) ∧
      ∀ X, IsCycle M X ↔ X ⊆ M.E ∧ colSum v X = 0 := by
  let b := (Module.finBasis F V).equivFun
  let A : Matrix (Fin (Module.finrank F V)) α F := fun i j ↦ b (v j) i
  obtain ⟨M, ⟨hE, hA⟩, _⟩ := exists_column_matroid A E
  have hv : A.col = b.toLinearMap ∘ v := rfl
  refine ⟨M, hE, ⟨_, _, hA⟩, fun X hX ↦ (hA X hX).trans ?_, fun X ↦ ?_⟩
  · rw [hv]
    exact b.toLinearMap.linearIndepOn_iff_of_injOn b.injective.injOn
  · rw [binaryCycles _ A M hA X]
    change (_ ∧ colSum A.col X = 0) ↔ _
    rw [hv, colSum_map]
    simp

theorem cycle_ext {M N : Matroid α} (hE : M.E = N.E) (hc : ∀ C, IsCycle M C ↔ IsCycle N C) :
    M = N := by
  have one {P : Matroid α} {C : Set α} (hC : P.IsCircuit C) : IsCycle P C :=
    ⟨{C}, by simpa using hC, by simp, by simp⟩
  have dep {P : Matroid α} {C : Set α} (h0 : C.Nonempty) (h : IsCycle P C) : ¬ P.Indep C := by
    obtain ⟨p, hp, _, rfl⟩ := h
    obtain ⟨e, he⟩ := h0
    obtain ⟨D, hD, _⟩ : ∃ D ∈ p, e ∈ D := by simpa using he
    exact fun hi ↦ (hp _ hD).not_indep (hi.subset (subset_iUnion_of_subset D (subset_iUnion_of_subset hD Subset.rfl)))
  exact Matroid.ext_isCircuit_not_indep hE
    (fun C h ↦ dep h.nonempty ((hc C).mp (one h))) (fun C h ↦ dep h.nonempty ((hc C).mpr (one h)))

private theorem unique_sum {k : ℕ} {L R M N : Matroid α} (hM : IsKSum k L R M) (hN : IsKSum k L R N) :
    M = N := by
  obtain ⟨_, _, _, _, hE, hC⟩ := hM
  obtain ⟨_, _, _, _, hE', hC'⟩ := hN
  exact cycle_ext (hE.trans hE'.symm) fun C ↦ (hC C).trans (hC' C).symm

private noncomputable def seam (a : α → V) (b : α → W) (S : Set α) : Submodule F (V × W) :=
  span F ((fun e ↦ (a e, b e)) '' S)

private noncomputable def joined (a : α → V) (b : α → W) (E G : Set α) : α → (V × W) ⧸ seam a b (E ∩ G) :=
  (seam a b (E ∩ G)).mkQ ∘ fun e ↦ (E.indicator a e, G.indicator b e)

private theorem joined_zero (a : α → V) (b : α → W) (E G C : Set α) :
    colSum (joined a b E G) C = 0 ↔ ∃ T ⊆ E ∩ G,
      colSum a (C ∩ E) = colSum a T ∧ colSum b (C ∩ G) = colSum b T := by
  rw [joined, colSum_map, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, seam, mem_binary_span]
  simp only [colSum_pair, colSum_indicator, Prod.mk.injEq, eq_comm]

private theorem isCycle_ground {M : Matroid α} {C : Set α} (h : IsCycle M C) : C ⊆ M.E := by
  obtain ⟨p, hp, _, rfl⟩ := h
  exact iUnion₂_subset fun D hD ↦ (hp D hD).subset_ground

set_option maxHeartbeats 1500000 in
private theorem trace_cycles {L R : Matroid α} {r s : ℕ} {A : Matrix (Fin r) α F} {B : Matrix (Fin s) α F}
    (hA : Represents A L) (hB : Represents B R) (C : Set α) :
    (C ⊆ L.E ∆ R.E ∧ colSum (joined A.col B.col L.E R.E) C = 0) ↔
      ∃ C₁ C₂, IsCycle L C₁ ∧ IsCycle R C₂ ∧ C₁ ∩ (L.E ∩ R.E) = C₂ ∩ (L.E ∩ R.E) ∧ C = C₁ ∆ C₂ := by
  rw [joined_zero]
  have hl := binaryCycles _ A L hA
  have hr := binaryCycles _ B R hB
  constructor
  · rintro ⟨hC, T, hT, ha, hb⟩
    refine ⟨(C ∩ L.E) ∪ T, (C ∩ R.E) ∪ T, (hl _).mpr ⟨by tauto_set, ?_⟩,
      (hr _).mpr ⟨by tauto_set, ?_⟩, ?_, ?_⟩
    · change colSum A.col _ = 0
      rw [colSum_union _ (by simpa [Set.symmDiff_def] using (show Disjoint (C ∩ L.E) T by
        rw [Set.symmDiff_def] at hC; tauto_set)), add_eq_zero_iff_same, ha]
    · change colSum B.col _ = 0
      rw [colSum_union _ (show Disjoint (C ∩ R.E) T by rw [Set.symmDiff_def] at hC; tauto_set), add_eq_zero_iff_same, hb]
    all_goals simp only [Set.symmDiff_def] at *; tauto_set
  · rintro ⟨C₁, C₂, hlc, hrc, htr, rfl⟩
    obtain ⟨hg₁, h₁⟩ := (hl _).mp hlc
    obtain ⟨hg₂, h₂⟩ := (hr _).mp hrc
    refine ⟨by simp only [Set.symmDiff_def] at *; tauto_set, C₁ ∩ (L.E ∩ R.E), inter_subset_right, ?_, ?_⟩
    · have he : ((C₁ ∆ C₂) ∩ L.E) ∪ (C₁ ∩ (L.E ∩ R.E)) = C₁ := by rw [Set.symmDiff_def]; tauto_set
      apply (add_eq_zero_iff_same ..).mp
      rw [← colSum_union _ (by rw [Set.symmDiff_def]; tauto_set), he]
      exact h₁
    · have he : ((C₁ ∆ C₂) ∩ R.E) ∪ (C₁ ∩ (L.E ∩ R.E)) = C₂ := by rw [Set.symmDiff_def]; tauto_set
      apply (add_eq_zero_iff_same ..).mp
      rw [← colSum_union _ (by rw [Set.symmDiff_def]; tauto_set), he]
      exact h₂

private theorem circuit_subsum {P : Matroid α} {n : ℕ} {A : Matrix (Fin n) α F}
    (hA : Represents A P) {S T : Set α} (hc : P.IsCircuit S) (hT : T ⊆ S) :
    colSum A.col T = 0 ↔ T = ∅ ∨ T = S := by
  constructor
  · intro hz
    by_cases he : T = ∅
    · exact Or.inl he
    right
    apply hc.eq_of_not_indep_subset _ hT
    intro hi
    exact indep_iff_no_zero_sum.mp ((hA _ hi.subset_ground).mp hi) _ Subset.rfl (nonempty_iff_ne_empty.mpr he) hz
  · rintro (rfl | rfl)
    · simp [colSum]
    · exact circuit_sum hA hc

private theorem no_cocircuit {P : Matroid α} {S : Set α} (hS : S ⊆ P.E)
    (hn : ∀ T ⊆ S, ¬ P.IsCocircuit T) : P.Coindep S := by
  by_contra h
  obtain ⟨T, ht, hc⟩ := ((Matroid.not_indep_iff (M := P.dual) hS).mp h).exists_isCircuit_subset
  exact hn T ht hc

private theorem interface_data {k : ℕ} {L R : Matroid α} {r s : ℕ} {A : Matrix (Fin r) α F}
    {B : Matrix (Fin s) α F} (ha : Represents A L) (hb : Represents B R) (hi : ProperInterface k L R) :
    let S := L.E ∩ R.E
    k ≤ (L.E \ S).ncard ∧ k ≤ (R.E \ S).ncard ∧ L.Coindep S ∧ R.Coindep S ∧
      rank L S + 1 = k ∧ ∀ T ⊆ S, colSum A.col T = 0 ↔ colSum B.col T = 0 := by
  let S := L.E ∩ R.E
  change k ≤ (L.E \ S).ncard ∧ k ≤ (R.E \ S).ncard ∧ L.Coindep S ∧ R.Coindep S ∧
    rank L S + 1 = k ∧ ∀ T ⊆ S, colSum A.col T = 0 ↔ colSum B.col T = 0
  have hL : S ⊆ L.E := inter_subset_left
  have hR : S ⊆ R.E := inter_subset_right
  have hcl := ncard_sdiff_add_ncard_of_subset hL
  have hcr := ncard_sdiff_add_ncard_of_subset hR
  match k with
  | 0 => exact hi.elim
  | 1 =>
    obtain ⟨h0, hl, hr⟩ := hi
    change S = ∅ at h0
    rw [h0]
    simp [rank, colSum, Matroid.Coindep]
    exact ⟨(ncard_pos L.E.toFinite).mpr hl, (ncard_pos R.E.toFinite).mpr hr⟩
  | 2 =>
    obtain ⟨hl, hr, e, he, hl₁, hl₂, hr₁, hr₂⟩ := hi
    change S = {e} at he
    have el : e ∈ L.E := hL (he.symm ▸ mem_singleton e)
    have er : e ∈ R.E := hR (he.symm ▸ mem_singleton e)
    have il := L.isNonloop_of_not_isLoop el hl₁
    have ir := R.isNonloop_of_not_isLoop er hr₁
    have dl := L.dual.isNonloop_of_not_isLoop (show e ∈ L.dual.E from el) hl₂
    have dr := R.dual.isNonloop_of_not_isLoop (show e ∈ R.dual.E from er) hr₂
    have hcard : S.ncard = 1 := by rw [he, ncard_singleton]
    refine ⟨by omega, by omega, he.symm ▸ dl.indep, he.symm ▸ dr.indep, ?_, ?_⟩
    · simp [he, rank, il.eRk_eq]
    · intro T ht
      by_cases he' : T.Nonempty
      · have hiL := (ha _ (ht.trans hL)).mp (il.indep.subset (he ▸ ht))
        have hiR := (hb _ (ht.trans hR)).mp (ir.indep.subset (he ▸ ht))
        exact iff_of_false (indep_iff_no_zero_sum.mp hiL T Subset.rfl he') (indep_iff_no_zero_sum.mp hiR T Subset.rfl he')
      · simp [Set.not_nonempty_iff_eq_empty.mp he', colSum]
  | 3 =>
    obtain ⟨hl, hr, hc, hlc, hrc, hn⟩ := hi
    change S.ncard = 3 at hc
    have hdim := hlc.eRk_add_one_eq
    have hdim' : rank L S + 1 = S.ncard := by
      rw [← Nat.cast_inj (R := ℕ∞)]
      simpa only [Nat.cast_add, Nat.cast_one, cast_rank, S.toFinite.cast_ncard_eq] using hdim
    exact ⟨by omega, by omega, no_cocircuit hL (fun T h ↦ (hn T h).1), no_cocircuit hR (fun T h ↦ (hn T h).2),
      hdim'.trans hc, fun T hT ↦ (circuit_subsum ha hlc hT).trans (circuit_subsum hb hrc hT).symm⟩
  | _ + 4 => exact hi.elim

private theorem span_survivors {M : Matroid α} {n : ℕ} {A : Matrix (Fin n) α F}
    (hA : Represents A M) {S : Set α} (hS : M.Coindep S) :
    span F (A.col '' (M.E \ S)) = span F (A.col '' M.E) := by
  have h := congrArg ENat.toNat hS.compl_spanning.eRk_eq
  have he : rank M (M.E \ S) = rank M M.E := by simpa only [rank, Matroid.eRk_ground] using h
  apply Submodule.eq_of_le_of_finrank_le (span_mono (image_mono sdiff_subset))
  simpa only [← rank_columns hA sdiff_subset, ← rank_columns hA Subset.rfl] using he.ge

private theorem dimensions_seam (a : α → V) (b : α → W) (S : Set α)
    (h : ∀ T ⊆ S, colSum a T = 0 ↔ colSum b T = 0) :
    let U := seam a b S
    Function.Injective (U.mkQ ∘ₗ LinearMap.inl F V W) ∧ Function.Injective (U.mkQ ∘ₗ LinearMap.inr F V W) ∧
      Module.finrank F U = Module.finrank F (span F (a '' S)) := by
  let U := seam a b S
  have hz (z : V × W) (hz : z ∈ U) : z.1 = 0 ↔ z.2 = 0 := by
    obtain ⟨T, hT, he⟩ := (mem_binary_span (fun e ↦ (a e, b e))).mp hz
    rw [colSum_pair] at he
    exact he ▸ h T hT
  have hinl : Function.Injective (U.mkQ ∘ₗ LinearMap.inl F V W) := by
    apply LinearMap.ker_eq_bot.mp
    apply le_antisymm _ bot_le
    intro x hx
    have hx' : (x, (0 : W)) ∈ U := Submodule.Quotient.mk_eq_zero _ |>.mp hx
    exact (hz _ hx').mpr rfl
  have hinr : Function.Injective (U.mkQ ∘ₗ LinearMap.inr F V W) := by
    apply LinearMap.ker_eq_bot.mp
    apply le_antisymm _ bot_le
    intro x hx
    have hx' : ((0 : V), x) ∈ U := Submodule.Quotient.mk_eq_zero _ |>.mp hx
    exact (hz _ hx').mp rfl
  refine ⟨hinl, hinr, ?_⟩
  let p := (LinearMap.fst F V W).domRestrict U
  have hp : Function.Injective p := by
    apply LinearMap.ker_eq_bot.mp
    apply le_antisymm _ bot_le
    intro x hx
    apply Subtype.ext
    exact Prod.ext hx ((hz x.val x.property).mp hx)
  have hr : LinearMap.range p = span F (a '' S) := by
    rw [show p = (LinearMap.fst F V W).domRestrict U from rfl, LinearMap.range_domRestrict]
    rw [show U = span F ((fun e ↦ (a e, b e)) '' S) from rfl, Submodule.map_span, image_image]
    rfl
  exact hr ▸ (LinearEquiv.ofInjective p hp).finrank_eq

private theorem dim_prod [FiniteDimensional F V] [FiniteDimensional F W] (U : Submodule F V) (P : Submodule F W) :
    Module.finrank F (U.prod P) = Module.finrank F U + Module.finrank F P := by
  let e : U.prod P ≃ₗ[F] U × P :=
    { toFun := fun x ↦ (⟨x.val.1, x.property.1⟩, ⟨x.val.2, x.property.2⟩)
      invFun := fun x ↦ ⟨(x.1.val, x.2.val), x.1.property, x.2.property⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  exact e.finrank_eq.trans Module.finrank_prod

set_option maxHeartbeats 1500000 in
private theorem exact_join {k : ℕ} {L R M : Matroid α} {r s : ℕ} {A : Matrix (Fin r) α F}
    {B : Matrix (Fin s) α F} (ha : Represents A L) (hb : Represents B R) (hi : ProperInterface k L R)
    (hE : M.E = L.E ∆ R.E)
    (hM : ∀ X ⊆ M.E, M.Indep X ↔ LinearIndepOn F (joined A.col B.col L.E R.E) X) :
    IsExactSeparation k M (L.E \ R.E) := by
  let X := L.E \ R.E
  let Y := R.E \ L.E
  let S := L.E ∩ R.E
  let q := (seam A.col B.col S).mkQ
  let l := LinearMap.inl F (Fin r → F) (Fin s → F)
  let g := LinearMap.inr F (Fin r → F) (Fin s → F)
  let U := span F (A.col '' X)
  let P := span F (B.col '' Y)
  let v := joined A.col B.col L.E R.E
  have hEu : M.E = X ∪ Y := hE
  have hX : X = L.E \ S := by dsimp [X, S]; tauto_set
  have hY : Y = R.E \ S := by dsimp [Y, S]; tauto_set
  have hcomp : M.E \ X = Y := by rw [hEu]; dsimp [X, Y]; tauto_set
  obtain ⟨hcX, hcY, hSL, hSR, hdim, htrace⟩ := interface_data ha hb hi
  have hs := dimensions_seam A.col B.col S htrace
  obtain ⟨hil, hir, hrs⟩ := hs
  have hvX : EqOn ((q ∘ₗ l) ∘ A.col) v X := by
    intro e he
    change q (A.col e, 0) = q (L.E.indicator A.col e, R.E.indicator B.col e)
    simp [Set.indicator_of_mem he.1, Set.indicator_of_notMem he.2]
  have hvY : EqOn ((q ∘ₗ g) ∘ B.col) v Y := by
    intro e he
    change q (0, B.col e) = q (L.E.indicator A.col e, R.E.indicator B.col e)
    simp [Set.indicator_of_mem he.1, Set.indicator_of_notMem he.2]
  have hspanX : span F (v '' X) = U.map (q ∘ₗ l) := by
    rw [Submodule.map_span, image_image]
    exact congrArg (span F) (image_congr hvX).symm
  have hspanY : span F (v '' Y) = P.map (q ∘ₗ g) := by
    rw [Submodule.map_span, image_image]
    exact congrArg (span F) (image_congr hvY).symm
  have hspan : span F (v '' M.E) = (U.prod P).map q := by
    rw [hEu, image_union, Submodule.span_union, hspanX, hspanY, LinearMap.prod_eq_sup_map, Submodule.map_sup,
      ← Submodule.map_comp, ← Submodule.map_comp]
  have hle : seam A.col B.col S ≤ U.prod P := by
    apply Submodule.span_le.mpr
    rintro _ ⟨e, he, rfl⟩
    change A.col e ∈ span F (A.col '' X) ∧ B.col e ∈ span F (B.col '' Y)
    rw [hX, hY, span_survivors ha hSL, span_survivors hb hSR]
    exact ⟨subset_span ⟨e, he.1, rfl⟩, subset_span ⟨e, he.2, rfl⟩⟩
  have hdimE := dim_sup_ker (U.prod P) q
  rw [show LinearMap.ker q = seam A.col B.col S from Submodule.ker_mkQ _, sup_eq_left.mpr hle, dim_prod] at hdimE
  have hxe : X ⊆ M.E := hEu.symm ▸ subset_union_left
  have hye : Y ⊆ M.E := hEu.symm ▸ subset_union_right
  have hconn : connectivity M X + 1 = k := by
    change rank M X + rank M (M.E \ X) - rank M M.E + 1 = k
    rw [hcomp, rank_vectors hM hxe, rank_vectors hM hye, rank_vectors hM Subset.rfl,
      hspanX, hspanY, hspan, ← (Submodule.equivMapOfInjective _ hil U).finrank_eq,
      ← (Submodule.equivMapOfInjective _ hir P).finrank_eq]
    rw [← rank_columns ha (show S ⊆ L.E from inter_subset_left)] at hrs
    change rank L S + 1 = k at hdim
    change Module.finrank F (seam A.col B.col S) = rank L S at hrs
    rw [hdimE, Nat.add_sub_cancel_left, hrs, hdim]
  change IsExactSeparation k M X
  refine ⟨⟨hxe, ?_, ?_, Nat.lt_of_succ_le hconn.le⟩, hconn⟩
  · rw [hX]; exact hcX
  · rw [hcomp, hY]; exact hcY

theorem properSums : ProperSums α := by
  intro k L R
  have build (hL : Binary L) (hR : Binary R) (hi : ProperInterface k L R) :
      ∃ M, IsKSum k L R M ∧ IsExactSeparation k M (L.E \ R.E) := by
    obtain ⟨r, A, ha⟩ := hL
    obtain ⟨s, B, hb⟩ := hR
    obtain ⟨M, he, hm, hv, hc⟩ := exists_with_vectors (joined A.col B.col L.E R.E) (L.E ∆ R.E)
    refine ⟨M, ⟨⟨_, _, ha⟩, ⟨_, _, hb⟩, hi, hm, he, ?_⟩, exact_join ha hb hi he hv⟩
    intro C
    rw [hc, he, trace_cycles ha hb]
  constructor
  · intro hL hR hi
    obtain ⟨M, hM, _⟩ := build hL hR hi
    exact ⟨M, hM, fun _ hN ↦ unique_sum hN hM⟩
  · intro N hN
    obtain ⟨M, hM, he⟩ := build hN.1 hN.2.1 hN.2.2.1
    exact unique_sum hM hN ▸ he

end SumConstruction

section Exceptional

open Submodule
local notation "F" => ZMod 2

private def labels (n mask : ℕ) : Set (Fin n) := {j | mask.testBit j}

private def weight : ℕ → ℕ → ℕ
  | 0, _ => 0
  | n + 1, x => x % 2 + weight n (x / 2)

private theorem labels_surj (n : ℕ) (X : Set (Fin n)) :
    ∃ m : Fin (2 ^ n), labels n m = X := by
  induction n with
  | zero => exact ⟨0, Subsingleton.elim _ _⟩
  | succ n ih =>
    obtain ⟨m, hm⟩ := ih (Fin.succ ⁻¹' X)
    let b := decide (0 ∈ X)
    refine ⟨⟨Nat.bit b m, ?_⟩, ?_⟩
    · rw [Nat.bit_val, pow_succ]
      have := m.isLt
      cases b <;> simp <;> omega
    · ext j
      refine Fin.cases ?_ (fun i ↦ ?_) j
      · change (Nat.bit b m).testBit 0 = true ↔ 0 ∈ X
        simp [b]
      · change (Nat.bit b m).testBit (i.val + 1) = true ↔ i.succ ∈ X
        rw [Nat.testBit_bit_succ]
        exact Set.ext_iff.mp hm i

private theorem labels_card (n m : ℕ) : (labels n m).ncard = weight n m := by
  classical
  have he : (labels n m).toFinset = Finset.univ.filter (fun j : Fin n ↦ m.testBit j = true) := by
    ext j; rw [Set.mem_toFinset]; simp [labels]
  rw [ncard_eq_toFinset_card', he, Finset.card_filter]
  clear he
  induction n generalizing m with
  | zero => simp [weight]
  | succ n ih =>
    rw [Fin.sum_univ_succ, weight]
    simp only [Fin.val_zero, Nat.testBit_zero, decide_eq_true_eq, Fin.val_succ, Nat.testBit_succ, ih]
    rcases Nat.mod_two_eq_zero_or_one m with h | h <;> simp [h]

private theorem labels_and (n a b : ℕ) : labels n (a &&& b) = labels n a ∩ labels n b := by
  ext j; simp [labels, Nat.testBit_and]

/-- Check a Boolean predicate on a consecutive interval of power-of-two length. -/
private def checkMasks (p : ℕ → Bool) : ℕ → ℕ → Bool
  | 0, a => p a
  | n + 1, a => checkMasks p n a && checkMasks p n (a + 2 ^ n)

private theorem checkMasks_spec {p : ℕ → Bool} {n a : ℕ} (h : checkMasks p n a) {m : ℕ}
    (lo : a ≤ m) (hi : m < a + 2^n) : p m := by
  induction n generalizing a with
  | zero =>
    have he : m = a := by simp at hi; omega
    exact he.symm ▸ h
  | succ n ih =>
    obtain ⟨h₁, h₂⟩ := Bool.and_eq_true_iff.mp h
    rw [pow_succ] at hi
    by_cases hm : m < a + 2^n
    · exact ih h₁ lo hm
    · exact ih h₂ (by omega) (by omega)

private def cutsBound (n m : ℕ) (bs : List ℕ) (side : Bool) : ℕ :=
  bs.foldr (fun b t ↦ max (if side then weight n (b &&& m) else weight n b - weight n (b &&& m)) t) 0

private def hitsRow (n t : ℕ) (rows : List ℕ) :=
  rows.any fun row ↦ weight n (t &&& row) % 2 != 0

private def independentMasks (n : ℕ) (rows bs : List ℕ) :=
  checkMasks (fun t ↦ (t == 0) || hitsRow n t rows ||
    !(bs.any fun b ↦ weight n (t &&& b) == weight n t)) n 0

private def connectMasks (n r : ℕ) (bs : List ℕ) :=
  checkMasks (fun m ↦ decide (r + min 2 (min (weight n m) (n - weight n m)) ≤
    cutsBound n m bs true + cutsBound n m bs false)) n 0

private theorem column_parity {n r : ℕ} {A : Matrix (Fin r) (Fin n) F}
    {rows : Fin r → ℕ} (hv : ∀ i j, A i j = bif (rows i).testBit j then 1 else 0)
    (t : ℕ) (i : Fin r) : colSum A.col (labels n t) i = (weight n (t &&& rows i) : F) := by
  have he : (fun j ↦ A i j) = (labels n (rows i)).indicator (fun _ ↦ (1 : F)) :=
    funext (fun j ↦ (hv i j).trans (by cases he : (rows i).testBit j <;> simp [labels, Set.indicator_apply, he]))
  calc
    _ = colSum ((labels n (rows i)).indicator (fun _ ↦ (1 : F))) (labels n t) := by
      rw [← he]
      simp only [colSum, Finset.sum_apply, Matrix.col_apply]
    _ = _ := by
      rw [colSum_indicator, ← labels_and, ← labels_card, ncard_eq_toFinset_card']
      simp [colSum]

private theorem independent_of_masks {n r : ℕ} {A : Matrix (Fin r) (Fin n) F}
    {rows : Fin r → ℕ} {bs : List ℕ} (hv : ∀ i j, A i j = bif (rows i).testBit j then 1 else 0)
    (h : independentMasks n (List.ofFn rows) bs) {b : ℕ} (hb : b ∈ bs) :
    LinearIndepOn F A.col (labels n b) := by
  apply indep_iff_no_zero_sum.mpr
  intro T hT hne hz
  obtain ⟨t, rfl⟩ := labels_surj n T
  have ht := checkMasks_spec (p := _) (n := n) (a := 0) h (m := t) (Nat.zero_le _) (by simpa using t.isLt)
  have hn : t.val ≠ 0 := by
    rintro h0
    simpa [labels, h0] using hne
  have hc : weight n (t.val &&& b) = weight n t := by
    rw [← labels_card, labels_and, inter_eq_self_of_subset_left hT, labels_card]
  have hin : bs.any (fun b ↦ weight n (t.val &&& b) == weight n t) :=
    List.any_eq_true.mpr ⟨b, hb, by simp [hc]⟩
  have hrow : hitsRow n t (List.ofFn rows) := by simpa [hn, hin] using ht
  obtain ⟨row, hm, ho⟩ := List.any_eq_true.mp hrow
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hm
  have hf := congrFun hz i
  rw [column_parity hv] at hf
  have hmod := congrArg ZMod.val hf
  simpa [ZMod.val_natCast, show weight n (t.val &&& rows i) % 2 ≠ 0 by simpa using ho] using hmod

private theorem bound_le_rank {n : ℕ} (M : Matroid (Fin n)) (hE : M.E = univ) (bs : List ℕ)
    (hb : ∀ b ∈ bs, M.Indep (labels n b)) (m : ℕ) :
    cutsBound n m bs true ≤ rank M (labels n m) ∧ cutsBound n m bs false ≤ rank M (M.E \ labels n m) := by
  induction bs with
  | nil => simp [cutsBound]
  | cons b bs ih =>
    have hbi := hb b (by simp)
    have h₁ := hbi.subset (inter_subset_left : labels n b ∩ labels n m ⊆ _)
    have h₂ := hbi.subset (sdiff_subset : labels n b \ labels n m ⊆ _)
    have h₃ := rank_mono M (inter_subset_right : labels n b ∩ labels n m ⊆ _)
    have h₄ := rank_mono M (show labels n b \ labels n m ⊆ M.E \ labels n m from sdiff_subset_sdiff_left hbi.subset_ground)
    rw [indep_iff_rank.mp h₁, ← labels_and, labels_card] at h₃
    rw [indep_iff_rank.mp h₂] at h₄
    have he : (labels n b \ labels n m).ncard + weight n (b &&& m) = weight n b := by
      rw [← labels_card, labels_and, ← labels_card]
      have hdiff : labels n b \ (labels n b ∩ labels n m) = labels n b \ labels n m := by tauto_set
      rw [← hdiff]
      exact ncard_sdiff_add_ncard_of_subset inter_subset_left
    obtain ⟨h₅, h₆⟩ := ih (fun b' hb' ↦ hb b' (List.mem_cons_of_mem _ hb'))
    simp only [cutsBound, List.foldr_cons, ite_true, Bool.false_eq_true, ite_false, max_le_iff] at *
    exact ⟨⟨h₃, h₅⟩, ⟨by omega, h₆⟩⟩

private theorem connected_of_masks {n r : ℕ} {A : Matrix (Fin r) (Fin n) F} {M : Matroid (Fin n)}
    (hE : M.E = univ) (hA : Represents A M) (rows : Fin r → ℕ) (bs : List ℕ)
    (hv : ∀ i j, A i j = bif (rows i).testBit j then 1 else 0)
    (hi : independentMasks n (List.ofFn rows) bs) (hc : connectMasks n r bs) : KConnected 3 M := by
  intro k hk X hsep
  obtain ⟨hX, h₁, h₂, h₃⟩ := hsep
  have hr : rank M M.E ≤ r := by
    rw [rank_columns hA Subset.rfl]
    exact (Submodule.finrank_le _).trans_eq (Module.finrank_fin_fun F)
  obtain ⟨m, rfl⟩ := labels_surj n X
  have h := checkMasks_spec (p := _) (n := n) (a := 0) hc (m := m) (Nat.zero_le _) (by simpa using m.isLt)
  have he : M.E.ncard = n := by simp [hE]
  have hs := ncard_sdiff_add_ncard_of_subset hX
  have hb := bound_le_rank M hE bs (fun b hb ↦ (hA _ (hE.symm ▸ subset_univ _)).mpr (independent_of_masks hv hi hb)) m
  change decide (_ ≤ _) = true at h
  replace h := of_decide_eq_true h
  rw [labels_card] at h₁ hs
  change rank M (labels n m) + rank M (M.E \ labels n m) - rank M M.E < k at h₃
  omega

private theorem tableau_tu {r n : ℕ} {D : Matrix (Fin r) (Fin n) ℤ}
    (h : Polyhedra.TotallyUnimodular D) : Polyhedra.TotallyUnimodular (tableau D) := by
  let f : Fin (r+n) → Fin r ⊕ Fin n := Fin.addCases Sum.inl Sum.inr
  have he : tableau D = ((1 : Matrix (Fin r) (Fin r) ℤ).fromCols D).submatrix id f := by
    ext i j
    refine Fin.addCases (fun j ↦ ?_) (fun j ↦ ?_) j <;> simp [tableau, f]
  rw [he]
  exact h.one_fromCols.submatrix _ _

private def r12Signed : Matrix (Fin 6) (Fin 6) ℤ :=
  !![1, 1, 1, 0,  0,  0;
     1, 1, 0, 1,  0,  0;
     1, 0, 0, 0,  1,  0;
     0, 1, 0, 0,  0,  1;
     0, 0, 1, 0, -1, -1;
     0, 0, 0, 1, -1, -1]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem modelTU : Polyhedra.TotallyUnimodular (tableau r10Block) ∧
    Polyhedra.TotallyUnimodular (tableau r10AltBlock) ∧ Polyhedra.TotallyUnimodular (tableau r12Signed) := by
  refine ⟨tableau_tu ((Polyhedra.ghouilaHouri _ _ _).2.mpr ?_),
    tableau_tu ((Polyhedra.ghouilaHouri _ _ _).2.mpr ?_), tableau_tu ((Polyhedra.ghouilaHouri _ _ _).2.mpr ?_)⟩
  all_goals unfold Polyhedra.BalancedColumnSums Polyhedra.Ternary; decide

private theorem rank_of_identity {n r : ℕ} {M : Matroid (Fin n)} {A : Matrix (Fin r) (Fin n) F}
    (hE : M.E = univ) (h : Represents A M) (c : Fin r → Fin n)
    (hc : A.submatrix id c = 1) : rank M M.E = r := by
  rw [rank_columns h Subset.rfl, hE, image_univ, ← A.rank_eq_finrank_span_cols]
  have hle := A.rank_submatrix_le id c
  rw [hc, Matrix.rank_one, Fintype.card_fin] at hle
  exact A.rank_le_height.antisymm hle

private def rows10 : Fin 5 → ℕ := ![609, 226, 452, 904, 816]
private def rows12 : Fin 6 → ℕ := ![449, 706, 1092, 2184, 3344, 3616]

/-- Each mask specifies the labels of a basis. Intersections of these bases with
the two shores witness the rank inequalities for all cuts. -/
private def bases10 : List ℕ := [302, 331, 565, 214, 460, 409, 992, 93, 620, 666, 782, 710, 397, 171]
private def bases12 : List ℕ := [2476, 1388, 3745, 2165, 2516, 2319, 969, 1385, 828, 858, 1565, 963, 1258, 190, 2638]

private abbrev A10 := (tableau r10Block).map (fun z ↦ (z : F))
private abbrev B10 := (tableau r10AltBlock).map (fun z ↦ (z : F))

set_option maxRecDepth 30000
set_option maxHeartbeats 16000000

private theorem rows10_exact (i : Fin 5) (j : Fin 10) :
    A10 i j = bif (rows10 i).testBit j then 1 else 0 := by
  fin_cases i <;> fin_cases j <;> rfl

private theorem rows12_exact (i : Fin 6) (j : Fin 12) :
    tableau r12Block i j = bif (rows12 i).testBit j then 1 else 0 := by
  fin_cases i <;> fin_cases j <;> rfl

private theorem cert10_indep : independentMasks 10 (List.ofFn rows10) bases10 = true := by decide
private theorem cert10_cuts : connectMasks 10 5 bases10 = true := by decide
private theorem cert12_indep : independentMasks 12 (List.ofFn rows12) bases12 = true := by decide
private theorem cert12_cuts : connectMasks 12 6 bases12 = true := by decide

private def perm10 : Equiv.Perm (Fin 10) where
  toFun := ![0, 1, 2, 9, 4, 6, 7, 5, 8, 3]
  invFun := ![0, 1, 2, 9, 4, 7, 5, 6, 8, 3]
  left_inv := by intro j; fin_cases j <;> rfl
  right_inv := by intro j; fin_cases j <;> rfl

private def basisChange : Matrix (Fin 5) (Fin 5) F :=
  !![1, 0, 0, 1, 0;
     0, 1, 0, 0, 0;
     0, 0, 1, 0, 0;
     0, 0, 0, 1, 0;
     0, 0, 0, 1, 1]

private theorem alt_rep {M : Matroid (Fin 10)} (hE : M.E = univ) (hA : Represents A10 M) :
    Represents B10 (M.mapEquiv perm10) := by
  have hinv : basisChange * basisChange = 1 := by decide
  have hj : ∀ j : Fin 10, B10.col j = basisChange *ᵥ A10.col (perm10.symm j) := by decide
  have hf : Function.Injective basisChange.mulVecLin := by
    intro u v huv
    have he := congrArg basisChange.mulVec huv
    simpa only [mulVecLin_apply, mulVec_mulVec, hinv, one_mulVec] using he
  intro X _
  rw [Matroid.mapEquiv_indep_iff, hA _ (hE.symm ▸ subset_univ _)]
  have hi : LinearIndepOn F A10.col (perm10.symm '' X) ↔ LinearIndepOn F (A10.col ∘ perm10.symm) X :=
    ⟨fun h ↦ h.comp_of_image perm10.symm.injective.injOn, fun h ↦ h.image_of_comp _ _⟩
  rw [hi, show B10.col = basisChange.mulVecLin ∘ A10.col ∘ perm10.symm from funext hj]
  exact (basisChange.mulVecLin.linearIndepOn_iff_of_injOn hf.injOn).symm

private theorem no_triangle {M : Matroid (Fin 10)} (h : Represents A10 M) {T : Set (Fin 10)}
    (hc : M.IsCircuit T) : T.ncard ≠ 3 := by
  intro ht
  have ho : ∀ j, ∑ i, A10 i j = 1 := by decide
  have hz := congrArg (fun v : Fin 5 → F ↦ ∑ i, v i) (circuit_sum h hc)
  change ∑ i, (∑ j ∈ T.toFinset, A10.col j) i = ∑ i : Fin 5, (0 : F) at hz
  simp only [Finset.sum_apply, col_apply, Finset.sum_const_zero] at hz
  have hz' : ∑ j ∈ T.toFinset, ∑ i : Fin 5, A10 i j = 0 := by
    calc
      _ = ∑ i : Fin 5, ∑ j ∈ T.toFinset, A10 i j := Finset.sum_comm
      _ = 0 := hz
  simp only [ho, Finset.sum_const, nsmul_eq_mul, mul_one] at hz'
  rw [← ncard_eq_toFinset_card', ht] at hz'
  exact (by decide : (3 : F) ≠ 0) hz'

theorem exceptionalModels : ExceptionalModels := by
  obtain ⟨ht, ht', ht12⟩ := modelTU
  refine ⟨ht, ht', ?_, ?_⟩
  · rintro M ⟨hE, hA⟩
    exact ⟨⟨_, tableau r10Block, ht, (tuReduction _ _ ht M).mpr hA⟩,
      rank_of_identity hE hA (Fin.castAdd 5) (by decide),
      connected_of_masks hE hA rows10 bases10 rows10_exact cert10_indep cert10_cuts,
      fun _ hc ↦ no_triangle hA hc, perm10, alt_rep hE hA⟩
  · rintro M ⟨hE, hA⟩
    have he : (tableau r12Signed).map (fun z ↦ (z : F)) = tableau r12Block := by decide
    exact ⟨⟨_, tableau r12Signed, ht12, (tuReduction _ _ ht12 M).mpr (he.symm ▸ hA)⟩,
      rank_of_identity hE hA (Fin.castAdd 6) (by decide),
      connected_of_masks hE hA rows12 bases12 rows12_exact cert12_indep cert12_cuts⟩

end Exceptional

theorem main : Statement :=
  ⟨fun _ _ ↦ ⟨columnMatroids, tuReduction, binaryCycles, properSums,
    fun M ↦ ⟨rankLaws M, connectivityLaws M, minorLaws M, representationClosure M⟩⟩, exceptionalModels⟩

end GroupOptimization.BinaryMatroids
