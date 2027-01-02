import GroupOptimization.DeltaModularIP.SignedSumTrees.Definitions

noncomputable section

namespace GroupOptimization.DeltaModularIP

open Matrix GroupSFM.Machine GroupConstrainedIP
open scoped Classical
open SignedSumTrees

section ProperSums

open Set Submodule
open BinaryMatroids (rank_mono rank_columns rank_vectors dim_sup_ker cycle_ext colSum
  indep_iff_no_zero_sum cast_rank rank_submod)

open scoped symmDiff
open private seam joined trace_cycles exists_with_vectors dimensions_seam dim_prod
  span_survivors add_eq_zero_iff_same isCycle_ground no_cocircuit circuit_subsum
  from GroupOptimization.Matroid.Sums

open private Cut Cut.move Cut.swap Minority Minority.rank_eq Minority.positive position
  rank_le_card unsplit_one unsplit_two from GroupOptimization.TU.TriangleUnsplitting

open private separation_swap exact_swap opposite_shore singleton_marks
  from GroupOptimization.TU.RankWitness

local notation "𝔽" => ZMod 2

variable {α : Type} [Fintype α] {F G M : Matroid α}

/-- The rank and supported cycles depend only on the arity of the separator. -/
private theorem properSumsAndUnsplitting_aux_end {m : ℕ} {A : Matrix (Fin m) α 𝔽}
    (ha : BinaryMatroids.Represents A F) {S : Set α} (hs : S ⊆ F.E)
    (h : SeparatorEnd F S) :
    F.Coindep S ∧ r F S = S.ncard - (if S.ncard = 3 then 1 else 0) ∧
    (1 ≤ S.ncard → 1 ≤ r F S) ∧
    ∀ T ⊆ S, colSum A.col T = 0 ↔ T = ∅ ∨ S.ncard = 3 ∧ T = S := by
  rcases h with rfl | ⟨e, rfl, he, hl, hc⟩ | ⟨hn, ht, hd⟩
  · simp [Matroid.Coindep, r, colSum]
  · have hi := F.isNonloop_of_not_isLoop he hl
    have hdi := F.dual.isNonloop_of_not_isLoop (show e ∈ F.dual.E from he) hc
    refine ⟨hdi.indep, by simp [r, hi.eRk_eq], by simp [r, hi.eRk_eq], ?_⟩
    intro T hT
    rcases T.eq_empty_or_nonempty with rfl | hne
    · simp [colSum]
    have hz := indep_iff_no_zero_sum.mp ((ha _ hs).mp hi.indep) T hT hne
    simp [hz, hne.ne_empty]
  · have hr : BinaryMatroids.rank F S + 1 = S.ncard := by
      rw [← Nat.cast_inj (R := ℕ∞)]
      simpa only [Nat.cast_add, Nat.cast_one, cast_rank, S.toFinite.cast_ncard_eq] using
        ht.eRk_add_one_eq
    change r F S + 1 = S.ncard at hr
    refine ⟨no_cocircuit hs hd, by rw [ite_eq_left hn]; omega, by omega, ?_⟩
    intro T hT
    simpa only [hn, true_and] using circuit_subsum ha ht hT

set_option maxHeartbeats 3000000 in
/-- The quotient identifies the two copies of the separator span. This calculation
does not require either side to have a prescribed number of surviving labels. -/
private theorem properSumsAndUnsplitting_aux_ranks (h : TwoBags M F G) :
    let S := F.E ∩ G.E
    let X := F.E \ S
    let Y := G.E \ S
    ∀ D ⊆ X, r M D = r F D ∧
      r M ((X \ D) ∪ Y) + r F S = r F ((X \ D) ∪ S) + r G G.E ∧
      connectivity M D = connectivity F D := by
  obtain ⟨_, ⟨r₁, A, ha⟩, ⟨s, B, hb⟩, hL, hR, hground, hcycles⟩ := h
  change BinaryMatroids.Represents A F at ha
  change BinaryMatroids.Represents B G at hb
  let S := F.E ∩ G.E
  let X := F.E \ S
  let Y := G.E \ S
  change M.E = X ∪ Y at hground
  have hE : M.E = F.E ∆ G.E := by rw [hground, symmDiff_def]; dsimp [X,Y,S]; clear * - F G; tauto_set
  have hcy (C) : BinaryMatroids.IsCycle M C ↔
      ∃ L R, BinaryMatroids.IsCycle F L ∧ BinaryMatroids.IsCycle G R ∧
        L ∩ S = R ∩ S ∧ C = L ∆ R := by
    refine (hcycles C).trans ?_
    constructor <;> rintro ⟨L,R,hl,hr,he,hc⟩ <;> refine ⟨L,R,hl,hr,he,?_⟩
    all_goals
      have hfl : L ⊆ F.E := isCycle_ground hl
      have hgr : R ⊆ G.E := isCycle_ground hr
      clear * - hfl hgr he hc S
      simp only [symmDiff_def, S] at he hc ⊢
      tauto_set
  obtain ⟨_, _, _, hl⟩ := properSumsAndUnsplitting_aux_end ha inter_subset_left hL
  obtain ⟨hSg, _, _, hr⟩ := properSumsAndUnsplitting_aux_end hb inter_subset_right hR
  have htrace (T) (ht : T ⊆ S) := (hl T ht).trans (hr T ht).symm
  let U := seam A.col B.col S
  let q := U.mkQ
  let l := LinearMap.inl 𝔽 (Fin r₁ → 𝔽) (Fin s → 𝔽)
  let g := LinearMap.inr 𝔽 (Fin r₁ → 𝔽) (Fin s → 𝔽)
  let v := joined A.col B.col F.E G.E
  let P := span 𝔽 (B.col '' Y)
  obtain ⟨hil, _, hU⟩ := dimensions_seam A.col B.col S htrace
  rw [← rank_columns ha (show S ⊆ F.E from inter_subset_left)] at hU
  have hcomp {D : Set α} (hD : D ⊆ X) : M.E \ D = (X \ D) ∪ Y := by
    rw [hground]; dsimp [X, Y, S] at hD ⊢; clear * - hD; tauto_set
  obtain ⟨N, hN, _, hn, hncy⟩ := exists_with_vectors v (F.E ∆ G.E)
  have hNM : N = M := cycle_ext (hN.trans hE.symm) (fun C ↦ by
    rw [hncy, hN, hcy, trace_cycles ha hb])
  subst N
  have hxmap : EqOn ((q ∘ₗ l) ∘ A.col) v X := by
    intro e he
    have he' : e ∈ F.E \ G.E := by
      dsimp [X, S] at he
      exact ⟨he.1, fun hg ↦ he.2 ⟨he.1, hg⟩⟩
    change q (A.col e, 0) = q (F.E.indicator A.col e, G.E.indicator B.col e)
    simp [indicator_of_mem he'.1, indicator_of_notMem he'.2]
  have hymap : EqOn ((q ∘ₗ g) ∘ B.col) v Y := by
    intro e he
    have he' : e ∈ G.E \ F.E := by
      dsimp [Y, S] at he
      exact ⟨he.1, fun hf ↦ he.2 ⟨hf, he.1⟩⟩
    change q (0, B.col e) = q (F.E.indicator A.col e, G.E.indicator B.col e)
    simp [indicator_of_mem he'.1, indicator_of_notMem he'.2]
  have hspanX {D : Set α} (hD : D ⊆ X) :
      span 𝔽 (v '' D) = (span 𝔽 (A.col '' D)).map (q ∘ₗ l) := by
    rw [Submodule.map_span, image_image]
    exact congrArg (span 𝔽) (image_congr (hxmap.mono hD)).symm
  have hspanY : span 𝔽 (v '' Y) = P.map (q ∘ₗ g) := by
    dsimp only [P]
    rw [Submodule.map_span, image_image]
    exact congrArg (span 𝔽) (image_congr hymap).symm
  have hSP : span 𝔽 (B.col '' S) ≤ P := by
    dsimp [P, Y]
    rw [span_survivors hb hSg]
    exact span_mono (image_mono inter_subset_right)
  have hrD (D : Set α) (hD : D ⊆ X) : BinaryMatroids.rank M D = BinaryMatroids.rank F D := by
    rw [rank_vectors hn (hD.trans (hground.symm ▸ subset_union_left)),
      rank_columns ha (hD.trans sdiff_subset), hspanX hD]
    exact (Submodule.equivMapOfInjective _ hil _).finrank_eq.symm
  have hrComp (D : Set α) (hD : D ⊆ X) :
      BinaryMatroids.rank M ((X \ D) ∪ Y) + BinaryMatroids.rank F S = BinaryMatroids.rank F ((X \ D) ∪ S) + BinaryMatroids.rank G G.E := by
    let W := span 𝔽 (A.col '' (X \ D))
    let W' := span 𝔽 (A.col '' ((X \ D) ∪ S))
    have hle : U ≤ W'.prod P := by
      apply span_le.mpr
      rintro _ ⟨e, he, rfl⟩
      exact ⟨subset_span ⟨e, .inr he, rfl⟩, hSP (subset_span ⟨e, he, rfl⟩)⟩
    have hspan : span 𝔽 (v '' ((X \ D) ∪ Y)) = (W'.prod P).map q := by
      rw [image_union, Submodule.span_union, hspanX sdiff_subset, hspanY,
        LinearMap.prod_eq_sup_map, Submodule.map_sup, ← Submodule.map_comp, ← Submodule.map_comp]
      change W.map (q ∘ₗ l) ⊔ P.map (q ∘ₗ g) = _
      apply le_antisymm
      · exact sup_le_sup_right (Submodule.map_mono (span_mono (image_mono subset_union_left))) _
      · refine sup_le ?_ le_sup_right
        dsimp only [W']
        rw [Submodule.map_span]
        apply span_le.mpr
        rintro _ ⟨_, ⟨e, he, rfl⟩, rfl⟩
        rcases he with he | he
        · exact (le_sup_left : W.map (q ∘ₗ l) ≤ W.map (q ∘ₗ l) ⊔ P.map (q ∘ₗ g))
            (Submodule.mem_map_of_mem (show A.col e ∈ W from subset_span ⟨e, he, rfl⟩))
        · have hdiag : q (A.col e, B.col e) = 0 :=
            (Submodule.Quotient.mk_eq_zero _).mpr (subset_span ⟨e, he, rfl⟩)
          have hright : q (0, B.col e) ∈ P.map (q ∘ₗ g) :=
            Submodule.mem_map_of_mem (hSP (subset_span ⟨e, he, rfl⟩))
          have hsum : q (A.col e, 0) + q (0, B.col e) = 0 := by
            rw [← map_add]
            simpa using hdiag
          change q (A.col e, 0) ∈ _
          rw [(add_eq_zero_iff_same ..).mp hsum]
          exact (le_sup_right : P.map (q ∘ₗ g) ≤ W.map (q ∘ₗ l) ⊔ P.map (q ∘ₗ g)) hright
    have hdim' := dim_sup_ker (W'.prod P) q
    rw [Submodule.ker_mkQ, sup_eq_left.mpr hle, dim_prod, hU] at hdim'
    have hp : Module.finrank 𝔽 P = BinaryMatroids.rank G G.E := by
      exact (congrArg (fun Q : Submodule 𝔽 (Fin s → 𝔽) ↦ Module.finrank 𝔽 Q)
        (span_survivors hb hSg)).trans (rank_columns hb Subset.rfl).symm
    have hw : Module.finrank 𝔽 W' = BinaryMatroids.rank F ((X \ D) ∪ S) :=
      (rank_columns ha (union_subset (sdiff_subset.trans sdiff_subset) inter_subset_left)).symm
    rw [hp, hw] at hdim'
    have hsub : (X \ D) ∪ Y ⊆ M.E := by
      rw [hground]
      exact union_subset (sdiff_subset.trans subset_union_left) subset_union_right
    rw [rank_vectors hn hsub, hspan]
    exact hdim'.symm
  have hrtot := hrComp ∅ (empty_subset X)
  rw [sdiff_empty, ← hground, show X ∪ S = F.E by dsimp [X, S]; clear * - F G; tauto_set] at hrtot
  dsimp only
  intro D hD
  refine ⟨hrD D hD, hrComp D hD, ?_⟩
  have hfcomp : F.E \ D = (X \ D) ∪ S := by dsimp [X,S] at hD ⊢; clear * - hD; tauto_set
  have hrc := hrComp D hD
  change BinaryMatroids.connectivity M D = BinaryMatroids.connectivity F D
  unfold BinaryMatroids.connectivity
  rw [hcomp hD, hfcomp, hrD D hD]
  omega

/-- A spanning transfer cannot cost a rank unit at either admissible order. -/
private theorem properSumsAndUnsplitting_aux_move {c : ℕ} (hc : c = 1 ∨ c = 2)
    (hk : Connected M) (hr : c = 2 → Reduced M) {X Y : Set α}
    (hxy : Cut M X Y) (hs : r M X + r M Y = r M M.E + c)
    (hx : c < r M X) (hy : c < r M Y) {e : α} (he : e ∈ Y)
    (hm : r M (insert e X) = r M X) : r M (Y \ {e}) = r M Y := by
  have hnew := Cut.move hxy he
  have hdel : r M (Y \ {e}) ≤ r M Y := rank_mono _ sdiff_subset
  have hge := rank_submod M (Y \ {e}) {e}
  rw [sdiff_union_of_subset (singleton_subset_iff.mpr he)] at hge
  have hone := rank_le_card M {e}
  rw [ncard_singleton] at hone
  have hdrop : r M Y ≤ r M (Y \ {e}) + 1 := by
    change BinaryMatroids.rank M Y ≤ BinaryMatroids.rank M (Y \ {e}) + 1
    omega
  have hpos : 1 ≤ connectivity M (insert e X) := by
    by_contra! h
    apply hk 1 (by decide) (insert e X)
    refine ⟨hnew.1, (ncard_pos (toFinite _)).mpr ⟨e, mem_insert ..⟩, ?_, h⟩
    rw [← hnew.2]
    exact le_trans (show 1 ≤ r M (Y \ {e}) by omega) (rank_le_card M _)
  unfold connectivity at hpos
  rw [← hnew.2] at hpos
  by_contra hn
  have htwo : c = 2 := by omega
  apply (hr htwo).2 (insert e X)
  unfold RankOneCut connectivity
  rw [← hnew.2]
  exact ⟨hnew.1, by omega, by omega, by omega⟩

omit [Fintype α] in
private theorem properSumsAndUnsplitting_aux_disjoint {D : Set (Set α)} {T X : Set α}
    (hd : ∀ U ∈ D, Disjoint T U) :
    unsplitShore D X ∩ T = X ∩ T := by
  ext x
  by_cases hx : x ∈ T
  · have hn : ∀ U ∈ D, x ∉ U := fun U hU ↦ disjoint_left.mp (hd U hU) hx
    simp only [unsplitShore, mem_inter_iff, mem_union, mem_sdiff, mem_sUnion,
      mem_ofPred_eq]
    grind
  · simp [hx]

set_option maxHeartbeats 2000000 in
private theorem properSumsAndUnsplitting_aux_settle {c : ℕ} (hc : c = 1 ∨ c = 2)
    (hk : Connected M) (hr : c = 2 → Reduced M) {X : Set α}
    (hX : X ⊆ M.E) (hconn : connectivity M X = c)
    (hx : c < r M X) (hy : c < r M (M.E \ X))
    {D : Set (Set α)} (hd : D.PairwiseDisjoint id)
    (ht : ∀ T ∈ D, T.ncard = 3 ∧ M.IsCircuit T) :
    let W := unsplitShore D X
    W ⊆ M.E ∧ r M W = r M X ∧ r M (M.E \ W) = r M (M.E \ X) := by
  unfold connectivity at hconn
  induction D, D.toFinite using Set.Finite.induction_on with
  | empty => simpa [unsplitShore] using hX
  | @insert T D hT _ ih =>
    obtain ⟨hd, hd'⟩ := (pairwiseDisjoint_insert_of_notMem hT).mp hd
    obtain ⟨hu, hru, hrv⟩ := ih hd (fun U hU ↦ ht U (.inr hU))
    obtain ⟨hn, hcir⟩ := ht T (.inl rfl)
    let U := unsplitShore D X
    let V := M.E \ U
    have heq : U ∩ T = X ∩ T := properSumsAndUnsplitting_aux_disjoint hd'
    have hnew : unsplitShore (insert T D) X =
        if 2 ≤ (U ∩ T).ncard then U ∪ T else U \ T := by
      rw [heq]
      ext x
      by_cases hm : x ∈ T
      · have ho : ∀ A ∈ D, x ∉ A := fun A ha ↦ disjoint_left.mp (hd' A ha) hm
        split <;> simp only [unsplitShore, mem_union, mem_sdiff, mem_sUnion, mem_insert_iff,
          mem_ofPred_eq] <;> grind
      · split <;> simp only [U, unsplitShore, mem_union, mem_sdiff, mem_sUnion, mem_insert_iff,
          mem_ofPred_eq] <;> grind
    have huv : Cut M U V := ⟨hu, rfl⟩
    change r M U = _ at hru
    change r M V = _ at hrv
    have hs : r M U + r M V = r M M.E + c := by omega
    dsimp only
    rw [hnew]
    rcases position huv hcir.subset_ground hn with h | h | ⟨e,he⟩ | ⟨e,he⟩
    · rw [inter_eq_self_of_subset_right h, hn, ite_eq_left (by decide), union_eq_self_of_subset_right h]
      exact ⟨hu,hru,hrv⟩
    · have hdis : Disjoint U T := by dsimp [V] at h; clear * - h; tauto_set
      rw [disjoint_iff_inter_eq_empty.mp hdis, ncard_empty, ite_eq_right (by decide),
        show U \ T = U by exact Subset.antisymm sdiff_subset fun _ hu ↦ ⟨hu, disjoint_left.mp hdis hu⟩]
      exact ⟨hu,hru,hrv⟩
    · have ha := he.1
      have hb : e ∉ U := he.2.1.2
      have hd := he.2.2
      have hi : U ∩ T = T \ {e} := by
        clear * - ha hb hd
        ext x
        simp only [subset_def, mem_sdiff, mem_inter_iff, mem_singleton_iff] at hd ⊢
        grind
      have hj : U ∪ T = insert e U := by
        clear * - ha hb hd
        ext x
        simp only [subset_def, mem_sdiff, mem_singleton_iff, mem_union, mem_insert_iff] at hd ⊢
        grind
      have hm := Minority.rank_eq he hcir
      have hr' := properSumsAndUnsplitting_aux_move hc hk hr huv hs (by omega) (by omega)
        he.2.1 hm
      have hcut := Cut.move huv he.2.1
      rw [hi, ite_eq_left (by have := ncard_sdiff_singleton_add_one ha; omega), hj, ← hcut.2]
      exact ⟨hcut.1, hm.trans hru, hr'.trans hrv⟩
    · have ha := he.1
      have hb : e ∈ U := he.2.1
      have hd : T \ {e} ⊆ M.E \ U := he.2.2
      have hi : U ∩ T = {e} := by
        clear * - ha hb hd
        ext x
        simp only [subset_def, mem_sdiff, mem_inter_iff, mem_singleton_iff] at hd ⊢
        grind
      have hj : U \ T = U \ {e} := by
        clear * - ha hb hd
        ext x
        simp only [subset_def, mem_sdiff, mem_singleton_iff] at hd ⊢
        grind
      have hm := Minority.rank_eq he hcir
      have hr' := properSumsAndUnsplitting_aux_move hc hk hr (Cut.swap huv)
        ((Nat.add_comm ..).trans hs) (by omega) (by omega) he.2.1 hm
      have hcut := Cut.swap (Cut.move (Cut.swap huv) he.2.1)
      rw [hi, ncard_singleton, ite_eq_right (by decide), hj, ← hcut.2]
      exact ⟨hcut.1, hr'.trans hru, hm.trans hrv⟩

omit [Fintype α] in
private theorem properSumsAndUnsplitting_aux_whole {D : Set (Set α)}
    (hd : D.PairwiseDisjoint id) (X : Set α) : Unsplit D (unsplitShore D X) := by
  intro T hT _
  by_cases h : 2 ≤ (X ∩ T).ncard
  · exact .inl fun _ hx ↦ .inr ⟨T, ⟨hT,h⟩, hx⟩
  right
  apply disjoint_left.mpr
  rintro x hx (⟨_, hn⟩ | ⟨U, ⟨hu, hc⟩, hxu⟩)
  · exact hn ⟨T, hT, hx⟩
  · have hn : T ≠ U := by rintro rfl; exact h hc
    exact disjoint_left.mp (hd hT hu hn) hx hxu

set_option maxHeartbeats 1500000 in
private theorem properSumsAndUnsplitting_aux_preserve (h : TwoBags M F G) :
    let S := F.E ∩ G.E
    (Connected M → 1 ≤ S.ncard → Connected F) ∧
      (Reduced M → S.ncard = 3 → Reduced F) := by
  let S := F.E ∩ G.E
  let X := F.E \ S
  let Y := G.E \ S
  have hid := properSumsAndUnsplitting_aux_ranks h
  obtain ⟨_, ⟨_,_,ha⟩, ⟨_,_,hb⟩, hF, hG, hE, _⟩ := h
  change M.E = X ∪ Y at hE
  obtain ⟨_,hf,_,_⟩ := properSumsAndUnsplitting_aux_end ha inter_subset_left hF
  obtain ⟨hco,hg,hp,_⟩ := properSumsAndUnsplitting_aux_end hb inter_subset_right hG
  have hle : r F S ≤ r G G.E := (hf.trans hg.symm).le.trans (rank_mono _ inter_subset_right)
  have lift {D : Set α} (hD : D ⊆ X) : D ⊆ M.E ∧ Y ⊆ M.E \ D ∧
      r M D = r F D ∧ r F (F.E \ D) ≤ r M (M.E \ D) ∧ connectivity M D = connectivity F D := by
    obtain ⟨h₁,h₂,h₃⟩ := hid D hD
    have hm : M.E \ D = (X \ D) ∪ Y := by rw [hE]; dsimp [X,Y,S] at hD ⊢; clear * - hD; tauto_set
    have hf' : F.E \ D = (X \ D) ∪ S := by dsimp [X,S] at hD ⊢; clear * - hD; tauto_set
    refine ⟨hD.trans (hE.symm ▸ subset_union_left), by rw [hm]; exact subset_union_right,
      h₁, ?_, h₃⟩
    rw [hm,hf']
    change r M ((X \ D) ∪ Y) + r F S = r F ((X \ D) ∪ S) + r G G.E at h₂
    omega
  have conn (hc : Connected M) (hs : 1 ≤ S.ncard) : Connected F := by
    have hy : 1 ≤ Y.ncard := by
      have hspan : r G Y = r G G.E := by
        simpa only [r, Matroid.eRk_ground] using congrArg ENat.toNat hco.compl_spanning.eRk_eq
      exact ((hp hs).trans ((rank_mono G inter_subset_right).trans hspan.ge)).trans
        (rank_le_card G Y)
    intro j hj D hd
    have hj1 : j = 1 := by have := hd.2.2.2; omega
    subst j
    have hu : S ⊆ D ∨ S ⊆ F.E \ D := by
      rcases hF with he | ⟨e, he, _⟩ | ⟨hn, ht, _⟩
      · change S = ∅ at he
        exact Or.inl (he ▸ empty_subset D)
      · change S = {e} at he
        have heF : e ∈ F.E := inter_subset_left (he.symm ▸ mem_singleton e)
        rw [he]
        by_cases hed : e ∈ D
        · exact Or.inl (singleton_subset_iff.mpr hed)
        · exact Or.inr (singleton_subset_iff.mpr ⟨heF,hed⟩)
      · exact (unsplit_one (singleton_marks inter_subset_left (Or.inr ⟨hn,ht⟩)) hd).2
          S (mem_singleton _) hn
    have bad (Z : Set α) (hz : BinaryMatroids.IsSeparation 1 F Z) (hzx : Z ⊆ X) : False := by
      obtain ⟨hzm,hyz,_,_,heq⟩ := lift hzx
      exact hc 1 (by decide) Z ⟨hzm,hz.2.1,hy.trans (ncard_le_ncard hyz),
        heq.trans_lt hz.2.2.2⟩
    rcases opposite_shore hd.1 hu with h | h
    · exact bad D hd h
    · exact bad _ (separation_swap hd) h
  refine ⟨conn, ?_⟩
  intro hr hn
  change S.ncard = 3 at hn
  have hc := conn hr.1 (by omega)
  have ht : F.IsCircuit S := by
    rcases hF with h | ⟨e,h,_⟩ | h
    · change S = ∅ at h
      simp [h] at hn
    · change S = {e} at h
      simp [h] at hn
    · exact h.2.1
  refine ⟨hc, ?_⟩
  rintro D ⟨hD,he,hx,hy⟩
  have hd : BinaryMatroids.IsExactSeparation 2 F D :=
    ⟨⟨hD,hx.trans (rank_le_card _ _),hy.trans (rank_le_card _ _),he.trans_lt (by decide)⟩,
      congrArg Nat.succ he⟩
  obtain ⟨A,hu,ha,hl,hr'⟩ :=
    unsplit_two (singleton_marks inter_subset_left (Or.inr ⟨hn,ht⟩)) hc hd hx hy
  have bad (Z) (hz : BinaryMatroids.IsExactSeparation 2 F Z) (hzx : Z ⊆ X)
      (hl : 2 ≤ r F Z) (hy : 2 ≤ r F (F.E \ Z)) : False := by
    obtain ⟨hm,_,heq,hge,hc'⟩ := lift hzx
    exact hr.2 Z ⟨hm, hc'.trans (Nat.add_right_cancel hz.2), hl.trans heq.ge, hy.trans hge⟩
  rcases opposite_shore hu.1 (hu.2 S (mem_singleton _) hn) with h | h
  · exact bad A ha h hl hr'
  · exact bad _ (exact_swap ha) h hr' (by rwa [sdiff_sdiff_cancel_left hu.1])

/-- Lemma B.18 (Proper sums and unsplitting). The rank identities preserve connectivity
on the first shore and pass connectedness and reducedness to the indicated factors.
At connectivity zero no triangle splits. Assume connectedness and shore ranks at least
two at connectivity one, or reducedness and shore ranks at least three at connectivity
two. Moving each singleton to its triangle's majority side preserves the connectivity
and both ranks exactly, r(W) = r(X) and r(E ∖ W) = r(E ∖ X). -/
theorem properSumsAndUnsplitting {E : Type} [Fintype E] (M : Matroid E) :
    (∀ MX MY, TwoBags M MX MY →
      let S := MX.E ∩ MY.E
      let X := MX.E \ S
      let Y := MY.E \ S
      -- The line of supported cycles has dimension one on a triangle and zero otherwise.
      let k := S.ncard - (if S.ncard = 3 then 1 else 0)
      (∀ F ⊆ X, r M F = r MX F ∧
        r M ((X \ F) ∪ Y) + k = r MX ((X \ F) ∪ S) + r MY MY.E ∧
        connectivity M F = connectivity MX F) ∧
      (Connected M → 1 ≤ S.ncard → Connected MX) ∧
      (Reduced M → S.ncard = 3 → Reduced MX)) ∧
    ∀ (𝒟 : Set (Set E)) (X : Set E), 𝒟.PairwiseDisjoint id →
      (∀ D ∈ 𝒟, D.ncard = 3 ∧ M.IsCircuit D) → X ⊆ M.E →
      let W := unsplitShore 𝒟 X
      (connectivity M X = 0 → Unsplit 𝒟 X) ∧
      (Connected M → RankOneCut M X →
        Unsplit 𝒟 W ∧ RankOneCut M W ∧ r M W = r M X ∧ r M (M.E \ W) = r M (M.E \ X)) ∧
      (Reduced M → connectivity M X = 2 → 3 ≤ r M X → 3 ≤ r M (M.E \ X) →
        Unsplit 𝒟 W ∧ W ⊆ M.E ∧ connectivity M W = 2 ∧
        r M W = r M X ∧ r M (M.E \ W) = r M (M.E \ X)) := by
  constructor
  · intro F G h
    refine ⟨?_, properSumsAndUnsplitting_aux_preserve h⟩
    obtain ⟨_, A, ha⟩ := h.2.1
    have he := (properSumsAndUnsplitting_aux_end ha Set.inter_subset_left h.2.2.2.1).2.1
    intro D hd
    obtain ⟨h₁,h₂,h₃⟩ := properSumsAndUnsplitting_aux_ranks h D hd
    exact ⟨h₁, by rw [← he]; exact h₂, h₃⟩
  intro 𝒟 X hd ht hX
  have hu := properSumsAndUnsplitting_aux_whole hd X
  refine ⟨?_, ?_, ?_⟩
  · intro hz D hD hn
    have hC := (ht D hD).2
    have hcut : Cut M X (M.E \ X) := ⟨hX,rfl⟩
    unfold connectivity r at hz
    rcases position hcut hC.subset_ground hn with h | h | ⟨e,he⟩ | ⟨e,he⟩
    · exact .inl h
    · exact .inr (by tauto_set)
    · have hp := Minority.positive he hC hn hcut
      unfold BinaryMatroids.rank at hp
      omega
    · have hp := Minority.positive he hC hn (Cut.swap hcut)
      unfold BinaryMatroids.rank at hp
      omega
  · rintro hk ⟨_,h,hx,hy⟩
    obtain ⟨hw,hl,hr⟩ := properSumsAndUnsplitting_aux_settle (Or.inl rfl) hk
      (fun h ↦ by contradiction) hX h hx hy hd ht
    refine ⟨hu,⟨hw,?_,hx.trans hl.ge,hy.trans hr.ge⟩,hl,hr⟩
    rwa [connectivity, hl, hr]
  · intro hr h hx hy
    obtain ⟨hw,hl,hy'⟩ := properSumsAndUnsplitting_aux_settle (Or.inr rfl) hr.1
      (fun _ ↦ hr) hX h (by omega) (by omega) hd ht
    refine ⟨hu,hw,?_,hl,hy'⟩
    rwa [connectivity, hl, hy']

end ProperSums
end GroupOptimization.DeltaModularIP
end
