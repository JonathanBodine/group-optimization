import GeneralDeltaChallenges.AstraRegularTree
import GroupOptimization.TU.RankWitness

/-! # Side identities with unrestricted bag sizes

Adapt the quotient-space argument of GroupOptimization.TU.RankWitness.
Use port data without inferring lower bounds on the surviving shores.
-/

namespace GroupOptimization.GeneralDeltaIP.Astra.Regular.Tree

open Set Submodule BinaryMatroids TableauTests
open Matrix hiding rank
open scoped Classical Matrix symmDiff

theorem witness : Witness := TableauTests.main.2.2.2


variable {α : Type} [Fintype α] {F G M : Matroid α} {k : ℕ}

open private seam joined joined_zero trace_cycles exists_with_vectors interface_data
  dimensions_seam dim_prod span_survivors circuit_subsum mem_binary_span colSum_union
  add_eq_zero_iff_same isCycle_ground from GroupOptimization.Matroid.Sums

omit [Fintype α] in
theorem swap_sum (h : Splice k F G M) : Splice k G F M := by
  obtain ⟨hF,hG,l,r,hE,hcy⟩ := h
  refine ⟨hG,hF,by rwa [inter_comm],by rwa [inter_comm],hE.trans (symmDiff_comm _ _),
    fun C ↦ (hcy C).trans ?_⟩
  rw [inter_comm G.E F.E]
  exact ⟨fun ⟨a, b, ha, hb, ht, he⟩ ↦ ⟨b, a, hb, ha, ht.symm, he.trans (symmDiff_comm _ _)⟩,
    fun ⟨b, a, hb, ha, ht, he⟩ ↦ ⟨a, b, ha, hb, ht.symm, he.trans (symmDiff_comm _ _)⟩⟩

theorem port_size {S : Set α} (h : Port F S k) :
    rank F S + 1 = k ∧ rank F S = S.ncard - (if S.ncard = 3 then 1 else 0) := by
  rcases h.2.2 with ⟨rfl,rfl⟩|⟨rfl,n,i⟩|⟨rfl,n,c⟩
  · simp [rank]
  · simp [indep_iff_rank.mp i,n]
  have eq : rank F S + 1 = S.ncard := by
    rw [← Nat.cast_inj (R := ℕ∞)]
    simpa only [Nat.cast_add,Nat.cast_one,cast_rank,S.toFinite.cast_ncard_eq] using c.eRk_add_one_eq
  exact ⟨eq.trans n, by rw [ite_eq_left n,← eq,Nat.add_sub_cancel]⟩

private theorem trace {S T : Set α} {r : ℕ} {A : Matrix (Fin r) α (ZMod 2)}
    (a : Represents A F) (h : Port F S k) (sub : T ⊆ S) :
    colSum A.col T = 0 ↔ T = ∅ ∨ (S.ncard = 3 ∧ T = S) := by
  rcases h.2.2 with ⟨_,rfl⟩|⟨_,n,i⟩|⟨_,n,c⟩
  · simp [subset_empty_iff.mp sub,colSum]
  · rcases T.eq_empty_or_nonempty with rfl|ne
    · simp [colSum]
    have li := (a T (sub.trans h.1)).mp (i.subset sub)
    exact iff_of_false (indep_iff_no_zero_sum.mp li T Subset.rfl ne)
      (by simp [n,ne.ne_empty])
  simpa [n] using circuit_subsum a c sub

/-- The surviving labels span the factor, so their columns can cancel any separator trace. -/
theorem cycle_trace {n : ℕ} {A : Matrix (Fin n) α (ZMod 2)} {N : Matroid α}
    (hA : Represents A N) {S T : Set α} (hS : N.Coindep S) (hT : T ⊆ S) :
    ∃ C, IsCycle N C ∧ C ∩ S = T := by
  have hx : colSum A.col T ∈ span (ZMod 2) (A.col '' (N.E \ S)) := by
    rw [span_survivors hA hS]
    exact (mem_binary_span A.col).mpr ⟨T, hT.trans hS.subset_ground, rfl⟩
  obtain ⟨V, hV, hv⟩ := (mem_binary_span A.col).mp hx
  refine ⟨V ∪ T, (binaryCycles _ A N hA _).mpr ⟨by
    exact union_subset (hV.trans sdiff_subset) (hT.trans hS.subset_ground), ?_⟩, by tauto_set⟩
  change colSum A.col (V ∪ T) = 0
  rw [colSum_union _ (show Disjoint V T by tauto_set), add_eq_zero_iff_same]
  exact hv

theorem port_traces {S : Set α} (b : Binary F) (h : Port F S k) : Traces F S := by
  obtain ⟨r,A,a⟩ := b
  refine ⟨fun T sub ↦ cycle_trace a h.2.1 sub,fun T sub ↦ ?_⟩
  rw [binaryCycles _ A F a,and_iff_right (sub.trans h.1)]
  exact trace a h sub

set_option maxHeartbeats 2500000 in
/-- In the binary representation of the sum, the separator is identified in the
product of the factor spaces. On a shore containing all of `Y`, adding the
separator columns from `F` leaves the image in the quotient equal. -/
theorem sum_side (hsum : Splice k F G M) : SideRanks k F G M ∧ SideCycles F G M := by
  obtain ⟨⟨r, A, ha⟩, ⟨s, B, hb⟩, hf, hg, hE, hcy⟩ := hsum
  let S := F.E ∩ G.E
  let X := F.E \ S
  let Y := G.E \ S
  let U := seam A.col B.col S
  let q := U.mkQ
  let l := LinearMap.inl (ZMod 2) (Fin r → (ZMod 2)) (Fin s → (ZMod 2))
  let g := LinearMap.inr (ZMod 2) (Fin r → (ZMod 2)) (Fin s → (ZMod 2))
  let v := joined A.col B.col F.E G.E
  let P := span (ZMod 2) (B.col '' Y)
  have hSf : F.Coindep S := hf.2.1
  have hSg : G.Coindep S := hg.2.1
  have hdim := (port_size hf).1
  have htrace (T) (hT : T ⊆ S) := (trace ha hf hT).trans (trace hb hg hT).symm
  obtain ⟨hil, _, hU⟩ := dimensions_seam A.col B.col S htrace
  rw [← rank_columns ha (show S ⊆ F.E from inter_subset_left)] at hU
  have hground : M.E = X ∪ Y := by rw [hE, symmDiff_def]; dsimp [X, Y, S]; tauto_set
  have hcomp {D : Set α} (hD : D ⊆ X) : M.E \ D = (X \ D) ∪ Y := by
    rw [hground]; dsimp [X, Y, S] at *; tauto_set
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
      span (ZMod 2) (v '' D) = (span (ZMod 2) (A.col '' D)).map (q ∘ₗ l) := by
    rw [Submodule.map_span, image_image]
    exact congrArg (span (ZMod 2)) (image_congr (hxmap.mono hD)).symm
  have hspanY : span (ZMod 2) (v '' Y) = P.map (q ∘ₗ g) := by
    dsimp only [P]
    rw [Submodule.map_span, image_image]
    exact congrArg (span (ZMod 2)) (image_congr hymap).symm
  have hSP : span (ZMod 2) (B.col '' S) ≤ P := by
    dsimp [P, Y]
    rw [span_survivors hb hSg]
    exact span_mono (image_mono inter_subset_right)
  have hrD (D : Set α) (hD : D ⊆ X) : rank M D = rank F D := by
    rw [rank_vectors hn (hD.trans (hground.symm ▸ subset_union_left)),
      rank_columns ha (hD.trans sdiff_subset), hspanX hD]
    exact (Submodule.equivMapOfInjective _ hil _).finrank_eq.symm
  have hrComp (D : Set α) (hD : D ⊆ X) :
      rank M ((X \ D) ∪ Y) + rank F S = rank F ((X \ D) ∪ S) + rank G G.E := by
    let W := span (ZMod 2) (A.col '' (X \ D))
    let W' := span (ZMod 2) (A.col '' ((X \ D) ∪ S))
    have hle : U ≤ W'.prod P := by
      apply span_le.mpr
      rintro _ ⟨e, he, rfl⟩
      exact ⟨subset_span ⟨e, .inr he, rfl⟩, hSP (subset_span ⟨e, he, rfl⟩)⟩
    have hspan : span (ZMod 2) (v '' ((X \ D) ∪ Y)) = (W'.prod P).map q := by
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
    have hp : Module.finrank (ZMod 2) P = rank G G.E := by
      exact (congrArg (fun Q : Submodule (ZMod 2) (Fin s → (ZMod 2)) ↦ Module.finrank (ZMod 2) Q)
        (span_survivors hb hSg)).trans (rank_columns hb Subset.rfl).symm
    have hw : Module.finrank (ZMod 2) W' = rank F ((X \ D) ∪ S) :=
      (rank_columns ha (union_subset (sdiff_subset.trans sdiff_subset) inter_subset_left)).symm
    rw [hp, hw] at hdim'
    have hsub : (X \ D) ∪ Y ⊆ M.E := by
      rw [hground]
      exact union_subset (sdiff_subset.trans subset_union_left) subset_union_right
    rw [rank_vectors hn hsub, hspan]
    exact hdim'.symm
  have hrtot := hrComp ∅ (empty_subset X)
  rw [sdiff_empty, ← hground, show X ∪ S = F.E by dsimp [X, S]; tauto_set] at hrtot
  refine ⟨⟨hdim, ?_, hrtot, fun D hD ↦ ⟨hrD D hD, hrComp D hD, ?_⟩⟩, ?_⟩
  · change rank F (F.E \ S) = rank F F.E
    rw [rank_columns ha sdiff_subset, span_survivors ha hSf, ← rank_columns ha Subset.rfl]
  · have hfcomp : F.E \ D = (X \ D) ∪ S := by dsimp [X, S] at *; tauto_set
    have hrc := hrComp D hD
    unfold connectivity
    rw [hcomp hD, hfcomp, hrD D hD]
    omega
  · have hxdis {e : α} (he : e ∈ X) : e ∉ G.E := fun heG ↦ he.2 ⟨he.1, heG⟩
    have trace_eq (L R : Set α) (hR : R ⊆ G.E) : (L ∆ R) ∩ X = L ∩ X := by
      ext e
      by_cases he : e ∈ X
      · have hn : e ∉ R := fun hr ↦ hxdis he (hR hr)
        simp [symmDiff_def, he, hn]
      · simp [he]
    refine ⟨fun T hT ↦ cycle_trace ha hSf hT, ?_, ?_⟩
    · intro D hD
      have hdf : D ⊆ F.E := hD.trans sdiff_subset
      have hdm : D ⊆ M.E := hD.trans (hground.symm ▸ subset_union_left)
      have hdg : D ∩ G.E = ∅ := eq_empty_iff_forall_notMem.mpr fun _ he ↦ hxdis (hD he.1) he.2
      rw [hncy, and_iff_right hdm, binaryCycles _ A F ha, and_iff_right hdf]
      change colSum v D = 0 ↔ colSum A.col D = 0
      rw [show v = joined A.col B.col F.E G.E from rfl, joined_zero,
        inter_eq_self_of_subset_left hdf, hdg]
      constructor
      · rintro ⟨T, hT, haT, hbT⟩
        have hb0 : colSum B.col T = 0 := by
          rw [← hbT]; simp [colSum]
        exact haT.trans ((htrace T hT).mpr hb0)
      · intro hD0
        exact ⟨∅, empty_subset _, by simpa [colSum] using hD0, rfl⟩
    · intro D _
      constructor
      · rintro ⟨C, hC, hCX⟩
        obtain ⟨L, R, hL, hR, _, rfl⟩ := (hcy C).mp hC
        exact ⟨L, hL, (trace_eq L R (isCycle_ground hR)).symm.trans hCX⟩
      · rintro ⟨L, hL, hLX⟩
        obtain ⟨R, hR, hRS⟩ := cycle_trace hb hSg (inter_subset_right : L ∩ S ⊆ S)
        exact ⟨L ∆ R, (hcy _).mpr ⟨L, R, hL, hR, hRS.symm, rfl⟩,
          (trace_eq L R (isCycle_ground hR)).trans hLX⟩

end GroupOptimization.GeneralDeltaIP.Astra.Regular.Tree
