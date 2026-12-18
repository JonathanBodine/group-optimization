import GroupOptimization.Statements.TableauTests
import GroupOptimization.Matroid.SeymourDecomp
import GroupOptimization.TU.TriangleUnsplitting
import GroupOptimization.TU.TreePathRecognition

namespace GroupOptimization.TableauTests

open Set Submodule BinaryMatroids
open Matrix hiding rank
open Polyhedra (Mat Digraph TotallyUnimodular Ternary pathMatrix)
open GraphicMatroids (Graphic Cographic)
open scoped Classical Matrix symmDiff

/-- The induced partition retains a rank-four subset of the R12 minor on each shore. -/
private theorem rankWitness : RankWitness := by
  intro α _ M hreg _ hconn hgraphic hcographic hr10
  obtain ⟨R, label, hR, hminor⟩ := Decomposition.main.1 α M hreg hconn hgraphic hcographic hr10
  obtain ⟨X, hX, _, _, htrace⟩ := SporadicMatroids.main.2 α M R label hreg hconn hR hminor
  have hmarks : TriangleSums.IsVirtualSeparatorFamily M ∅ :=
    ⟨by simp, fun _ h ↦ h.elim⟩
  have hext : TriangleSums.ExtendsR12Partition M label X := by
    constructor
    · rw [← htrace]
      exact inter_subset_left
    · rintro _ ⟨j, hj, rfl⟩
      have hg : label j ∈ (R.mapEmbedding label).E :=
        ⟨j, hR.1.symm ▸ mem_univ _, rfl⟩
      refine ⟨hminor.subset hg, fun hx ↦ ?_⟩
      have hm : label j ∈ label '' a12 := htrace ▸ mem_inter hx hg
      obtain ⟨i, hi, hij⟩ := hm
      exact hj (label.injective hij ▸ hi)
  obtain ⟨Y, hY, hconnVal, _, hy, hz, hry, hrz⟩ :=
    (TriangleSums.main.2 α M ∅ hreg hmarks).2.2 R label hR hminor X hX hext
  have htwo : 2 ≤ connectivity M Y := by
    by_contra! h
    exact hconn 2 (by decide) Y ⟨hY.1, by omega, by omega, h⟩
  exact ⟨Y, ⟨⟨hY.1, by omega, by omega, by omega⟩, by omega⟩, hry, hrz⟩

section Recognition

variable {r s : ℕ}

private theorem recognizer_exists : ∃ a : Recognizer, a.Spec := by
  obtain ⟨support, signs, emit, binary, check, C, d, hsupport, hsigns, hemit, h⟩ := TreePaths.main
  refine ⟨⟨support, signs, emit, binary, check, C, d⟩, hsupport, hsigns, hemit, ?_⟩
  intro r s A hA
  obtain ⟨hc, t, mid, u, halt, ht, hu, hw, hp, he, hb⟩ := h r s A hA
  exact ⟨hc, _, t, mid, u, halt, ht, hu, hw, hp, rfl, he, hb⟩

/-- Recover the mathematical decision from the same execution that produced the public output. -/
private theorem public_answer {a : Recognizer} {A : Mat ℤ r s} {out : TreePaths.Output}
    (hrun : a.Run A out) :
    (∃ T P, T.Tree ∧ pathMatrix T P = A ∧ out = ([true], TreePaths.endpoints T P)) ∨
      ((∃ w, out = (false :: w, [])) ∧ ¬ TreePaths.Realizable A) := by
  obtain ⟨t, mid, u, halt, _, _, _, hp, hout, _, _⟩ := hrun
  have no (hn : halt.result = TreePaths.rejected) :
      (∃ w, out = (false :: w, [])) ∧ ¬ TreePaths.Realizable A :=
    ⟨⟨TreePaths.record t u, by rw [hout, hn, TreePaths.publicResult, ite_eq_left rfl]⟩, hp.1 hn⟩
  obtain ⟨finish, hfalse | htrue⟩ := hp.2
  · exact Or.inr (no hfalse.2.2.2.2)
  obtain ⟨T, P, _, _, _, ready, last, _, _, hsign⟩ := htrue
  rcases hsign with hyes | hno
  · obtain ⟨x, y, _, hT, hP, he⟩ := hyes
    exact Or.inl ⟨_, _, hT, hP, by rw [hout, he]; simp [TreePaths.publicResult, TreePaths.rejected]⟩
  · exact Or.inr (no hno.2)

private theorem call_of_spec {a : Recognizer} (ha : a.Spec) {A : Mat ℤ r s}
    (hA : ∀ i j, Ternary (A i j)) {yes : TreePaths.TreeEdges r → TreePaths.ColumnPairs r s → Prop}
    {no : Prop} (hy : ∀ T P, T.Tree → pathMatrix T P = A → yes T P)
    (hn : ¬ TreePaths.Realizable A → no) : a.Call A yes no := by
  obtain ⟨_, out, hrun⟩ := ha.2.2.2 r s A hA
  refine ⟨out, hrun, ?_⟩
  rcases public_answer hrun with ⟨T, P, hT, hP, he⟩ | ⟨hw, hr⟩
  · exact Or.inl ⟨T, P, hT, hP, he, hy T P hT hP⟩
  · exact Or.inr ⟨hw, hr, hn hr⟩

end Recognition

section Sums

variable {α : Type} [Fintype α] {F G M : Matroid α} {k : ℕ}

local notation "𝔽" => ZMod 2

open private seam joined joined_zero trace_cycles exists_with_vectors interface_data
  dimensions_seam dim_prod span_survivors mem_binary_span colSum_union
  add_eq_zero_iff_same isCycle_ground from GroupOptimization.Matroid.Sums

omit [Fintype α] in
private theorem swap_sum (h : IsKSum k F G M) : IsKSum k G F M := by
  obtain ⟨hF, hG, hi, hM, hE, hcy⟩ := h
  have hi' : ProperInterface k G F := by
    unfold ProperInterface at hi ⊢
    rw [inter_comm G.E F.E]
    match k with
    | 0 => exact hi.elim
    | 1 => exact ⟨hi.1, hi.2.2, hi.2.1⟩
    | 2 =>
      obtain ⟨hf, hg, e, he, hf₁, hf₂, hg₁, hg₂⟩ := hi
      exact ⟨hg, hf, e, he, hg₁, hg₂, hf₁, hf₂⟩
    | 3 =>
      obtain ⟨hf, hg, hS, hcf, hcg, hn⟩ := hi
      exact ⟨hg, hf, hS, hcg, hcf, fun D hD ↦ (hn D hD).symm⟩
    | _ + 4 => exact hi.elim
  refine ⟨hG, hF, hi', hM, hE.trans (symmDiff_comm _ _), fun C ↦ (hcy C).trans ?_⟩
  rw [inter_comm G.E F.E]
  exact ⟨fun ⟨a, b, ha, hb, ht, he⟩ ↦ ⟨b, a, hb, ha, ht.symm, he.trans (symmDiff_comm _ _)⟩,
    fun ⟨b, a, hb, ha, ht, he⟩ ↦ ⟨a, b, ha, hb, ht.symm, he.trans (symmDiff_comm _ _)⟩⟩

/-- The surviving labels span the factor, so their columns can cancel any separator trace. -/
private theorem cycle_trace {n : ℕ} {A : Matrix (Fin n) α 𝔽} {N : Matroid α}
    (hA : Represents A N) {S T : Set α} (hS : N.Coindep S) (hT : T ⊆ S) :
    ∃ C, IsCycle N C ∧ C ∩ S = T := by
  have hx : colSum A.col T ∈ span 𝔽 (A.col '' (N.E \ S)) := by
    rw [span_survivors hA hS]
    exact (mem_binary_span A.col).mpr ⟨T, hT.trans hS.subset_ground, rfl⟩
  obtain ⟨V, hV, hv⟩ := (mem_binary_span A.col).mp hx
  refine ⟨V ∪ T, (binaryCycles _ A N hA _).mpr ⟨by
    exact union_subset (hV.trans sdiff_subset) (hT.trans hS.subset_ground), ?_⟩, by tauto_set⟩
  change colSum A.col (V ∪ T) = 0
  rw [colSum_union _ (show Disjoint V T by tauto_set), add_eq_zero_iff_same]
  exact hv

set_option maxHeartbeats 2500000 in
/-- In the binary representation of the sum, the separator is identified in the
product of the factor spaces. On a shore containing all of `Y`, adding the
separator columns from `F` leaves the image in the quotient equal. -/
private theorem sum_side (hsum : IsKSum k F G M) : SideRanks k F G M ∧ SideCycles F G M := by
  obtain ⟨⟨r, A, ha⟩, ⟨s, B, hb⟩, hi, _, hE, hcy⟩ := hsum
  let S := F.E ∩ G.E
  let X := F.E \ S
  let Y := G.E \ S
  let U := seam A.col B.col S
  let q := U.mkQ
  let l := LinearMap.inl 𝔽 (Fin r → 𝔽) (Fin s → 𝔽)
  let g := LinearMap.inr 𝔽 (Fin r → 𝔽) (Fin s → 𝔽)
  let v := joined A.col B.col F.E G.E
  let P := span 𝔽 (B.col '' Y)
  obtain ⟨_, _, hSf, hSg, hdim, htrace⟩ := interface_data ha hb hi
  change F.Coindep S at hSf
  change G.Coindep S at hSg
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
  have hrD (D : Set α) (hD : D ⊆ X) : rank M D = rank F D := by
    rw [rank_vectors hn (hD.trans (hground.symm ▸ subset_union_left)),
      rank_columns ha (hD.trans sdiff_subset), hspanX hD]
    exact (Submodule.equivMapOfInjective _ hil _).finrank_eq.symm
  have hrComp (D : Set α) (hD : D ⊆ X) :
      rank M ((X \ D) ∪ Y) + rank F S = rank F ((X \ D) ∪ S) + rank G G.E := by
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
    have hp : Module.finrank 𝔽 P = rank G G.E := by
      exact (congrArg (fun Q : Submodule 𝔽 (Fin s → 𝔽) ↦ Module.finrank 𝔽 Q)
        (span_survivors hb hSg)).trans (rank_columns hb Subset.rfl).symm
    have hw : Module.finrank 𝔽 W' = rank F ((X \ D) ∪ S) :=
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

private theorem properSumIdentities : ProperSumIdentities := by
  intro α _ k F G M h
  exact ⟨(sum_side h).1, (sum_side (swap_sum h)).1,
    (sum_side h).2, (sum_side (swap_sum h)).2⟩

end Sums

section Preservation

variable {α : Type} [Fintype α] {F G M : Matroid α} {k : ℕ}

open private unsplit_one unsplit_two rank_le_card from GroupOptimization.TU.TriangleUnsplitting

private theorem separation_swap {j : ℕ} {D : Set α} (h : IsSeparation j F D) :
    IsSeparation j F (F.E \ D) := by
  have he : F.E \ (F.E \ D) = D := sdiff_sdiff_cancel_left h.1
  refine ⟨sdiff_subset, h.2.2.1, he.symm ▸ h.2.1, ?_⟩
  rw [(connectivityLaws F D h.1).1]
  exact h.2.2.2

private theorem exact_swap {j : ℕ} {D : Set α} (h : IsExactSeparation j F D) :
    IsExactSeparation j F (F.E \ D) :=
  ⟨separation_swap h.1, (connectivityLaws F D h.1.1).1.symm ▸ h.2⟩

omit [Fintype α] in
private theorem opposite_shore {D : Set α} (hD : D ⊆ F.E) {S : Set α}
    (hS : S ⊆ D ∨ S ⊆ F.E \ D) :
    D ⊆ F.E \ S ∨ F.E \ D ⊆ F.E \ S := by
  rcases hS with h | h
  · exact Or.inr (by tauto_set)
  · exact Or.inl (by tauto_set)

set_option maxHeartbeats 1000000 in
private theorem lift_shore (h : IsKSum k F G M) {D : Set α}
    (hD : D ⊆ F.E \ (F.E ∩ G.E)) :
    D ⊆ M.E ∧ G.E \ F.E ⊆ M.E \ D ∧ rank M D = rank F D ∧
      rank F (F.E \ D) ≤ rank M (M.E \ D) ∧ connectivity M D = connectivity F D := by
  let S := F.E ∩ G.E
  let X := F.E \ S
  let Y := G.E \ S
  have he : M.E = X ∪ Y := by rw [h.2.2.2.2.1, symmDiff_def]; dsimp [X, Y, S]; tauto_set
  have hf : F.E \ D = (X \ D) ∪ S := by dsimp [X, S] at *; tauto_set
  have hm : M.E \ D = (X \ D) ∪ Y := by rw [he]; dsimp [X, Y, S] at *; tauto_set
  obtain ⟨hfS, _, _, hcut⟩ := (sum_side h).1
  obtain ⟨hgS, _, _, _⟩ := (sum_side (swap_sum h)).1
  obtain ⟨hr, hn, hl⟩ := hcut D hD
  have hg : rank G (G.E ∩ F.E) ≤ rank G G.E := rank_mono _ inter_subset_left
  change rank F S + 1 = k at hfS
  change rank G (G.E ∩ F.E) + 1 = k at hgS
  rw [inter_comm G.E F.E] at hg hgS
  change rank M ((X \ D) ∪ Y) + rank F S =
    rank F ((X \ D) ∪ S) + rank G G.E at hn
  refine ⟨hD.trans (he.symm ▸ subset_union_left), ?_, hr, ?_, hl⟩
  · rw [hm]
    have hy : G.E \ F.E = Y := by dsimp [Y, S]; tauto_set
    rw [hy]
    exact subset_union_right
  · rw [hm, hf]
    omega

omit [Fintype α] in
private theorem singleton_marks {S : Set α} (hS : S ⊆ F.E)
    (ht : S.ncard = 1 ∨ S.ncard = 3 ∧ F.IsCircuit S) :
    TriangleSums.IsVirtualSeparatorFamily F {S} := by
  refine ⟨by simp, ?_⟩
  intro T hT
  obtain rfl := mem_singleton_iff.mp hT
  exact ⟨hS, ht⟩

private theorem connected_side (h : IsKSum k F G M) (hk : k = 2 ∨ k = 3)
    (hc : KConnected 2 M) : KConnected 2 F := by
  intro j hj D hsep
  have hj1 : j = 1 := by have := hsep.2.2.2; omega
  subst j
  let S := F.E ∩ G.E
  have hun : S ⊆ D ∨ S ⊆ F.E \ D := by
    rcases hk with rfl | rfl
    · obtain ⟨_, _, e, he, _, _, _, _⟩ := h.2.2.1
      change S = {e} at he
      rw [he]
      have hg : e ∈ F.E := inter_subset_left (he.symm ▸ mem_singleton e)
      by_cases hd : e ∈ D
      · exact Or.inl (singleton_subset_iff.mpr hd)
      · exact Or.inr (singleton_subset_iff.mpr ⟨hg, hd⟩)
    · obtain ⟨_, _, hS, ht, _, _⟩ := h.2.2.1
      exact (unsplit_one (singleton_marks inter_subset_left (Or.inr ⟨hS, ht⟩)) hsep).2
        _ (mem_singleton S) hS
  have hany (A : Set α) (hA : IsSeparation 1 F A) (hs : A ⊆ F.E \ S) : False := by
    obtain ⟨hsM, hy, _, _, hconnVal⟩ := lift_shore h hs
    have hsumcut := (properSums k G F).2 M (swap_sum h)
    have hn := hsumcut.1.2.1.trans (ncard_le_ncard hy)
    exact hc 1 (by decide) A ⟨hsM, hA.2.1, by omega, hconnVal.symm ▸ hA.2.2.2⟩
  rcases opposite_shore hsep.1 hun with hd | hd
  · exact hany D hsep hd
  · exact hany _ (separation_swap hsep) hd

private theorem reduced_side (h : IsKSum 3 F G M) (hr : Reduced M) : Reduced F := by
  have hc := connected_side h (Or.inr rfl) hr.1
  refine ⟨hc, ?_⟩
  intro D hd hrD hrD'
  let S := F.E ∩ G.E
  obtain ⟨_, _, hS, ht, _, _⟩ := h.2.2.1
  obtain ⟨A, hu, ha, hra, hra'⟩ :=
    unsplit_two (singleton_marks inter_subset_left (Or.inr ⟨hS, ht⟩)) hc hd hrD hrD'
  have hany (Z : Set α) (hZ : IsExactSeparation 2 F Z) (hs : Z ⊆ F.E \ S)
      (hl : 2 ≤ rank F Z) (hr' : 2 ≤ rank F (F.E \ Z)) : False := by
    obtain ⟨hsM, _, hEq, hrM, hconnVal⟩ := lift_shore h hs
    apply hr.2 Z _ (hEq.symm ▸ hl) (hr'.trans hrM)
    exact ⟨⟨hsM, hZ.1.2.1, hr'.trans (hrM.trans (rank_le_card M _)), hconnVal.symm ▸ hZ.1.2.2.2⟩,
      hconnVal.symm ▸ hZ.2⟩
  rcases opposite_shore hu.1 (hu.2 S (mem_singleton S) hS) with hA | hA
  · exact hany A ha hA hra hra'
  · exact hany _ (exact_swap ha) hA hra' (by rwa [sdiff_sdiff_cancel_left hu.1])

omit [Fintype α] in
private theorem same_class {i j : α} (hi : M.IsNonloop i) :
    (i = j ∨ M.IsCircuit {i, j}) ↔ M.closure {i} = M.closure {j} := by
  by_cases h : i = j
  · simp [h]
  · simpa [h] using (hi.closure_eq_closure_iff_isCircuit_of_ne h).symm

private theorem exists_representatives (M : Matroid α) : ∃ S, Representatives M S := by
  let C := (fun i ↦ M.closure {i}) '' {i | M.IsNonloop i}
  have hex (c : C) : ∃ i, M.IsNonloop i ∧ M.closure {i} = c.val := c.property
  choose rep hrep using hex
  refine ⟨range rep, ?_, ?_, ?_⟩
  · rintro _ ⟨c, rfl⟩
    exact (hrep c).1.mem_ground
  · rintro _ ⟨c, rfl⟩
    exact (hrep c).1.not_isLoop
  · intro i hi hn
    have hnl := M.isNonloop_of_not_isLoop hi hn
    let c : C := ⟨M.closure {i}, mem_image_of_mem _ hnl⟩
    refine ⟨rep c, ⟨mem_range_self _, (same_class hnl).mpr (hrep c).2.symm⟩, ?_⟩
    rintro j ⟨⟨d, rfl⟩, hj⟩
    have hd : d = c := Subtype.ext ((hrep d).2.symm.trans ((same_class hnl).mp hj).symm)
    rw [hd]

private theorem simple_restrict {S : Set α} (hS : Representatives M S) : Simple (M.restrict S) := by
  intro D hD hc
  change D ⊆ S at hD
  rw [Matroid.restrict_indep_iff]
  refine ⟨?_, hD⟩
  by_contra hn
  obtain ⟨C, hCD, hC⟩ := ((Matroid.not_indep_iff (hD.trans hS.1)).mp hn).exists_isCircuit_subset
  have hnC := (ncard_pos C.toFinite).mpr hC.nonempty
  have hcC := (ncard_le_ncard hCD).trans hc
  have hCS := hCD.trans hD
  rcases (show C.ncard = 1 ∨ C.ncard = 2 by omega) with h₁ | h₂
  · obtain ⟨e, rfl⟩ := ncard_eq_one.mp h₁
    exact hS.2.1 e (hCS (mem_singleton _)) (Matroid.singleton_isCircuit.mp hC)
  · obtain ⟨i, j, hij, rfl⟩ := ncard_eq_two.mp h₂
    have hi : i ∈ S := hCS (by simp)
    have hj : j ∈ S := hCS (by simp)
    have hu := hS.2.2 i (hS.1 hi) (hS.2.1 i hi)
    exact hij (hu.unique ⟨hi, Or.inl rfl⟩ ⟨hj, Or.inr hC⟩)

private theorem rank_le_of_closure {D E : Set α} (h : D ⊆ M.closure E) : rank M D ≤ rank M E := by
  have he := rank_mono M h
  simpa only [rank, M.eRk_closure_eq] using he

/-- Lift a cut by taking whole parallel classes and placing loops on the complement. -/
private theorem lift_simplified {S A : Set α} (hS : Representatives M S) (hA : A ⊆ S) :
    ∃ X ⊆ M.E, A ⊆ X ∧ S \ A ⊆ M.E \ X ∧
      rank (M.restrict S) A = rank M X ∧
      rank (M.restrict S) (S \ A) = rank M (M.E \ X) ∧
      connectivity (M.restrict S) A = connectivity M X := by
  let X := {e ∈ M.E | ∃ a ∈ A, M.closure {e} = M.closure {a}}
  have hx : X ⊆ M.E := fun _ h ↦ h.1
  have hs (e : α) (he : e ∈ M.E) (hn : ¬ M.IsLoop e) :
      ∃! j, j ∈ S ∧ M.closure {e} = M.closure {j} := by
    simpa only [same_class (M.isNonloop_of_not_isLoop he hn)] using hS.2.2 e he hn
  have hleft : A ⊆ X := fun e he ↦ ⟨hS.1 (hA he), e, he, rfl⟩
  have hright : S \ A ⊆ M.E \ X := by
    rintro e ⟨heS, heA⟩
    have he := hS.1 heS
    refine ⟨he, fun ⟨_, a, ha, hea⟩ ↦ heA ?_⟩
    have eq := (hs e he (hS.2.1 e heS)).unique ⟨heS, rfl⟩ ⟨hA ha, hea⟩
    exact eq.symm ▸ ha
  have same_mem {e a : α} (he : e ∈ M.E) (ha : a ∈ A)
      (h : M.closure {e} = M.closure {a}) : e ∈ M.closure A := by
    apply M.closure_subset_closure (singleton_subset_iff.mpr ha)
    rw [← h]
    exact M.mem_closure_self e he
  have hcl : X ⊆ M.closure A := fun e ⟨he, _, ha, h⟩ ↦ same_mem he ha h
  have hcr : M.E \ X ⊆ M.closure (S \ A) := by
    intro e he
    by_cases hl : M.IsLoop e
    · exact hl.mem_closure _
    obtain ⟨j, ⟨hj, hh⟩, _⟩ := hs e he.1 hl
    have hjA : j ∉ A := fun hjA ↦ he.2 ⟨he.1, j, hjA, hh⟩
    apply M.closure_subset_closure (singleton_subset_iff.mpr (show j ∈ S \ A from ⟨hj, hjA⟩))
    rw [← hh]
    exact M.mem_closure_self e he.1
  have hcg : M.E ⊆ M.closure S := by
    intro e he
    by_cases hl : M.IsLoop e
    · exact hl.mem_closure _
    obtain ⟨j, ⟨hj, hh⟩, _⟩ := hs e he hl
    apply M.closure_subset_closure (singleton_subset_iff.mpr hj)
    rw [← hh]
    exact M.mem_closure_self e he
  have hl := (rank_mono M hleft).antisymm (rank_le_of_closure hcl)
  have hr := (rank_mono M hright).antisymm (rank_le_of_closure hcr)
  have hg := (rank_mono M hS.1).antisymm (rank_le_of_closure hcg)
  have hrestrict (D : Set α) (hd : D ⊆ S) : rank (M.restrict S) D = rank M D :=
    congrArg ENat.toNat (M.restrict_eRk_eq hd)
  refine ⟨X, hx, hleft, hright, (hrestrict A hA).trans hl, (hrestrict _ sdiff_subset).trans hr, ?_⟩
  change rank (M.restrict S) A + rank (M.restrict S) (S \ A) - rank (M.restrict S) S = _
  rw [hrestrict A hA, hrestrict _ sdiff_subset, hrestrict S Subset.rfl, hl, hr, hg]
  rfl

private theorem simplified_connected {S : Set α} (hr : Reduced M) (hS : Representatives M S) :
    KConnected 2 (M.restrict S) ∧ KConnected 3 (M.restrict S) := by
  have lift {j : ℕ} {D : Set α} (hD : IsSeparation j (M.restrict S) D) :
      ∃ X, IsSeparation j M X ∧ rank (M.restrict S) D = rank M X ∧
        rank (M.restrict S) (S \ D) = rank M (M.E \ X) ∧
        connectivity (M.restrict S) D = connectivity M X := by
    obtain ⟨X, hx, hDS, hDS', h1, h2, h3⟩ := lift_simplified hS hD.1
    exact ⟨X, ⟨hx, hD.2.1.trans (ncard_le_ncard hDS),
      hD.2.2.1.trans (ncard_le_ncard hDS'), h3 ▸ hD.2.2.2⟩, h1, h2, h3⟩
  have hconn : KConnected 2 (M.restrict S) := by
    intro j hj D hd
    obtain ⟨X, hx, _, _, _⟩ := lift hd
    exact hr.1 j hj X hx
  refine ⟨hconn, ?_⟩
  intro j hj D hd
  have hj2 : j = 2 := by
    by_contra hne
    exact hconn j (by omega) D hd
  subst j
  obtain ⟨X, hx, h1, h2, _⟩ := lift hd
  have hconnVal : connectivity M X + 1 = 2 := by
    have hlt := hx.2.2.2
    by_contra hne
    exact hr.1 1 (by decide) X ⟨hx.1, by have := hx.2.1; omega,
      by have := hx.2.2.1; omega, by omega⟩
  have hsmall (A : Set α) (ha : A ⊆ S) (hcard : 2 ≤ A.ncard) :
      2 ≤ rank (M.restrict S) A := by
    obtain ⟨B, hBA, _, hB⟩ := Set.exists_subset_ncard_eq hcard
    have hi := simple_restrict hS B (hBA.trans ha) hB.le
    exact (hB ▸ indep_iff_rank.mp hi).ge.trans (rank_mono _ hBA)
  exact hr.2 X ⟨hx, hconnVal⟩
    (h1 ▸ hsmall D hd.1 hd.2.1) (h2 ▸ hsmall _ sdiff_subset hd.2.2.1)

private theorem preservation : Preservation := by
  constructor
  · intro α _ k F G M h
    exact ⟨fun hk hc ↦ ⟨connected_side h hk hc, connected_side (swap_sum h) hk hc⟩,
      fun hk hr ↦ by
        subst k
        exact ⟨reduced_side h hr, reduced_side (swap_sum h) hr⟩⟩
  · intro α _ M _ hr
    refine ⟨exists_representatives M, fun S hS ↦ ?_⟩
    obtain ⟨h₂, h₃⟩ := simplified_connected hr hS
    exact ⟨simple_restrict hS, h₂, fun _ ↦ h₃⟩

end Preservation

section Displays

variable {r s v : ℕ}

open private TableauRep standard_dual network_of_graphic from GroupOptimization.Matroid.SeymourDecomp

set_option maxHeartbeats 900000 in
private theorem relabel_rep {I J : Type} (e : I ≃ J) {A : Matrix (Fin r) J ℤ} {M : Matroid J} :
    SignedSums.RepresentsAll (A.submatrix id e) (M.mapEquiv e.symm) ↔ SignedSums.RepresentsAll A M := by
  have hground : (M.mapEquiv e.symm).E = univ ↔ M.E = univ := by
    rw [Matroid.mapEquiv_ground_eq, ← image_univ_of_surjective e.symm.surjective,
      e.symm.injective.image_injective.eq_iff]
  refine and_congr hground ?_
  have hI (D : Set I) :
      LinearIndepOn ℚ ((A.submatrix id e).map (fun z ↦ (z : ℚ))).col D ↔
        LinearIndepOn ℚ (A.map (fun z ↦ (z : ℚ))).col (e '' D) := by
    change LinearIndepOn ℚ ((A.map (fun z ↦ (z : ℚ))).col ∘ e) D ↔ _
    exact linearIndepOn_equiv e
  have hsub (D : Set I) : D ⊆ (M.mapEquiv e.symm).E ↔ e '' D ⊆ M.E := by
    rw [Matroid.mapEquiv_ground_eq]
    exact e.subset_symm_image _ _
  constructor
  · intro h D hd
    have hh := h (e.symm '' D) ((hsub _).mpr (by simpa using hd))
    rw [Matroid.mapEquiv_indep_iff, hI] at hh
    simpa only [Equiv.symm_symm, Equiv.image_symm_image] using hh
  · intro h D hd
    exact Matroid.mapEquiv_indep_iff.trans ((h _ ((hsub D).mp hd)).trans (hI D).symm)

private theorem tableau_sum_labels (B : Mat ℤ r s) :
    (tableau B).submatrix id finSumFinEquiv = (1 : Mat ℤ r r).fromCols B := by
  ext i (j | j) <;> simp [tableau]
  rfl

private theorem tableau_neg_transpose_labels (B : Mat ℤ r s) :
    (dualTableau B).submatrix id ((Equiv.sumComm (Fin s) (Fin r)).trans finSumFinEquiv) =
      (1 : Mat ℤ s s).fromCols (-B.transpose) := by
  ext i (j | j) <;> simp [dualTableau]
  rfl

private theorem negative_block_rep {m n : ℕ} {A : Mat ℤ m n}
    {M : Matroid (Fin m ⊕ Fin n)} (h : TableauRep A M) : TableauRep (-A) M := by
  refine ⟨h.1, fun X hX ↦ (h.2 X hX).trans ?_⟩
  let w : X → ℚˣ := fun j ↦ Sum.elim (fun _ ↦ 1) (fun _ ↦ -1) j.val
  have he : (fun j : X ↦ ((1 : Mat ℚ m m).fromCols ((-A).map (fun z ↦ (z : ℚ)))).col j) =
      w • (fun j : X ↦ ((1 : Mat ℚ m m).fromCols (A.map (fun z ↦ (z : ℚ)))).col j) := by
    ext j i
    obtain ⟨j, hj⟩ := j
    cases j <;> simp [w, Matrix.col]
  unfold LinearIndepOn
  change LinearIndependent ℚ _ ↔ LinearIndependent ℚ (fun j : X ↦
    ((1 : Mat ℚ m m).fromCols ((-A).map (fun z ↦ (z : ℚ)))).col j)
  rw [he, LinearIndependent.units_smul_iff]

private theorem mapEquiv_comp {α β γ : Type} (M : Matroid α) (f : α ≃ β) (g : β ≃ γ) :
    (M.mapEquiv f).mapEquiv g = M.mapEquiv (f.trans g) := by
  apply Matroid.ext_indep
  · simp [image_image, Function.comp_def]
  · intro D _
    simp [image_image, Function.comp_def]

private theorem standard_rep {m n : ℕ} {A : Mat ℤ m n} {M : Matroid (Fin m ⊕ Fin n)} :
    SignedSums.RepresentsAll ((1 : Mat ℤ m m).fromCols A) M ↔ TableauRep A M := by
  have hcast : ((1 : Mat ℤ m m).fromCols A).map (fun z ↦ (z : ℚ)) =
      (1 : Mat ℚ m m).fromCols (A.map (fun z ↦ (z : ℚ))) := by
    ext i (j | j) <;> simp [Matrix.one_apply]
  simp only [SignedSums.RepresentsAll, TableauRep, hcast]

private theorem dual_rep {B : Mat ℤ r s} {M : Matroid (Fin (r + s))}
    (h : SignedSums.RepresentsAll (tableau B) M) : SignedSums.RepresentsAll (dualTableau B) M.dual := by
  let e := @finSumFinEquiv r s
  let c := Equiv.sumComm (Fin r) (Fin s)
  let f := c.symm.trans e
  let P := M.mapEquiv e.symm
  have hp : TableauRep B P := by
    apply standard_rep.mp
    rw [← tableau_sum_labels]
    exact (relabel_rep e).mpr h
  obtain ⟨N, ⟨hN, hn⟩, _⟩ := exists_column_matroid
    ((1 : Mat ℚ s s).fromCols (B.transpose.map (fun z ↦ (z : ℚ)))) univ
  have hP : P.dual.mapEquiv c = N := by
    exact standard_dual hp.1 hp.2 hN hn
  have heq : P.dual.mapEquiv c = M.dual.mapEquiv f.symm := by
    change (M.mapEquiv e.symm).dual.mapEquiv c = _
    rw [show (M.mapEquiv e.symm).dual = M.dual.mapEquiv e.symm by
      simp only [Matroid.mapEquiv, Matroid.mapEmbedding, Matroid.map_dual], mapEquiv_comp]
    rfl
  apply (relabel_rep f).mp
  rw [show (dualTableau B).submatrix id f = (1 : Mat ℤ s s).fromCols (-B.transpose) from
    tableau_neg_transpose_labels B, ← heq, hP]
  exact standard_rep.mpr (negative_block_rep ⟨hN, hn⟩)

private theorem tableau_block_tu {B : Mat ℤ r s} (htu : TotallyUnimodular (tableau B)) :
    TotallyUnimodular B := by
  have he : (tableau B).submatrix id (Fin.natAdd r) = B := by
    ext i j
    simp [tableau]
  rw [← he]
  exact htu.submatrix _ _

private theorem entries_ternary {m n : ℕ} {A : Mat ℤ m n}
    (htu : TotallyUnimodular A) (i : Fin m) (j : Fin n) : Ternary (A i j) := by
  obtain ⟨u, hu⟩ := htu 1 (fun _ ↦ i) (fun _ ↦ j) (fun _ _ _ ↦ Subsingleton.elim ..)
    (fun _ _ _ ↦ Subsingleton.elim ..)
  rw [det_fin_one] at hu
  change (u : ℤ) = A i j at hu
  rw [← hu]
  cases u <;> simp [Ternary]

private theorem network_iff (A : Mat ℤ r s) : Decomposition.IsNetworkMatrix A ↔ TreePaths.Realizable A :=
  ⟨fun ⟨T, P, hT, hP⟩ ↦ ⟨T, P, hT, hP.symm⟩, fun ⟨T, P, hT, hP⟩ ↦ ⟨T, P, hT, hP.symm⟩⟩

private theorem realizable_neg {A : Mat ℤ r s} : TreePaths.Realizable (-A) ↔ TreePaths.Realizable A := by
  have rev {C : Mat ℤ r s} (h : TreePaths.Realizable C) : TreePaths.Realizable (-C) := by
    obtain ⟨T, P, hT, rfl⟩ := h
    refine ⟨T, ⟨P.head, P.tail⟩, hT, ?_⟩
    ext i j
    simp [pathMatrix, neg_sub]
  exact ⟨fun h ↦ by simpa using rev h, rev⟩

private theorem selected_basis {B : Mat ℤ r s} {M : Matroid (Fin (r + s))}
    (htu : TotallyUnimodular B) (h : SignedSums.RepresentsAll (tableau B) M) (hg : Graphic M) :
    TreePaths.Realizable B := by
  apply (network_iff B).mp
  let e := @finSumFinEquiv r s
  apply network_of_graphic B (M.mapEquiv e.symm) htu
  · exact standard_rep.mp (tableau_sum_labels B ▸ (relabel_rep e).mpr h)
  · exact (GraphicMatroids.graphic_mapEmbedding_iff M e.symm.toEmbedding).mpr hg

private theorem append_connected_left {T : Digraph v r} {P : Digraph v s}
    (hT : T.Connected) : (appendGraph T P).Connected := by
  intro a b
  induction hT a b with
  | rel a b h =>
    obtain ⟨i, _, rfl, rfl⟩ := h
    exact .rel _ _ ⟨Fin.castAdd s i, mem_univ _, by simp [appendGraph], by simp [appendGraph]⟩
  | refl => exact .refl _
  | symm _ _ _ ih => exact .symm _ _ ih
  | trans _ _ _ _ _ ih₁ ih₂ => exact .trans _ _ _ ih₁ ih₂

private theorem append_connected_right {P : Digraph v r} {T : Digraph v s}
    (hT : T.Connected) : (appendGraph P T).Connected := by
  intro a b
  induction hT a b with
  | rel a b h =>
    obtain ⟨i, _, rfl, rfl⟩ := h
    exact .rel _ _ ⟨Fin.natAdd r i, mem_univ _, by simp [appendGraph], by simp [appendGraph]⟩
  | refl => exact .refl _
  | symm _ _ _ ih => exact .symm _ _ ih
  | trans _ _ _ _ _ ih₁ ih₂ => exact .trans _ _ _ ih₁ ih₂

private theorem append_incidence {T : Digraph v r} {P : Digraph v s}
    {A : Mat ℤ r s} (hT : T.Tree) (hA : pathMatrix T P = A) :
    (appendGraph T P).incidence = T.incidence * tableau A := by
  have hp : T.incidence * A = P.incidence :=
    hA ▸ Polyhedra.incidence_mul_path ⟨hT.1, fun _ ↦ hT.2 _ _⟩
  ext a j
  induction j using Fin.addCases with
  | left j =>
    have h := congrFun (congrFun (Matrix.mul_one T.incidence) a) j
    simpa [appendGraph, Digraph.incidence, Matrix.mul_apply, tableau] using h.symm
  | right j =>
    simpa [appendGraph, Digraph.incidence, Matrix.mul_apply, tableau] using
      (congrFun (congrFun hp a) j).symm

private theorem append_incidence_dual {T : Digraph v s} {P : Digraph v r}
    {B : Mat ℤ r s} (hT : T.Tree) (hB : pathMatrix T P = -B.transpose) :
    (appendGraph P T).incidence = T.incidence * dualTableau B := by
  have hp : T.incidence * (-B.transpose) = P.incidence :=
    hB ▸ Polyhedra.incidence_mul_path ⟨hT.1, fun _ ↦ hT.2 _ _⟩
  ext a j
  induction j using Fin.addCases with
  | left j =>
    simpa [appendGraph, Digraph.incidence, Matrix.mul_apply, dualTableau] using
      (congrFun (congrFun hp a) j).symm
  | right j =>
    have h := congrFun (congrFun (Matrix.mul_one T.incidence) a) j
    simpa [appendGraph, Digraph.incidence, Matrix.mul_apply, dualTableau] using h.symm

private theorem incidence_rep_of_product {n : ℕ} {A : Mat ℤ r n} {M : Matroid (Fin n)}
    (hM : SignedSums.RepresentsAll A M) {T : Digraph v r} (hT : T.Forest)
    {G : Digraph v n} (hg : G.incidence = T.incidence * A) : SignedSums.RepresentsAll G.incidence M := by
  let f := Int.castRingHom ℚ
  let L := T.incidence.map f
  let C := (Polyhedra.cutMatrix T).map f
  have hCL : C * L = 1 := by
    rw [← Matrix.map_mul, Polyhedra.cut_mul_forest hT, Matrix.map_one f f.map_zero f.map_one]
  have hinj : Function.Injective L.mulVecLin := by
    intro x y he
    have h := congrArg (C *ᵥ ·) he
    change C *ᵥ (L *ᵥ x) = C *ᵥ (L *ᵥ y) at h
    simpa only [mulVec_mulVec, hCL, one_mulVec] using h
  refine ⟨hM.1, fun X hX ↦ (hM.2 X hX).trans ?_⟩
  have he : (G.incidence.map f).col = L.mulVecLin ∘ (A.map f).col := by
    rw [hg, Matrix.map_mul]
    funext j
    exact col_mul_eq_mulVec_col ..
  change LinearIndepOn ℚ (A.map f).col X ↔ LinearIndepOn ℚ (G.incidence.map f).col X
  rw [he]
  exact (L.mulVecLin.linearIndepOn_iff_of_injOn hinj.injOn).symm

private theorem graphic_of_incidence {n : ℕ} {M : Matroid (Fin n)} {G : Digraph v n}
    (h : SignedSums.RepresentsAll G.incidence M) : Graphic M := by
  refine ⟨v, n, G, M, Function.Embedding.refl _, ⟨h.1, ?_⟩, ?_⟩
  · exact (tuReduction _ _ (Polyhedra.incidence_tu G) M).mp h.2
  · apply Matroid.ext_indep
    · simp [Matroid.mapEmbedding_ground_eq]
    · intro D _
      rw [Matroid.mapEmbedding_indep_iff]
      change M.Indep (id ⁻¹' D) ∧ D ⊆ range id ↔ M.Indep D
      simp

private theorem graphic_from_network {A : Mat ℤ r s} {M : Matroid (Fin (r + s))}
    (hM : SignedSums.RepresentsAll (tableau A) M) (hr : TreePaths.Realizable A) : Graphic M := by
  obtain ⟨T, P, hT, hA⟩ := hr
  exact graphic_of_incidence (incidence_rep_of_product hM hT.1 (append_incidence hT hA))

private theorem cographic_from_network {B : Mat ℤ r s} {M : Matroid (Fin (r + s))}
    (hM : SignedSums.RepresentsAll (dualTableau B) M.dual)
    (hr : TreePaths.Realizable (-B.transpose)) : Cographic M := by
  obtain ⟨T, P, hT, hB⟩ := hr
  exact graphic_of_incidence (incidence_rep_of_product hM hT.1 (append_incidence_dual hT hB))

private theorem cographic_to_network {B : Mat ℤ r s} {M : Matroid (Fin (r + s))}
    (htu : TotallyUnimodular B) (hM : SignedSums.RepresentsAll (dualTableau B) M.dual)
    (hc : Cographic M) : TreePaths.Realizable (-B.transpose) := by
  let f := (Equiv.sumComm (Fin s) (Fin r)).trans (@finSumFinEquiv r s)
  have hp : TableauRep (-B.transpose) (M.dual.mapEquiv f.symm) :=
    standard_rep.mp (tableau_neg_transpose_labels B ▸ (relabel_rep f).mpr hM)
  have ht : TotallyUnimodular (-B.transpose) := by
    change TotallyUnimodular (fun i j ↦ -B j i)
    simpa using Polyhedra.tu_signs htu.transpose (fun _ ↦ -1) (fun _ ↦ 1)
  exact (network_iff _).mp (network_of_graphic _ _ ht hp
    ((GraphicMatroids.graphic_mapEmbedding_iff M.dual f.symm.toEmbedding).mpr hc))

private theorem no_loop_of_connected {α : Type} [Fintype α] {M : Matroid α}
    (hconn : KConnected 2 M) (hn : 2 ≤ M.E.ncard) (i : α) : ¬ M.IsLoop i := by
  intro hl
  have hs : {i} ⊆ M.E := singleton_subset_iff.mpr hl.mem_ground
  have hr : rank M {i} = 0 := by simp [BinaryMatroids.rank, hl.eRk_eq]
  have hcard := ncard_sdiff_singleton_add_one hl.mem_ground
  have hle := rank_mono M (sdiff_subset : M.E \ {i} ⊆ M.E)
  apply hconn 1 (by decide) {i}
  refine ⟨hs, by simp, by omega, ?_⟩
  unfold connectivity
  omega

private theorem dual_connected {α : Type} [Fintype α] {M : Matroid α}
    (hconn : KConnected 2 M) : KConnected 2 M.dual := by
  intro j hj X h
  apply hconn j hj X
  exact ⟨h.1, h.2.1, h.2.2.1, (connectivity_dual M h.1) ▸ h.2.2.2⟩

private theorem loopless_of_connected {n : ℕ} {G : Digraph v n} {M : Matroid (Fin n)}
    (hconn : KConnected 2 M) (hn : 2 ≤ n) (hG : SignedSums.RepresentsAll G.incidence M) :
    StarRefinement.Loopless G := by
  intro i h
  have hcard : 2 ≤ M.E.ncard := by simpa [hG.1] using hn
  apply no_loop_of_connected hconn hcard i
  have hsub : {i} ⊆ M.E := hG.1 ▸ subset_univ _
  apply (Matroid.not_isNonloop_iff (hsub (mem_singleton i))).mp
  intro hi
  have hlin := (hG.2 _ hsub).mp hi.indep
  apply (linearIndepOn_singleton_iff ℚ).mp hlin
  funext a
  simp [Digraph.incidence, Matrix.col, h]

private theorem no_reverse_pair {n : ℕ} {G : Digraph v n} {M : Matroid (Fin n)}
    (hG : SignedSums.RepresentsAll G.incidence M) {D : Set (Fin n)} (hd : D.ncard = 3)
    (hc : M.IsCircuit D) {i j : Fin n} (hi : i ∈ D) (hj : j ∈ D) (hij : i ≠ j)
    (ha : G.tail i = G.head j) (hb : G.head i = G.tail j) : False := by
  have hsub : ({i, j} : Set (Fin n)) ⊆ D := insert_subset hi (singleton_subset_iff.mpr hj)
  have hp : ({i, j} : Set (Fin n)).ncard = 2 := ncard_pair hij
  have hss : ({i, j} : Set (Fin n)) ⊂ D := ssubset_of_subset_of_ne hsub (fun h ↦ by
    rw [h, hd] at hp
    contradiction)
  let A := G.incidence.map (fun z ↦ (z : ℚ))
  have hlin : LinearIndepOn ℚ A.col {i, j} :=
    (hG.2 _ (hsub.trans hc.subset_ground)).mp (hc.ssubset_indep hss)
  have hsum : ∑ x ∈ ({i, j} : Finset (Fin n)), (1 : ℚ) • A.col x = 0 := by
    rw [Finset.sum_insert (by simpa using hij), Finset.sum_singleton]
    funext a
    simp [A, Digraph.incidence, Matrix.col, ha, hb]
  have hn := linearIndepOn_iff'.mp hlin {i, j} (fun _ ↦ 1)
    (fun _ hx ↦ by simpa using hx) hsum i (by simp)
  exact one_ne_zero hn

private theorem directed_triangle {n : ℕ} {G : Digraph v n} {M : Matroid (Fin n)}
    (hG : SignedSums.RepresentsAll G.incidence M) (hl : StarRefinement.Loopless G)
    {D : Set (Fin n)} (hd : D.ncard = 3) (hc : M.IsCircuit D)
    (hz : G.incidence *ᵥ D.indicator (fun _ ↦ (1 : ℤ)) = 0) : StarRefinement.DirectedTriangle G D := by
  have outgoing {i : Fin n} (hi : i ∈ D) :
      ∃ j ∈ D, G.tail j = G.head i := by
    let a := G.head i
    by_contra! hn
    have he : (G.incidence *ᵥ D.indicator (fun _ ↦ (1 : ℤ))) a =
        ∑ j ∈ D.toFinset, G.incidence a j := by
      change ∑ j : Fin n, G.incidence a j * D.indicator (fun _ ↦ (1 : ℤ)) j = _
      rw [← Finset.sum_subset (Finset.subset_univ D.toFinset)
        (f := fun j ↦ G.incidence a j * D.indicator (fun _ ↦ (1 : ℤ)) j)]
      · apply Finset.sum_congr rfl
        intro j hj
        simp [indicator_of_mem (mem_toFinset.mp hj)]
      · intro j _ hj
        simp [indicator_of_notMem (fun h ↦ hj (mem_toFinset.mpr h))]
    have hnneg (j : Fin n) (hj : j ∈ D.toFinset) : 0 ≤ G.incidence a j := by
      have hj' : G.tail j ≠ a := hn j (mem_toFinset.mp hj)
      simp [Digraph.incidence, hj']
      split <;> omega
    have hone : G.incidence a i = 1 := by simp [Digraph.incidence, a, hl i]
    have hle := Finset.single_le_sum hnneg (mem_toFinset.mpr hi)
    rw [hone, ← he, hz] at hle
    exact (by decide : ¬ (1 : ℤ) ≤ 0) hle
  obtain ⟨i, hi⟩ := hc.nonempty
  obtain ⟨j, hj, hjt⟩ := outgoing hi
  have hij : i ≠ j := fun h ↦ hl i (h ▸ hjt)
  have hnij : G.tail i ≠ G.head j := fun h ↦ no_reverse_pair hG hd hc hi hj hij h hjt.symm
  obtain ⟨k, hk, hkt⟩ := outgoing hj
  have hik : i ≠ k := fun h ↦ hnij (h ▸ hkt)
  have hjk : j ≠ k := fun h ↦ hl j (h ▸ hkt)
  have hD : D = {i, j, k} := by
    symm
    refine eq_of_subset_of_ncard_le (insert_subset hi (insert_subset hj (singleton_subset_iff.mpr hk))) ?_
    rw [hd, ncard_insert_of_notMem (by simp [hij, hik]), ncard_pair hjk]
  obtain ⟨l, hlD, hlt⟩ := outgoing hk
  have hkl : G.head k = G.tail i := by
    rw [hD] at hlD
    rcases mem_insert_iff.mp hlD with rfl | hlD
    · exact hlt.symm
    rcases mem_insert_iff.mp hlD with rfl | hlD
    · exact (no_reverse_pair hG hd hc hj hk hjk hlt hkt.symm).elim
    · rw [mem_singleton_iff.mp hlD] at hlt
      exact (hl k hlt).elim
  let f : Fin 3 → Fin v := ![G.tail i, G.head i, G.head j]
  have hf : Function.Injective f := by
    intro a b hab
    have hi' := hl i
    have hj' : G.head i ≠ G.head j := hjt ▸ hl j
    fin_cases a <;> fin_cases b <;> simp [f] at hab ⊢ <;> grind
  refine ⟨hd, ⟨f, hf⟩, ?_⟩
  intro q
  fin_cases q
  · exact ⟨i, hi, rfl, rfl⟩
  · exact ⟨j, hj, hjt, rfl⟩
  · exact ⟨k, hk, hkt, hkl⟩

private theorem graphic_display {B : Mat ℤ r s} {M : Matroid (Fin (r + s))}
    (hM : SignedSums.RepresentsAll (tableau B) M) (hconn : KConnected 2 M) (hn : 2 ≤ r + s)
    {T : TreePaths.TreeEdges r} {P : TreePaths.ColumnPairs r s} (hT : T.Tree) (hB : pathMatrix T P = B) :
    GraphicDisplay B M T P := by
  have hinc := append_incidence hT hB
  have hrep := incidence_rep_of_product hM hT.1 hinc
  have hl := loopless_of_connected hconn hn hrep
  have hker (z : Fin (r + s) → ℤ) : tableau B *ᵥ z = 0 ↔ (appendGraph T P).incidence *ᵥ z = 0 := by
    rw [hinc, ← mulVec_mulVec]
    refine ⟨fun h ↦ by rw [h, mulVec_zero], fun h ↦ ?_⟩
    have he := congrArg (Polyhedra.cutMatrix T *ᵥ ·) h
    simpa only [mulVec_mulVec, ← Matrix.mul_assoc, Polyhedra.cut_mul_forest hT.1,
      Matrix.one_mul, mulVec_zero] using he
  exact ⟨append_connected_left hT.2, hl, hrep, hker,
    fun D hd hc hz ↦ directed_triangle hrep hl hd hc ((hker _).mp hz)⟩

private theorem tableau_action (B : Mat ℤ r s) (z : Fin (r + s) → ℤ) :
    tableau B *ᵥ z = (z ∘ Fin.castAdd s) + B *ᵥ (z ∘ Fin.natAdd r) := by
  ext i
  simp [mulVec, dotProduct, Fin.sum_univ_add, tableau, Matrix.one_apply]

private theorem dual_action (B : Mat ℤ r s) (y : Fin s → ℤ) :
    y ᵥ* dualTableau B = Fin.addCases (-(B *ᵥ y)) y := by
  ext j
  induction j using Fin.addCases with
  | left j =>
    simp [vecMul, mulVec, dotProduct, dualTableau, mul_neg, Finset.sum_neg_distrib, mul_comm]
  | right j =>
    simp [vecMul, dotProduct, dualTableau, Matrix.one_apply]

private theorem potential_diff {n : ℕ} (G : Digraph v n) (p : Fin v → ℤ) (i : Fin n) :
    (p ᵥ* G.incidence) i = p (G.head i) - p (G.tail i) := by
  simp [vecMul, dotProduct, Digraph.incidence, mul_sub, Finset.sum_sub_distrib, mul_ite]

/-- The tree cut matrix integrates arbitrary integer coordinates on the tree edges. -/
private theorem cographic_display {B : Mat ℤ r s} {M : Matroid (Fin (r + s))}
    (hM : SignedSums.RepresentsAll (dualTableau B) M.dual) (hconn : KConnected 2 M) (hn : 2 ≤ r + s)
    {T : TreePaths.TreeEdges s} {P : TreePaths.ColumnPairs s r} (hT : T.Tree) (hB : pathMatrix T P = -B.transpose) :
    CographicDisplay B M T P := by
  let G := appendGraph P T
  have hinc : G.incidence = T.incidence * dualTableau B := append_incidence_dual hT hB
  have hrep := incidence_rep_of_product hM hT.1 hinc
  refine ⟨append_connected_right hT.2, loopless_of_connected (dual_connected hconn) hn hrep,
    hrep, ?_⟩
  intro z
  have hpot (p : Fin (s + 1) → ℤ) : p ᵥ* G.incidence =
      Fin.addCases (-(B *ᵥ (p ᵥ* T.incidence))) (p ᵥ* T.incidence) := by
    rw [hinc, ← vecMul_vecMul, dual_action]
  constructor
  · intro hz
    let y := z ∘ Fin.natAdd r
    let p := y ᵥ* Polyhedra.cutMatrix T
    have hp : p ᵥ* T.incidence = y := by
      dsimp only [p]
      rw [vecMul_vecMul, Polyhedra.cut_mul_forest hT.1, vecMul_one]
    have hcoord : z ∘ Fin.castAdd s = -(B *ᵥ y) := by
      rw [tableau_action] at hz
      exact eq_neg_of_add_eq_zero_left hz
    have he : z = p ᵥ* G.incidence := by
      rw [hpot, hp, ← hcoord]
      exact (funext (Fin.addCases_castAdd_natAdd z)).symm
    exact ⟨p, fun j ↦ (congrFun he j).trans (potential_diff G p j)⟩
  · rintro ⟨p, hp⟩
    have he : z = p ᵥ* G.incidence := funext fun j ↦ (hp j).trans (potential_diff G p j).symm
    rw [he, hpot, tableau_action]
    have hleft : Fin.addCases (-(B *ᵥ (p ᵥ* T.incidence))) (p ᵥ* T.incidence) ∘
        Fin.castAdd s = -(B *ᵥ (p ᵥ* T.incidence)) := by funext j; simp
    have hright : Fin.addCases (-(B *ᵥ (p ᵥ* T.incidence))) (p ᵥ* T.incidence) ∘
        Fin.natAdd r = p ᵥ* T.incidence := by funext j; simp
    rw [hleft, hright, neg_add_cancel]

private theorem relianceBridge : RelianceBridge := by
  refine ⟨recognizer_exists, ?_⟩
  intro r s B htu
  have hb := tableau_block_tu htu
  have ht := entries_ternary hb
  have hd : ∀ i j, Ternary ((-B.transpose) i j) := by
    intro i j
    rcases ht j i with h | h | h <;> simp [Ternary, h]
  refine ⟨ht, hd, network_iff B, (network_iff B.transpose).trans realizable_neg.symm, ?_⟩
  intro M hM
  have hdual := dual_rep hM
  have hg : Graphic M ↔ TreePaths.Realizable B := ⟨selected_basis hb hM, graphic_from_network hM⟩
  have hc : Cographic M ↔ TreePaths.Realizable (-B.transpose) :=
    ⟨cographic_to_network hb hdual, cographic_from_network hdual⟩
  refine ⟨hdual, hg, hc, ?_⟩
  intro hconn hn a ha
  apply call_of_spec ha ht
  · intro T P hT hB
    exact ⟨hg.mpr ⟨T, P, hT, hB⟩, graphic_display hM hconn hn hT hB⟩
  · intro hno
    refine ⟨fun h ↦ hno (hg.mp h), ?_⟩
    apply call_of_spec ha hd
    · intro T P hT hB
      exact ⟨hc.mpr ⟨T, P, hT, hB⟩, cographic_display hdual hconn hn hT hB⟩
    · exact fun hno h ↦ hno (hc.mp h)

end Displays

/-- Rank and cycle identities, preservation, signed network displays and the rank witness. -/
theorem main : Statement :=
  ⟨properSumIdentities, preservation, relianceBridge, rankWitness⟩

end GroupOptimization.TableauTests
