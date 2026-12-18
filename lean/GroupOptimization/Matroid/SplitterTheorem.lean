import GroupOptimization.Statements.Splitter
import GroupOptimization.Matroid.WheelTheorem

/-! # Induced separations and nested minors of finite binary matroids -/

namespace GroupOptimization.Splitter

open Set GroupOptimization.BinaryMatroids GroupOptimization.MatroidMinors
open scoped Classical

variable {α : Type} [Fintype α] {M N H : Matroid α}

/-- A cut of order at most `q` separating two prescribed terminal sets. -/
private def HasCut (M : Matroid α) (A B : Set α) (q : ℕ) : Prop :=
  ∃ X ⊆ M.E, A ⊆ X ∧ B ⊆ M.E \ X ∧ connectivity M X ≤ q

private theorem induces_iff_cut {S : Set α} (hN : N.IsMinor M) (hs : IsExactSeparation 3 N S) :
    InducesThreeSeparation N M S ↔ HasCut M S (N.E \ S) 2 := by
  obtain ⟨⟨hSE, hS, hB, -⟩, hconn⟩ := hs
  constructor
  · rintro ⟨X, ⟨⟨hX, _, _, _⟩, h⟩, rfl⟩
    refine ⟨X,hX,inter_subset_left,?_,by omega⟩
    exact fun x hx ↦ ⟨hN.subset hx.1, fun h ↦ hx.2 ⟨h,hx.1⟩⟩
  rintro ⟨X, hX, hSX, hBX, hq⟩
  have heq : X ∩ N.E = S := by
    apply le_antisymm _ (subset_inter hSX hSE)
    intro x hx
    by_contra h
    exact (hBX ⟨hx.2,h⟩).2 hx.1
  have hlow := (minorLaws M).2.2 N hN X hX
  rw [heq] at hlow
  exact ⟨X, ⟨⟨hX, hS.trans (ncard_le_ncard hSX), hB.trans (ncard_le_ncard hBX), by omega⟩,
    by omega⟩, heq⟩

/-- Uncross deletion and contraction cuts with the same terminals (Truemper 6.3.6).
The two cross-corners have total rank at most twice the allowed sum plus one. -/
private theorem cut_of_delete_contract {A B : Set α} {e : α} {q : ℕ} (he : e ∈ M.E)
    (hd : HasCut (M.delete {e}) A B q) (hc : HasCut (M.contract {e}) A B q) :
    HasCut M A B q := by
  let G := M.E \ {e}
  obtain ⟨W, hW, haW, hbW, hwd⟩ := hd
  obtain ⟨U, hU, haU, hbU, huc⟩ := hc
  change W ⊆ G at hW
  change U ⊆ G at hU
  change B ⊆ G \ W at hbW
  change B ⊆ G \ U at hbU
  change rank (M.delete {e}) W + rank (M.delete {e}) (G \ W) - rank (M.delete {e}) G ≤ q at hwd
  change rank (M.contract {e}) U + rank (M.contract {e}) (G \ U) - rank (M.contract {e}) G ≤ q at huc
  rw [rank_delete M hW, rank_delete M (X := G \ W) sdiff_subset,
    rank_delete M (X := G) Subset.rfl] at hwd
  have he' : ({e} : Set α) ⊆ M.E := singleton_subset_iff.mpr he
  have hrU := rank_contract M he' hU
  have hrV := rank_contract M he' (X := G \ U) sdiff_subset
  have hrG := rank_contract M he' (X := G) Subset.rfl
  have hGE : G ∪ {e} = M.E := sdiff_union_of_subset he'
  rw [hGE] at hrG
  have he1 : rank M {e} ≤ 1 := by
    rw [← Nat.cast_le (α := ℕ∞), Nat.cast_one, cast_rank]
    simpa using M.eRk_le_encard {e}
  have hg := rank_mono M (show G ⊆ M.E from sdiff_subset)
  let X := (U ∪ {e}) ∪ W
  let Y := U ∩ W
  have hx : X ⊆ M.E := union_subset (union_subset (hU.trans sdiff_subset) he') (hW.trans sdiff_subset)
  have hy : Y ⊆ M.E := inter_subset_left.trans (hU.trans sdiff_subset)
  have hset₁ : M.E \ X = ((G \ U) ∪ {e}) ∩ (G \ W) := by
    ext z
    simp only [X, G, mem_sdiff, mem_union, mem_inter_iff, mem_singleton_iff]
    tauto
  have hset₂ : M.E \ Y = ((G \ U) ∪ {e}) ∪ (G \ W) := by
    ext z
    have hz : z = e → z ∈ M.E := fun h ↦ h ▸ he
    have hu : z ∈ U → z ≠ e := fun h ↦ (hU h).2
    simp only [Y, G, mem_sdiff, mem_union, mem_inter_iff, mem_singleton_iff]
    tauto
  have hset₃ : (U ∪ {e}) ∩ W = Y := by
    ext z
    have hz : z ∈ W → z ∉ ({e} : Set α) := fun h ↦ (hW h).2
    simp only [Y, mem_union, mem_inter_iff] at *
    tauto
  have h₁ := rank_submod M (U ∪ {e}) W
  have h₂ := rank_submod M ((G \ U) ∪ {e}) (G \ W)
  rw [hset₃] at h₁
  change rank M X + rank M Y ≤ _ at h₁
  rw [← hset₁, ← hset₂] at h₂
  have hor : connectivity M X ≤ q ∨ connectivity M Y ≤ q := by
    unfold connectivity
    omega
  rcases hor with h | h
  · refine ⟨X,hx,haW.trans subset_union_right,?_,h⟩
    rw [hset₁]
    exact subset_inter (hbU.trans subset_union_left) hbW
  · refine ⟨Y,hy,subset_inter haU haW,?_,h⟩
    rw [hset₂]
    exact hbW.trans subset_union_right

section Relabelling

variable {β γ : Type}

private theorem map_comp (L : Matroid α) (f : α ↪ β) (g : β ↪ γ) :
    (L.mapEmbedding f).mapEmbedding g = L.mapEmbedding (f.trans g) := by
  apply Matroid.ext_indep
  · simp [image_image]
  intro I hI
  have hgr : I ⊆ range (f.trans g) := by
    intro z hz
    obtain ⟨y,⟨x,_,rfl⟩,rfl⟩ := hI hz
    exact ⟨x,rfl⟩
  have hg : I ⊆ range g := hI.trans (image_subset_range _ _)
  have hf : g ⁻¹' I ⊆ range f := by
    intro x hx
    obtain ⟨y,hy⟩ := hgr hx
    exact ⟨y, g.injective hy⟩
  simp only [Matroid.mapEmbedding_indep_iff, hg, hf, hgr, and_true]
  rfl

private theorem map_refl (L : Matroid α) : L.mapEquiv (Equiv.refl α) = L := by
  apply Matroid.ext_indep <;> simp

private theorem map_cancel (L : Matroid α) (σ : α ≃ β) :
    (L.mapEquiv σ).mapEquiv σ.symm = L := by
  apply Matroid.ext_indep <;> simp [image_image]

private theorem map_delete (L : Matroid α) (f : α ↪ β) (D : Set α) :
    (L.delete D).mapEmbedding f = (L.mapEmbedding f).delete (f '' D) := by
  apply Matroid.ext_indep
  · simp [Matroid.delete_ground, image_sdiff f.injective]
  intro I _
  simp only [Matroid.delete_indep_iff, Matroid.mapEmbedding_indep_iff]
  have hd : Disjoint (f ⁻¹' I) D ↔ Disjoint I (f '' D) := by
    rw [disjoint_left, disjoint_left]
    exact ⟨fun h _ hi ⟨x,hx,hfx⟩ ↦ h (show f x ∈ I from hfx ▸ hi) hx, fun h x hi hx ↦ h hi ⟨x,hx,rfl⟩⟩
  rw [hd]
  tauto

private theorem map_contract (L : Matroid α) (f : α ↪ β) (D : Set α) :
    (L.contract D).mapEmbedding f = (L.mapEmbedding f).contract (f '' D) := by
  apply Matroid.dual_injective
  have hdual (P : Matroid α) : (P.mapEmbedding f).dual = P.dual.mapEmbedding f := Matroid.map_dual
  rw [hdual, Matroid.dual_contract, Matroid.dual_contract, hdual, map_delete]

private theorem minor_map (f : α ↪ β) (hm : N.IsMinor M) :
    (N.mapEmbedding f).IsMinor (M.mapEmbedding f) := by
  obtain ⟨D,R,rfl⟩ := hm
  exact ⟨f '' D, f '' R, (map_delete ..).trans (congrArg (fun P : Matroid β ↦ P.delete (f '' R)) (map_contract ..))⟩

private theorem step_map (f : α ↪ β) (h : SingleStep N M) :
    SingleStep (N.mapEmbedding f) (M.mapEmbedding f) := by
  obtain ⟨e,he,hd | hc⟩ := h
  · refine ⟨_,mem_image_of_mem _ he,Or.inl ?_⟩
    simpa [← hd] using (map_delete M f {e}).symm
  · refine ⟨_,mem_image_of_mem _ he,Or.inr ?_⟩
    simpa [← hc] using (map_contract M f {e}).symm

private theorem connected_map (f : α ↪ β) {k : ℕ} :
    KConnected k (M.mapEmbedding f) ↔ KConnected k M := by
  have rank_im {X : Set α} (hX : X ⊆ M.E) : rank (M.mapEmbedding f) (f '' X) = rank M X :=
    congrArg ENat.toNat (M.eRk_map f.injective.injOn hX)
  have sep {X : Set α} (hX : X ⊆ M.E) (j : ℕ) :
      IsSeparation j (M.mapEmbedding f) (f '' X) ↔ IsSeparation j M X := by
    simp only [IsSeparation, connectivity, Matroid.mapEmbedding_ground_eq, ← image_sdiff f.injective,
      rank_im hX, rank_im sdiff_subset, rank_im Subset.rfl, f.injective.injOn.ncard_image,
      hX, image_mono (f := f) hX, true_and]
  constructor
  · intro h j hj X hs
    exact h j hj _ ((sep hs.1 j).mpr hs)
  intro h j hj Y hs
  obtain ⟨X,hX,rfl⟩ := subset_image_iff.mp hs.1
  exact h j hj X ((sep hX j).mp hs)

private theorem wheel_map {r : ℕ} (f : α ↪ β) (h : IsWheelOfOrder r M) :
    IsWheelOfOrder r (M.mapEmbedding f) := by
  obtain ⟨W,l,hw,rfl⟩ := h
  exact ⟨W,l.trans f,hw,(map_comp W l f).symm⟩

private theorem step_strict (h : SingleStep N M) : N.IsStrictMinor M := by
  rcases h with ⟨e,he,hd | hc⟩
  · subst N
    exact ⟨⟨∅,{e},by simp⟩,fun h ↦ (h.subset he).2 rfl⟩
  · subst N
    exact ⟨⟨{e},∅,by simp⟩,fun h ↦ (h.subset he).2 rfl⟩

theorem not_connected_extension_of_splitter {C : Set (Matroid α)} (h : IsSplitter C N)
    (hM : M ∈ C) (hstep : SingleStep N M) : ¬ KConnected 3 M := by
  apply h.2.2.2 M hM
  exact ⟨Equiv.refl α, by rw [map_refl]; exact step_strict hstep⟩

/-- The first transition of a nested chain already violates one of the local tests. -/
theorem splitter_of_nested (nested : NestedSplitter) {C : Set (Matroid α)} (hC : ClosedBinaryClass C)
    (hN : N ∈ C) (hc : KConnected 3 N) (hs : 6 ≤ N.E.ncard)
    (hstep : ∀ H ∈ C, SingleStep N H → ¬ KConnected 3 H)
    (hw : ∀ r, 3 ≤ r → IsWheelOfOrder r N → ∀ W ∈ C, ¬ IsWheelOfOrder (r+1) W) :
    IsSplitter C N := by
  refine ⟨hN,hc,hs,?_⟩
  intro M hM hcopy hconn
  obtain ⟨t,ht,s,P,⟨σ,hσ⟩,hlast,hpc,_,htr⟩ := nested α M N (hC M hM).1 hconn hc hs hcopy
  have transMinor (i : Fin t) : (P i.castSucc).IsMinor (P i.succ) := by
    specialize htr i
    split at htr
    · exact htr.1
    · exact (step_strict htr).isMinor
  have member (i : Fin (t+1)) : P i ∈ C := by
    induction i using Fin.reverseInduction with
    | last => simpa [hlast] using hM
    | cast i ih => exact (hC (P i.succ) ih).2.1 _ (transMinor i)
  let i : Fin t := ⟨0,ht⟩
  have hz : i.castSucc = 0 := Fin.ext rfl
  have hh := htr i
  rw [hz, ← hσ] at hh
  split at hh
  · obtain ⟨_,r,hr,hw₀,hw₁⟩ := hh
    have hwl := wheel_map σ.symm.toEmbedding hw₀
    change IsWheelOfOrder r ((N.mapEquiv σ).mapEquiv σ.symm) at hwl
    rw [map_cancel] at hwl
    exact hw r hr hwl _ (member i.succ) hw₁
  · have h := step_map σ.symm.toEmbedding hh
    change SingleStep ((N.mapEquiv σ).mapEquiv σ.symm) ((P i.succ).mapEquiv σ.symm) at h
    rw [map_cancel] at h
    exact hstep _ ((hC _ (member i.succ)).2.2 σ.symm) h
      ((connected_map σ.symm.toEmbedding).mpr (hpc i.succ))

end Relabelling

section ConsecutiveWheels

open Submodule
local notation "F" => ZMod 2

private abbrev spoke {r : ℕ} (i : Fin r) := Fin.castAdd r i
private abbrev rim {r : ℕ} (i : Fin r) := Fin.natAdd r i

private def wheelNext {r : ℕ} (i : Fin r) : Fin r :=
  ⟨(i.val+1) % r, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩

private lemma spoke_col {r : ℕ} (i : Fin r) :
    (wheelMatrix r).col (spoke i) = Pi.single i 1 := by
  ext j
  simp [Matrix.col,wheelMatrix,tableau,spoke,Matrix.one_apply,Pi.single_apply,eq_comm]

private lemma rim_col {r : ℕ} (i : Fin r) :
    (wheelMatrix r).col (rim i) = Pi.single i 1 + Pi.single (wheelNext i) 1 := by
  ext j
  change @Fin.addCases r r (fun _ ↦ F) ((1 : Matrix (Fin r) (Fin r) F) j)
    (fun t : Fin r ↦ (if j = t then 1 else 0) + if j.val = (t.val+1)%r then 1 else 0)
    (Fin.natAdd r i) = _
  rw [Fin.addCases_right]
  simp only [Pi.add_apply, Pi.single_apply, Fin.ext_iff, wheelNext]

private def survivingEdges (r : ℕ) : Fin (r+r) ↪ Fin ((r+1)+(r+1)) :=
  finSumFinEquiv.symm.toEmbedding.trans <|
    ((Fin.castSuccEmb (n := r)).sumMap Fin.castSuccEmb).trans finSumFinEquiv.toEmbedding

@[simp] private lemma surviving_spoke {r : ℕ} (i : Fin r) :
    survivingEdges r (spoke i) = spoke i.castSucc := by
  simp [survivingEdges,spoke]

@[simp] private lemma surviving_rim {r : ℕ} (i : Fin r) :
    survivingEdges r (rim i) = rim i.castSucc := by
  simp only [survivingEdges, rim, Function.Embedding.trans_apply, Equiv.coe_toEmbedding, finSumFinEquiv_symm_apply_natAdd]
  rfl

/-- Identify the last rim vertex with the first one. The binary incidence
vector of the contracted edge generates the kernel. -/
private def mergeVertex (r : ℕ) [NeZero r] : (Fin (r+1) → F) →ₗ[F] (Fin r → F) where
  toFun v i := v i.castSucc + if i = 0 then v (Fin.last r) else 0
  map_add' x y := by ext i; by_cases h : i = 0 <;> simp [h,add_add_add_comm]
  map_smul' c x := by ext i; by_cases h : i = 0 <;> simp [h,mul_add]

private def vertexImage {r : ℕ} [NeZero r] (j : Fin (r+1)) := Fin.ofNat r j.val

private lemma merge_single {r : ℕ} [NeZero r] (i : Fin (r+1)) :
    mergeVertex r (Pi.single i 1) = Pi.single (vertexImage i) 1 := by
  induction i using Fin.lastCases with
  | last =>
    have hv : vertexImage (Fin.last r) = (0 : Fin r) := by
      apply Fin.ext
      simp [vertexImage,Fin.ofNat]
    rw [hv]
    ext j
    by_cases hz : j = 0 <;> simp [mergeVertex,Pi.single_apply,Fin.castSucc_ne_last,
      Ne.symm (Fin.castSucc_ne_last j),hz,NeZero.ne r]
  | cast i =>
    have hv : vertexImage i.castSucc = i := Fin.ext (Nat.mod_eq_of_lt i.isLt)
    rw [hv]
    ext j
    simp only [mergeVertex,LinearMap.coe_mk,AddHom.coe_mk,Pi.single_apply,
      Fin.castSucc_inj,Ne.symm (Fin.castSucc_ne_last i),if_false,ite_self,add_zero]

private lemma vertex_next {r : ℕ} [NeZero r] (i : Fin r) :
    vertexImage (wheelNext i.castSucc) = wheelNext i := by
  apply Fin.ext
  change ((i.val+1) % (r+1)) % r = (i.val+1) % r
  rw [Nat.mod_eq_of_lt (by omega : i.val+1 < r+1)]

private lemma merge_wheel_col {r : ℕ} [NeZero r] (j : Fin (r+r)) :
    mergeVertex r ((wheelMatrix (r+1)).col (survivingEdges r j)) = (wheelMatrix r).col j := by
  have vertex_old (i : Fin r) : vertexImage i.castSucc = i := by
    apply Fin.ext
    exact Nat.mod_eq_of_lt i.isLt
  induction j using Fin.addCases with
  | left i =>
    change mergeVertex r ((wheelMatrix (r+1)).col (survivingEdges r (spoke i))) = _
    rw [surviving_spoke,spoke_col,merge_single,vertex_old,spoke_col]
  | right i =>
    change mergeVertex r ((wheelMatrix (r+1)).col (survivingEdges r (rim i))) = _
    rw [surviving_rim,rim_col,map_add,merge_single,merge_single,vertex_old,vertex_next,rim_col]

private lemma wheelLast_col {r : ℕ} :
    (wheelMatrix (r+1)).col (rim (Fin.last r)) = Pi.single (Fin.last r) 1 + Pi.single 0 1 := by
  rw [rim_col, show wheelNext (Fin.last r) = 0 by apply Fin.ext; simp [wheelNext]]

private lemma merge_ker {r : ℕ} [NeZero r] :
    span F {(wheelMatrix (r+1)).col (rim (Fin.last r))} = LinearMap.ker (mergeVertex r) := by
  rw [wheelLast_col]
  have h0 : (Fin.last r : Fin (r+1)) ≠ 0 := fun h ↦ NeZero.ne r (congrArg Fin.val h)
  apply le_antisymm
  · rw [span_singleton_le_iff_mem,LinearMap.mem_ker,map_add,merge_single,merge_single]
    have eqv : vertexImage (Fin.last r) = (vertexImage (0 : Fin (r+1))) := by
      apply Fin.ext
      simp [vertexImage,Fin.ofNat]
    rw [eqv,← two_smul F,show (2 : F) = 0 by decide,zero_smul]
  intro v hv
  change mergeVertex r v = 0 at hv
  apply mem_span_singleton.mpr
  refine ⟨v (Fin.last r),?_⟩
  ext j
  induction j using Fin.lastCases with
  | last => simp [Pi.single_apply,h0,Ne.symm h0]
  | cast i =>
    have h := congrFun hv i
    change v i.castSucc + (if i = 0 then v (Fin.last r) else 0) = 0 at h
    have hi : i.castSucc = 0 ↔ i = 0 := by
      change i.castSucc = (0 : Fin r).castSucc ↔ _
      exact Fin.castSucc_inj
    change v (Fin.last r) * ((Pi.single (Fin.last r) 1 : Fin (r+1) → F) i.castSucc +
      (Pi.single 0 1 : Fin (r+1) → F) i.castSucc) = v i.castSucc
    simp only [Pi.single_apply, Fin.castSucc_ne_last, if_false, zero_add, hi]
    by_cases hz : i = 0
    · have h0i := hi.mpr hz
      have hh : v i.castSucc + v (Fin.last r) = 0 := by simpa only [hz,if_true] using h
      have hh' := eq_neg_of_add_eq_zero_left hh
      simpa only [hz,if_true,mul_one,ZMod.neg_eq_self_mod_two] using hh'.symm
    · have h0i := mt hi.mp hz
      simpa only [hz,if_false,mul_zero] using (show v i.castSucc = 0 by simpa [hz] using h).symm

/-- Contract the final rim edge, then restrict to the surviving spokes and rims. -/
private theorem standardWheel_restrict {r : ℕ} [NeZero r]
    {L : Matroid (Fin (r+r))} {W : Matroid (Fin ((r+1)+(r+1)))}
    (hL : IsStandardWheel r L) (hW : IsStandardWheel (r+1) W) :
    L.mapEmbedding (survivingEdges r) = (W.contract {rim (Fin.last r)}).delete (range (survivingEdges r))ᶜ := by
  let e := rim (Fin.last r)
  let l := survivingEdges r
  let v := (wheelMatrix (r+1)).col
  have he : e ∈ W.E := hW.1 ▸ mem_univ e
  have hn : v e ≠ 0 := by
    have h0 : (Fin.last r : Fin (r+1)) ≠ 0 := fun h ↦ NeZero.ne r (congrArg Fin.val h)
    intro h
    have hh := congrFun h (Fin.last r)
    change (wheelMatrix (r+1)).col (rim (Fin.last r)) (Fin.last r) = 0 at hh
    rw [wheelLast_col] at hh
    simpa [Pi.single_apply,h0,Ne.symm h0] using hh
  have hI : W.Indep {e} := (hW.2 _ (singleton_subset_iff.mpr he)).mpr (LinearIndepOn.singleton hn)
  have hground : range l ⊆ (W.contract {e}).E := by
    rintro _ ⟨i,rfl⟩
    refine ⟨hW.1 ▸ trivial,?_⟩
    change survivingEdges r i ≠ rim (Fin.last r)
    induction i using Fin.addCases with
    | left i =>
      rw [show survivingEdges r (Fin.castAdd r i) = _ from surviving_spoke i]
      intro h
      have hv := congrArg Fin.val h
      simp [spoke,rim] at hv
      omega
    | right i =>
      rw [show survivingEdges r (Fin.natAdd r i) = _ from surviving_rim i]
      exact fun h ↦ Fin.castSucc_ne_last i ((Fin.natAdd_inj _).mp h)
  let D := (range l)ᶜ
  apply Matroid.ext_indep
  · change l '' L.E = (W.contract {e}).E \ D
    rw [hL.1,image_univ,Set.sdiff_compl,inter_eq_right.mpr hground]
  intro I hsub
  obtain ⟨J,hJ,rfl⟩ := subset_image_iff.mp hsub
  have hJl : l '' J ⊆ range l := image_subset_range .. 
  have hdj : Disjoint (l '' J) D := disjoint_left.mpr fun _ h hh ↦ hh (hJl h)
  rw [Matroid.mapEmbedding,Matroid.map_image_indep_iff hJ,Matroid.delete_indep_iff,and_iff_left hdj,
    hL.2 J hJ,contract_quotient hW.2 hI.isBasis_self (hJl.trans hground)]
  let K := span F (v '' {e})
  have hK : K = LinearMap.ker (mergeVertex r) := by simpa [K,v,e] using (merge_ker (r := r))
  let f := K.liftQ (mergeVertex r) hK.le
  have hi : Function.Injective f := LinearMap.ker_eq_bot.mp (K.ker_liftQ_eq_bot' _ hK)
  have hcomp : ((f ∘ K.mkQ ∘ v) ∘ l) = (wheelMatrix r).col := funext merge_wheel_col
  change LinearIndepOn F _ J ↔ LinearIndepOn F (K.mkQ ∘ v) (l '' J)
  rw [← f.linearIndepOn_iff_of_injOn hi.injOn]
  constructor
  · intro hj
    rw [← hcomp] at hj
    exact hj.image_of_comp l _
  · intro hj
    rw [← hcomp]
    exact hj.comp_of_image l.injective.injOn

private theorem standardWheel_minor {r : ℕ} [NeZero r]
    {L : Matroid (Fin (r+r))} {W : Matroid (Fin ((r+1)+(r+1)))}
    (hL : IsStandardWheel r L) (hW : IsStandardWheel (r+1) W) :
    (L.mapEmbedding (survivingEdges r)).IsMinor W :=
  ⟨_,_,standardWheel_restrict hL hW⟩

/-- Any labelling of the next wheel contains a proper copy of the given wheel. -/
theorem properCopy_consecutive_wheels {r : ℕ} (hr : 3 ≤ r)
    (hn : IsWheelOfOrder r N) (hm : IsWheelOfOrder (r+1) M) : HasProperCopy M N := by
  obtain ⟨L,f,hL,rfl⟩ := hn
  obtain ⟨W,g,hW,rfl⟩ := hm
  have : NeZero r := ⟨by omega⟩
  obtain ⟨σ,hσ⟩ := Equiv.Perm.exists_extending_pair f ((survivingEdges r).trans g)
    f.injective ((survivingEdges r).trans g).injective
  refine ⟨σ,Matroid.isStrictMinor_iff_isMinor_ne.mpr ⟨?_,?_⟩⟩
  · have h := minor_map g (standardWheel_minor hL hW)
    change ((L.mapEmbedding f).mapEmbedding σ.toEmbedding).IsMinor _
    rw [map_comp]
    rw [map_comp] at h
    have hf : f.trans σ.toEmbedding = (survivingEdges r).trans g := by ext i; exact hσ i
    exact hf ▸ h
  · intro eq
    have h := congrArg (fun P : Matroid α ↦ P.E.ncard) eq
    simp only [Matroid.mapEquiv_ground_eq,Matroid.mapEmbedding_ground_eq,
      σ.injective.injOn.ncard_image,f.injective.injOn.ncard_image,g.injective.injOn.ncard_image,
      hL.1,hW.1,ncard_univ,Nat.card_eq_fintype_card,Fintype.card_fin] at h
    omega

theorem splitterCriterion_of_nested (nested : NestedSplitter)
    {C : Set (Matroid α)} (hC : ClosedBinaryClass C) : SplitterCriterion C := by
  intro N hn hc hs
  constructor
  · intro h
    refine ⟨fun _ hm hstep ↦ not_connected_extension_of_splitter h hm hstep,?_⟩
    intro r hr hw W hm hw'
    exact h.2.2.2 W hm (properCopy_consecutive_wheels hr hw hw')
      ((wheelLaws W (r+1) (by omega) hw').2.2.1)
  · rintro ⟨hstep,hw⟩
    exact splitter_of_nested nested hC hn hc hs hstep hw

end ConsecutiveWheels

/-- One ascent inside the host (the local conclusion of the Splitter Theorem). -/
def HasSplitterAscent : Prop :=
  ∀ (α : Type) [Fintype α] (M N : Matroid α), Binary M → KConnected 3 M →
    KConnected 3 N → 6 ≤ N.E.ncard → HasProperCopy M N →
    ∃ (σ : Equiv.Perm α) (H : Matroid α), H.IsMinor M ∧ KConnected 3 H ∧
      (SingleStep (N.mapEquiv σ) H ∨ WheelStep (N.mapEquiv σ) H)

private def Chain (N M : Matroid α) (t : ℕ) :=
  ∃ (s : Fin (t + 1)) (P : Fin (t + 1) → Matroid α),
    (∃ σ : Equiv.Perm α, N.mapEquiv σ = P 0) ∧ P (Fin.last t) = M ∧
    (∀ i, KConnected 3 (P i)) ∧ (¬ IsWheel N → s.val = 0) ∧
    ∀ i : Fin t, if i.val < s.val then WheelStep (P i.castSucc) (P i.succ)
      else SingleStep (P i.castSucc) (P i.succ)

private lemma wheel_card {r : ℕ} (hw : IsWheelOfOrder r M) : M.E.ncard = r+r := by
  obtain ⟨W,f,hW,rfl⟩ := hw
  simp only [Matroid.mapEmbedding_ground_eq, f.injective.injOn.ncard_image,
    hW.1,ncard_univ,Nat.card_eq_fintype_card,Fintype.card_fin]

private lemma wheelStep_map (σ : Equiv.Perm α) (h : WheelStep N M) :
    WheelStep (N.mapEquiv σ) (M.mapEquiv σ) := by
  obtain ⟨hm,r,hr,hn,hw⟩ := h
  exact ⟨minor_map _ hm,r,hr,wheel_map _ hn,wheel_map _ hw⟩

private lemma chain_prepend {t : ℕ} (hc : KConnected 3 N) (σ : Equiv.Perm α)
    (hstep : SingleStep (N.mapEquiv σ) H ∨ WheelStep (N.mapEquiv σ) H)
    (ht : Chain H M t) : Chain N M (t+1) := by
  obtain ⟨s,P,⟨τ,hτ⟩,hM,hconn,hs,htr⟩ := ht
  let L := N.mapEquiv (σ.trans τ)
  have hL : (N.mapEquiv σ).mapEquiv τ = L := map_comp N σ.toEmbedding τ.toEmbedding
  have hlc : KConnected 3 L := (connected_map (σ.trans τ).toEmbedding).mpr hc
  let P' := Fin.cons (α := fun _ : Fin (t+2) ↦ Matroid α) L P
  have hpc : ∀ i, KConnected 3 (P' i) := Fin.cases hlc hconn
  have hstart : ∃ ρ : Equiv.Perm α, N.mapEquiv ρ = P' 0 := ⟨σ.trans τ,rfl⟩
  have hend : P' (Fin.last (t+1)) = M := hM
  rcases hstep with h | h
  · have hw : ¬ IsWheel H := by
      rintro ⟨r,hr,hwr⟩
      apply (wheelLaws H r hr hwr).2.2.2
      obtain ⟨e,he,hd | hd⟩ := h
      all_goals have hh := (connected_map σ.toEmbedding).mpr hc
      · exact ⟨e,he,Or.inl (hd ▸ hh)⟩
      · exact ⟨e,he,Or.inr (hd ▸ hh)⟩
    have hs0 := hs hw
    have hh := step_map τ.toEmbedding h
    change SingleStep ((N.mapEquiv σ).mapEquiv τ) (H.mapEquiv τ) at hh
    rw [hL,hτ] at hh
    refine ⟨0,P',hstart,hend,hpc,fun _ ↦ rfl,?_⟩
    intro i
    simp only [Fin.val_zero, Nat.not_lt_zero, if_false]
    induction i using Fin.cases with
    | zero => exact hh
    | succ i =>
      rw [← Fin.succ_castSucc]
      exact (by simpa only [hs0,Nat.not_lt_zero,if_false] using htr i : SingleStep (P i.castSucc) (P i.succ))
  · have hwN : IsWheel N := by
      obtain ⟨_,r,hr,hn,_⟩ := h
      have hh := wheel_map σ.symm.toEmbedding hn
      change IsWheelOfOrder r ((N.mapEquiv σ).mapEquiv σ.symm) at hh
      exact ⟨r,hr,map_cancel N σ ▸ hh⟩
    have hh := wheelStep_map τ h
    rw [hL,hτ] at hh
    refine ⟨s.succ,P',hstart,hend,hpc,fun hn ↦ (hn hwN).elim,?_⟩
    intro i
    induction i using Fin.cases with
    | zero => simpa [P'] using hh
    | succ i =>
      simpa only [Fin.val_succ, Nat.succ_lt_succ_iff, ← Fin.succ_castSucc, P', Fin.cons_succ] using htr i

theorem nested_of_ascent (ascent : HasSplitterAscent) : NestedSplitter := by
  intro α _ M N hb hm hn hs hp
  change ∃ t, 0 < t ∧ Chain N M t
  generalize hsize : M.E.ncard - N.E.ncard = d
  induction d using Nat.strong_induction_on generalizing N with
  | ind d ih =>
    obtain ⟨σ,H,hHM,hH,hstep⟩ := ascent α M N hb hm hn hs hp
    have hlt : N.E.ncard < H.E.ncard := by
      have hσ : (N.mapEquiv σ).E.ncard = N.E.ncard := σ.injective.injOn.ncard_image
      rcases hstep with h | ⟨_,r,_,hw,hw'⟩
      · exact hσ ▸ ncard_lt_ncard (step_strict h).ssubset
      · have := wheel_card hw
        have := wheel_card hw'
        omega
    have hle := ncard_le_ncard hHM.subset
    obtain ⟨t,ht⟩ : ∃ t, Chain H M t := by
      by_cases heq : H = M
      · subst H
        exact ⟨0,0,fun _ ↦ M,⟨Equiv.refl α,map_refl M⟩,rfl,fun _ ↦ hm,fun _ ↦ rfl,Fin.elim0⟩
      have hp' : HasProperCopy M H :=
        ⟨Equiv.refl α,by rw [map_refl]; exact Matroid.isStrictMinor_iff_isMinor_ne.mpr ⟨hHM,heq⟩⟩
      obtain ⟨t,_,ht⟩ := ih (M.E.ncard-H.E.ncard) (by omega) H hH (by omega) hp' rfl
      exact ⟨t,ht⟩
    exact ⟨t+1,Nat.succ_pos t,chain_prepend hn σ hstep ht⟩

section StandardRepresentations

open Submodule
local notation "F" => ZMod 2
variable {X Y X' Y' : Type} [Fintype X] [Fintype Y]

private noncomputable def stdCols (B : Matrix X Y F) : X ⊕ Y → X → F :=
  Sum.elim (fun i ↦ Pi.single i 1) B.col

private theorem exists_model (B : Matrix X Y F) : ∃ M : Matroid (X ⊕ Y), M.E = univ ∧
    ∀ I, M.Indep I ↔ LinearIndepOn F (stdCols B) I := by
  let e := LinearEquiv.funCongrLeft F F (Fintype.equivFin X).symm
  let A : Matrix (Fin (Fintype.card X)) (X ⊕ Y) F := fun i j ↦ e (stdCols B j) i
  obtain ⟨M,⟨hE,hA⟩,_⟩ := exists_column_matroid A univ
  refine ⟨M,hE,fun I ↦ (hA I (hE ▸ subset_univ _)).trans ?_⟩
  exact e.toLinearMap.linearIndepOn_iff_of_injOn e.injective.injOn

private noncomputable def model (B : Matrix X Y F) := (exists_model B).choose

private lemma model_ground (B : Matrix X Y F) : (model B).E = univ := (exists_model B).choose_spec.1

private lemma model_indep (B : Matrix X Y F) (I : Set (X ⊕ Y)) :
    (model B).Indep I ↔ LinearIndepOn F (stdCols B) I := (exists_model B).choose_spec.2 I

private theorem displays_iff (B : Matrix X Y F) (l : X ⊕ Y ↪ α) :
    Displays B l M ↔ M = (model B).mapEmbedding l := by
  constructor
  · rintro ⟨hg,hi⟩
    apply Matroid.ext_indep
    · simp [hg,model_ground]
    intro I hI
    obtain ⟨J,_,rfl⟩ := subset_image_iff.mp (show I ⊆ l '' univ by simpa [hg] using hI)
    rw [hi,Matroid.mapEmbedding,Matroid.map_image_indep_iff (by simp [model_ground]),model_indep]
    rfl
  rintro rfl
  refine ⟨by simp [model_ground],fun I ↦ ?_⟩
  rw [Matroid.mapEmbedding,Matroid.map_image_indep_iff (by simp [model_ground]),model_indep]
  rfl

private def projection {U V : Type} (f : U → V) : (V → F) →ₗ[F] (U → F) :=
  LinearMap.pi fun i ↦ LinearMap.proj (R := F) (φ := fun _ : V ↦ F) (f i)

private theorem unit_indep {V : Type} [Fintype V] : LinearIndependent F (fun i : V ↦ Pi.single i (1 : F)) :=
  (Pi.basisFun F V).linearIndependent

/-- The subspace killed by restriction to a coordinate set is spanned by the
coordinate vectors outside that set. -/
private theorem projection_ker {U V : Type} [Fintype V] (f : U ↪ V) :
    span F ((fun i : V ↦ (Pi.single i 1 : V → F)) '' (range f)ᶜ) =
      LinearMap.ker (projection f) := by
  classical
  apply le_antisymm
  · apply span_le.mpr
    rintro _ ⟨i,hi,rfl⟩
    ext j
    change (Pi.single i 1 : V → F) (f j) = 0
    exact Pi.single_eq_of_ne (fun h ↦ hi ⟨j,h⟩) _
  intro x hx
  have hz (i : U) : x (f i) = 0 := congrFun (show projection f x = 0 from hx) i
  rw [← Finset.univ_sum_single x]
  apply Submodule.sum_mem
  intro i _
  by_cases hi : i ∈ range f
  · obtain ⟨j,rfl⟩ := hi
    simp [hz]
  · have h := (span F ((fun i : V ↦ (Pi.single i 1 : V → F)) '' (range f)ᶜ)).smul_mem
        (x i) (subset_span (mem_image_of_mem _ hi))
    simpa [← Pi.single_smul'] using h

private theorem restricted_cols {U V : Type} (f : U ↪ X) (g : V ↪ Y) (B : Matrix X Y F) (j : U ⊕ V) :
    projection f (stdCols B ((f.sumMap g) j)) = stdCols (B.submatrix f g) j := by
  cases j with
  | inl u =>
    ext i
    change (Pi.single (f u) 1 : X → F) (f i) = (Pi.single u 1 : U → F) i
    simp [Pi.single_apply,f.injective.eq_iff]
  | inr v => rfl

/-- Removing standard rows by contraction and columns by deletion represents
the indicated submatrix on the surviving labels. -/
private theorem model_submatrix [Fintype X'] [Fintype Y'] (f : X' ↪ X) (g : Y' ↪ Y) (B : Matrix X Y F) :
    ((model (B.submatrix f g)).mapEmbedding (f.sumMap g)).IsMinor (model B) := by
  classical
  let l := f.sumMap g
  let C : Set (X ⊕ Y) := Sum.inl '' (range f)ᶜ
  let D : Set (X ⊕ Y) := (range l)ᶜ
  let P := model B
  have hc : P.Indep C := by
    rw [model_indep]
    exact (unit_indep.linearIndepOn _).image_of_comp Sum.inl (stdCols B)
  have hK : span F (stdCols B '' C) = LinearMap.ker (projection f) := by
    rw [show stdCols B '' C = (fun i : X ↦ (Pi.single i 1 : X → F)) '' (range f)ᶜ by
      rw [show C = Sum.inl '' (range f)ᶜ from rfl,image_image]; rfl]
    exact projection_ker f
  have hg : range l ⊆ (P.contract C).E := by
    rintro _ ⟨i,rfl⟩
    refine ⟨(model_ground B) ▸ trivial,?_⟩
    rintro ⟨j,hj,h⟩
    cases i with
    | inl i => exact hj ⟨i,(Sum.inl.inj h).symm⟩
    | inr i => cases h
  refine ⟨C,D,Matroid.ext_indep ?_ ?_⟩
  · change l '' (model (B.submatrix f g)).E = (P.contract C).E \ (range l)ᶜ
    rw [model_ground,image_univ,Set.sdiff_compl,inter_eq_right.mpr hg]
  intro I hI
  obtain ⟨J,hJ,rfl⟩ := subset_image_iff.mp hI
  have hJl : l '' J ⊆ range l := image_subset_range ..
  have hd : Disjoint (l '' J) D := disjoint_left.mpr fun _ hi h ↦ h (hJl hi)
  have hC : Disjoint C (l '' J) := (subset_sdiff.mp (hJl.trans hg)).2.symm
  rw [Matroid.mapEmbedding,Matroid.map_image_indep_iff hJ,Matroid.delete_indep_iff,and_iff_left hd,
    hc.isBasis_self.contract_indep_iff, and_iff_left hC, model_indep, model_indep,union_comm]
  have hci := (model_indep B C).mp hc
  rw [← hci.quotient_iff_union hC]
  let K := span F (stdCols B '' C)
  let u := K.liftQ (projection f) hK.le
  have hu : Function.Injective u := LinearMap.ker_eq_bot.mp (K.ker_liftQ_eq_bot' _ hK)
  rw [← u.linearIndepOn_iff_of_injOn hu.injOn]
  have eq : (u ∘ K.mkQ ∘ stdCols B) ∘ l = stdCols (B.submatrix f g) := funext (restricted_cols f g B)
  rw [← eq]
  exact ⟨fun h ↦ h.image_of_comp l _, fun h ↦ h.comp_of_image l.injective.injOn⟩

private theorem admits_submatrix [Fintype X'] [Fintype Y'] {C : Set (Matroid α)} (hC : ClosedBinaryClass C)
    (f : X' ↪ X) (g : Y' ↪ Y) {B : Matrix X Y F} (h : AdmitsDisplay C B) :
    AdmitsDisplay C (B.submatrix f g) := by
  obtain ⟨M,hm,l,hl⟩ := h
  obtain rfl := (displays_iff B l).mp hl
  let l' := (f.sumMap g).trans l
  refine ⟨(model (B.submatrix f g)).mapEmbedding l',?_,l',(displays_iff _ _).mpr rfl⟩
  have hs := minor_map l (model_submatrix f g B)
  rw [map_comp] at hs
  exact (hC _ hm).2.1 _ hs

/-- Labelled shore of a cut in standard coordinates. -/
private def coordShore {I J : Type} (a : I → X) (c : J → Y) : Set (X ⊕ Y) :=
  (Sum.inl '' range a) ∪ (Sum.inr '' range c)

private theorem coordShore_compl {I J K L : Type} {a : I → X} {b : K → X}
    {c : J → Y} {d : L → Y} (hab : range b = (range a)ᶜ) (hcd : range d = (range c)ᶜ) :
    (coordShore a c)ᶜ = coordShore b d := by
  ext (x | y) <;> simp [coordShore,hab,hcd]

private lemma model_rank_shore {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
    (B : Matrix X Y F) (a : I ↪ X) (b : K ↪ X) (c : J → Y) (hab : range b = (range a)ᶜ) :
    rank (model B) (coordShore a c) = (B.submatrix b c).rank + Fintype.card I := by
  classical
  let p := projection b
  let U := span F (B.col '' range c)
  have hker : span F ((fun i : X ↦ (Pi.single i 1 : X → F)) '' range a) = LinearMap.ker p := by
    rw [← projection_ker b,hab,compl_compl]
  have hk : Module.finrank F (LinearMap.ker p) = Fintype.card I := by
    rw [← hker, ← image_univ, image_image]
    have hi := (unit_indep (V := X)).comp a a.injective
    rw [image_univ]
    exact finrank_span_eq_card hi
  have hm : U.map p = span F (range (B.submatrix b c).col) := by
    rw [show U = span F (B.col '' range c) from rfl, Submodule.map_span, ← range_comp, ← range_comp]
    rfl
  have hv : span F (stdCols B '' coordShore a c) = U ⊔ LinearMap.ker p := by
    rw [coordShore,image_union,Submodule.span_union,image_image,image_image,sup_comm,← hker]
    rfl
  rw [rank_vectors (fun I _ ↦ model_indep B I) (by simp [model_ground]),hv,
    dim_sup_ker,hk,hm,Matrix.rank_eq_finrank_span_cols]

private lemma model_rank_full (B : Matrix X Y F) : rank (model B) (model B).E = Fintype.card X := by
  rw [rank_vectors (fun I _ ↦ model_indep B I) Subset.rfl,model_ground,image_univ]
  have ht : span F (range (stdCols B)) = ⊤ := by
    apply top_unique
    rw [← (Pi.basisFun F X).span_eq]
    apply Submodule.span_mono
    rintro _ ⟨i,rfl⟩
    exact ⟨Sum.inl i,by simp [stdCols,Pi.basisFun_apply]⟩
  rw [ht,finrank_top,Module.finrank_pi]

private theorem model_connectivity {I J K L : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype L]
    (B : Matrix X Y F) (a : I ↪ X) (b : K ↪ X) (c : J ↪ Y) (d : L ↪ Y)
    (hab : range b = (range a)ᶜ) (hcd : range d = (range c)ᶜ) :
    connectivity (model B) (coordShore a c) = (B.submatrix b c).rank + (B.submatrix a d).rank := by
  have hca : range a = (range b)ᶜ := by rw [hab,compl_compl]
  have hc : Fintype.card I + Fintype.card K = Fintype.card X := by
    have he := ncard_add_ncard_compl (range a)
    rw [← hab,Set.ncard_range_of_injective a.injective,Set.ncard_range_of_injective b.injective] at he
    simpa [Nat.card_eq_fintype_card] using he
  unfold connectivity
  rw [model_rank_full,model_rank_shore B a b c hab,model_ground,← compl_eq_univ_sdiff,
    coordShore_compl hab hcd, model_rank_shore B b a d hca]
  omega

private theorem display_cut_rank {I J K L : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype L]
    (B : Matrix X Y F) (l : X ⊕ Y ↪ α) (h : Displays B l M)
    (a : I ↪ X) (b : K ↪ X) (c : J ↪ Y) (d : L ↪ Y)
    (hab : range b = (range a)ᶜ) (hcd : range d = (range c)ᶜ) :
    connectivity M (l '' coordShore a c) = (B.submatrix b c).rank + (B.submatrix a d).rank := by
  obtain rfl := (displays_iff B l).mp h
  rw [← model_connectivity B a b c d hab hcd]
  have hX : coordShore a c ⊆ (model B).E := by simp [model_ground]
  have hr {V : Set (X ⊕ Y)} (hV : V ⊆ (model B).E) :
      rank ((model B).mapEmbedding l) (l '' V) = rank (model B) V :=
    congrArg ENat.toNat ((model B).eRk_map l.injective.injOn hV)
  simp only [connectivity,Matroid.mapEmbedding_ground_eq,← image_sdiff l.injective,
    hr hX,hr sdiff_subset,hr Subset.rfl]

private lemma firstShore_image {A B C D : Type} (l : (A ⊕ B) ⊕ (C ⊕ D) ↪ α) :
    firstShore l = l '' coordShore (@Sum.inl A B) (@Sum.inl C D) := by
  rw [coordShore,image_union,← range_comp,← range_comp,← range_comp,← range_comp]
  rfl

theorem connectivity_firstShore {A B C D : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D]
    (U : Matrix A C F) (V : Matrix B C F) (W : Matrix B D F)
    (l : (A ⊕ B) ⊕ (C ⊕ D) ↪ α) (h : Displays (Matrix.fromBlocks U 0 V W) l M) :
    connectivity M (firstShore l) = V.rank := by
  rw [firstShore_image]
  let a : A ↪ A ⊕ B := Function.Embedding.inl
  let b : B ↪ A ⊕ B := Function.Embedding.inr
  let c : C ↪ C ⊕ D := Function.Embedding.inl
  let d : D ↪ C ⊕ D := Function.Embedding.inr
  have hh := display_cut_rank _ l h a b c d
    (by ext (x | y) <;> simp [a,b]) (by ext (x | y) <;> simp [c,d])
  change connectivity M _ = V.rank + (0 : Matrix A D F).rank at hh
  change connectivity M (l '' coordShore a c) = V.rank
  simpa only [Matrix.rank_zero,add_zero] using hh

private lemma entries_of_model (B : Matrix X Y F) (i : X) (j : Y) :
    (model B).Indep (insert (Sum.inr j) (Sum.inl '' ({i} : Set X)ᶜ)) ↔ B i j ≠ 0 := by
  classical
  rw [model_indep,linearIndepOn_insert (by simp)]
  have hi : LinearIndepOn F (stdCols B) (Sum.inl '' ({i} : Set X)ᶜ) :=
    (unit_indep.linearIndepOn _).image_of_comp Sum.inl (stdCols B)
  rw [and_iff_right hi,image_image]
  change _ ∉ Pi.spanSubset F ({i} : Set X)ᶜ ↔ _
  simp [Pi.mem_spanSubset_iff,stdCols,Matrix.col]
  rfl

/-- A labelled standard binary representation is determined entry by entry by
exchanging one basis element for one nonbasis element. -/
private theorem displays_unique {B B' : Matrix X Y F} {l : X ⊕ Y ↪ α}
    (h : Displays B l M) (h' : Displays B' l M) : B = B' := by
  ext i j
  let I := insert (Sum.inr j) (Sum.inl '' ({i} : Set X)ᶜ)
  have hh : B i j ≠ 0 ↔ B' i j ≠ 0 := (entries_of_model B i j).symm.trans <|
    (model_indep B I).trans <| (h.2 I).symm.trans <| (h'.2 I).trans <|
    (model_indep B' I).symm.trans (entries_of_model B' i j)
  exact (by decide : ∀ a b : F, (a ≠ 0 ↔ b ≠ 0) → a = b) _ _ hh

private noncomputable def subsetEmb {T : Type} (S : Set T) : S ↪ T := ⟨Subtype.val,Subtype.val_injective⟩

private lemma subsetEmb_range {T : Type} (S : Set T) : range (subsetEmb S) = S :=
  Subtype.range_coe

private def bothShores (R : Set X) (C : Set Y) : Set (X ⊕ Y) := (Sum.inl '' R) ∪ (Sum.inr '' C)

private lemma bothShores_compl (R : Set X) (C : Set Y) : (bothShores R C)ᶜ = bothShores Rᶜ Cᶜ := by
  ext (x | y) <;> simp [bothShores]

private lemma model_rank_sets (B : Matrix X Y F) (R : Set X) (C : Set Y) :
    rank (model B) (bothShores R C) =
      (B.submatrix (subsetEmb Rᶜ) (subsetEmb C)).rank + R.ncard := by
  classical
  have h := model_rank_shore B (subsetEmb R) (subsetEmb Rᶜ) (subsetEmb C) (by simp [subsetEmb_range])
  simpa only [bothShores,coordShore,subsetEmb_range,show Fintype.card R = R.ncard by
    rw [Fintype.card_eq_nat_card,Nat.card_coe_set_eq]] using h

private lemma sumswap_shores (R : Set X) (C : Set Y) :
    (Equiv.sumComm X Y) '' bothShores R C = bothShores C R := by
  ext (i | j) <;> simp [bothShores,Equiv.image_eq_preimage_symm]

/-- Transposing the nonbasis block displays the dual, with row and column
labels interchanged. This follows by computing both complementary ranks. -/
private theorem dual_model (B : Matrix X Y F) :
    (model B).dual = (model B.transpose).mapEquiv (Equiv.sumComm Y X) := by
  classical
  apply Matroid.ext_indep
  · rw [Matroid.dual_ground,Matroid.mapEquiv_ground_eq,model_ground,model_ground,image_univ,
      (Equiv.sumComm Y X).surjective.range_eq]
  intro I _
  let R := Sum.inl ⁻¹' I
  let C := Sum.inr ⁻¹' I
  have hI : I = bothShores R C := by ext (i | j) <;> simp [bothShores,R,C]
  have hcard : (bothShores R C).ncard = R.ncard + C.ncard := by
    rw [bothShores,ncard_union_eq (by simp [Set.disjoint_left]),Sum.inl_injective.injOn.ncard_image,
      Sum.inr_injective.injOn.ncard_image]
  have h := rank_dual (model B) (X := bothShores R C) (by simp [model_ground])
  have hcomp := model_rank_shore B (subsetEmb Rᶜ) (subsetEmb R) (subsetEmb Cᶜ)
    (by simp [subsetEmb_range])
  simp only [coordShore,subsetEmb_range,show Fintype.card ↥(Rᶜ : Set X) = Rᶜ.ncard by
    rw [Fintype.card_eq_nat_card,Nat.card_coe_set_eq]] at hcomp
  change rank (model B) (bothShores Rᶜ Cᶜ) = _ at hcomp
  rw [model_rank_full,model_ground,← compl_eq_univ_sdiff,bothShores_compl,hcomp,hcard] at h
  rw [hI,Matroid.mapEquiv_indep_iff,show (Equiv.sumComm Y X).symm = Equiv.sumComm X Y from rfl,
    sumswap_shores,indep_iff_rank,indep_iff_rank,model_rank_sets]
  have hcard' : (bothShores C R).ncard = C.ncard + R.ncard := by
    rw [bothShores,ncard_union_eq (by simp [Set.disjoint_left]),Sum.inl_injective.injOn.ncard_image,
      Sum.inr_injective.injOn.ncard_image]
  rw [hcard,hcard']
  rw [show B.transpose.submatrix (subsetEmb Cᶜ) (subsetEmb R) =
    (B.submatrix (subsetEmb R) (subsetEmb Cᶜ)).transpose from rfl, Matrix.rank_transpose]
  have := ncard_add_ncard_compl R
  rw [Nat.card_eq_fintype_card] at this
  omega

private theorem display_dual {B : Matrix X Y F} {l : X ⊕ Y ↪ α} (h : Displays B l M) :
    Displays B.transpose ((Equiv.sumComm Y X).toEmbedding.trans l) M.dual := by
  obtain rfl := (displays_iff B l).mp h
  apply (displays_iff _ _).mpr
  rw [show ((model B).mapEmbedding l).dual = (model B).dual.mapEmbedding l from Matroid.map_dual,
    dual_model]
  exact map_comp .. 

private def rowLabel (l : X ⊕ Y ↪ α) : X ↪ α := Function.Embedding.inl.trans l
private def colLabel (l : X ⊕ Y ↪ α) : Y ↪ α := Function.Embedding.inr.trans l

private lemma display_base {B : Matrix X Y F} {l : X ⊕ Y ↪ α} (h : Displays B l M) :
    M.IsBase (range (rowLabel l)) := by
  obtain rfl := (displays_iff B l).mp h
  suffices hh : (model B).IsBase (range (Sum.inl : X → X ⊕ Y)) by
    change ((model B).mapEmbedding l).IsBase (range (l ∘ Sum.inl))
    simpa only [← range_comp] using hh.mapEmbedding l
  have hi : (model B).Indep (range (Sum.inl : X → X ⊕ Y)) :=
    (model_indep ..).mpr ((linearIndepOn_range_iff Sum.inl_injective _).mpr unit_indep)
  apply hi.isBase_of_eRk_ge (toFinite _)
  rw [← Matroid.eRk_ground, ← cast_rank, ← cast_rank, model_rank_full,indep_iff_rank.mp hi]
  simp [ncard_range_of_injective Sum.inl_injective,Nat.card_eq_fintype_card]

/-- A choice of labelled basis gives standard coordinates for a binary representation. -/
private theorem display_of_base {l : X ⊕ Y ↪ α} (hg : M.E = range l)
    (hb : Binary M) (hB : M.IsBase (range (rowLabel l))) :
    ∃ A : Matrix X Y F, Displays A l M := by
  classical
  obtain ⟨n,P,hP⟩ := hb
  let b := P.col ∘ rowLabel l
  have hi := (hP _ hB.subset_ground).mp hB.indep
  have hli : LinearIndependent F b := (linearIndepOn_range_iff (rowLabel l).injective P.col).mp hi
  let V := span F (range b)
  have hspan (j : X ⊕ Y) : P.col (l j) ∈ V := by
    change P.col (l j) ∈ span F (range (P.col ∘ rowLabel l))
    rw [range_comp]
    apply hi.mem_span_iff.mpr
    exact fun h ↦ hB.mem_of_insert_indep ((hP _ (insert_subset (hg ▸ mem_range_self j) hB.subset_ground)).mpr h)
  let v (j : X ⊕ Y) : V := ⟨P.col (l j),hspan j⟩
  let t := (Module.Basis.span hli).equivFun
  let A : Matrix X Y F := fun i j ↦ t (v (.inr j)) i
  have hv : stdCols A = t.toLinearMap ∘ v := by
    funext j
    cases j with
    | inr j => rfl
    | inl i =>
      have hi' : v (.inl i) = Module.Basis.span hli i := Subtype.ext (Module.Basis.coe_span_apply hli i).symm
      change Pi.single i 1 = t (v _)
      rw [hi']
      ext k
      simp [t,Pi.single_apply,Finsupp.single_apply,eq_comm]
  refine ⟨A,hg,fun I ↦ ?_⟩
  change M.Indep (l '' I) ↔ LinearIndepOn F (stdCols A) I
  rw [hP _ (hg ▸ image_subset_range ..),hv,t.toLinearMap.linearIndepOn_iff_of_injOn t.injective.injOn,
    ← V.subtype.linearIndepOn_iff_of_injOn Subtype.val_injective.injOn]
  exact ⟨fun h ↦ h.comp_of_image l.injective.injOn,fun h ↦ h.image_of_comp l _⟩

private def basisLabels (M : Matroid α) (R : Set α) : R ⊕ ↥(M.E \ R) ↪ α where
  toFun := Sum.elim Subtype.val Subtype.val
  inj' := by
    rintro (a | a) (b | b) h
    · exact congrArg Sum.inl (Subtype.ext h)
    · change (a : α) = b at h
      exact (b.2.2 (h ▸ a.2)).elim
    · change (a : α) = b at h
      exact (a.2.2 (h.symm ▸ b.2)).elim
    · exact congrArg Sum.inr (Subtype.ext h)

private theorem basisLabels_range {R : Set α} (hR : R ⊆ M.E) :
    range (basisLabels M R) = M.E := by
  ext x
  constructor
  · rintro ⟨i,rfl⟩
    cases i with
    | inl i => exact hR i.2
    | inr i => exact i.2.1
  intro hx
  by_cases h : x ∈ R
  · exact ⟨Sum.inl ⟨x,h⟩,rfl⟩
  · exact ⟨Sum.inr ⟨x,hx,h⟩,rfl⟩

private theorem basisLabels_rows (R : Set α) (M : Matroid α) :
    range (rowLabel (basisLabels M R)) = R := Subtype.range_coe

/-- A standard display of the host simultaneously displaying the specified labelled
minor as a submatrix. The embeddings remember the original basis and nonbasis labels. -/
private structure LargerDisplay (B : Matrix X Y F) (l : X ⊕ Y ↪ α) (M : Matroid α) where
  rows : Type
  cols : Type
  matrix : Matrix rows cols F
  label : rows ⊕ cols ↪ α
  f : X ↪ rows
  g : Y ↪ cols
  displays : Displays matrix label M
  block_eq : matrix.submatrix f g = B
  labels_eq : (f.sumMap g).trans label = l

private def LargerDisplay.trans {B : Matrix X Y F} {l : X ⊕ Y ↪ α}
    (u : LargerDisplay B l N) (w : LargerDisplay u.matrix u.label M) : LargerDisplay B l M where
  rows := w.rows
  cols := w.cols
  matrix := w.matrix
  label := w.label
  f := u.f.trans w.f
  g := u.g.trans w.g
  displays := w.displays
  block_eq := by
    change (w.matrix.submatrix w.f w.g).submatrix u.f u.g = B
    rw [w.block_eq,u.block_eq]
  labels_eq := by
    ext (i | j)
    · exact (DFunLike.congr_fun w.labels_eq (.inl (u.f i))).trans (DFunLike.congr_fun u.labels_eq (.inl i))
    · exact (DFunLike.congr_fun w.labels_eq (.inr (u.g j))).trans (DFunLike.congr_fun u.labels_eq (.inr j))

/-- Restricting a family of vectors supported on the retained coordinates
preserves every linear independence relation among them. -/
private theorem restrict_supported {Z T : Type} [Finite Z] (f : X ↪ Z) (v : T → Z → F)
    (hs : ∀ j, v j ∈ Pi.spanSubset F (range f)) (I : Set T) :
    LinearIndepOn F ((projection f) ∘ v) I ↔ LinearIndepOn F v I := by
  apply (projection f).linearIndepOn_iff_of_injOn
  have hsub : span F (v '' I) ≤ Pi.spanSubset F (range f) :=
    span_le.mpr (by rintro _ ⟨j,_,rfl⟩; exact hs j)
  intro x hx y hy hxy
  ext k
  by_cases hk : k ∈ range f
  · obtain ⟨i,rfl⟩ := hk
    exact congrFun hxy i
  · rw [Pi.mem_spanSubset_iff.mp (hsub hx) k hk, Pi.mem_spanSubset_iff.mp (hsub hy) k hk]

private theorem larger_of_delete {B : Matrix X Y F} {l : X ⊕ Y ↪ α} {D : Set α}
    (hb : Binary M) (h : Displays B l (M.delete D)) : Nonempty (LargerDisplay B l M) := by
  classical
  let R := range (rowLabel l)
  have hbase := display_base h
  have hR : M.IsBasis R (M.E \ D) := Matroid.delete_isBase_iff.mp hbase
  obtain ⟨K,hK,hRK⟩ := hR.exists_isBase
  let L := basisLabels M K
  obtain ⟨A,hA⟩ := display_of_base (l := L) (basisLabels_range hK.subset_ground).symm hb
    (by rwa [basisLabels_rows])
  have memE (j : X ⊕ Y) : l j ∈ M.E \ D := by
    change l j ∈ (M.delete D).E
    rw [h.1]
    exact mem_range_self j
  let f : X ↪ K := ⟨fun i ↦ ⟨rowLabel l i,(hRK ▸ mem_range_self i : rowLabel l i ∈ K ∩ (M.E \ D)).1⟩,
    fun _ _ eq ↦ (rowLabel l).injective (congrArg Subtype.val eq)⟩
  have outside (j : Y) : colLabel l j ∉ K := by
    intro hj
    have hh : colLabel l j ∈ R := hRK.symm ▸ ⟨hj,memE (.inr j)⟩
    obtain ⟨i,hi⟩ := hh
    exact Sum.inl_ne_inr (l.injective hi)
  let g : Y ↪ ↥(M.E \ K) := ⟨fun j ↦ ⟨colLabel l j,(memE (.inr j)).1,outside j⟩,
    fun _ _ eq ↦ (colLabel l).injective (congrArg Subtype.val eq)⟩
  let u := f.sumMap g
  have hlabel : u.trans L = l := by ext (i | j) <;> rfl
  let v := stdCols A ∘ u
  have hi (I : Set (X ⊕ Y)) : (M.delete D).Indep (l '' I) ↔ LinearIndepOn F v I := by
    have hd : Disjoint (l '' I) D := disjoint_left.mpr (by rintro _ ⟨i,_,rfl⟩; exact (memE i).2)
    rw [Matroid.delete_indep_iff,and_iff_left hd,← hlabel]
    change M.Indep ((fun x ↦ L (u x)) '' I) ↔ _
    rw [← image_image L u I,hA.2]
    exact ⟨fun hv ↦ hv.comp_of_image u.injective.injOn,fun hv ↦ hv.image_of_comp u _⟩
  let T : Set (X ⊕ Y) := range Sum.inl
  have him : l '' T = R := by rw [← range_comp]; rfl
  have hiv : LinearIndepOn F v T := (hi T).mp (him ▸ hbase.indep)
  have hspan : span F (v '' T) = Pi.spanSubset F (range f) := by
    change span F (v '' range Sum.inl) = span F ((Pi.basisFun F K) '' range f)
    rw [← range_comp,← range_comp]
    congr 2
  have hs (j : X ⊕ Y) : v j ∈ Pi.spanSubset F (range f) := by
    rw [← hspan]
    apply hiv.mem_span_iff.mpr
    intro hins
    have hins' := (hi _).mpr hins
    rw [Set.image_insert_eq,him] at hins'
    obtain ⟨i,hei⟩ := hbase.mem_of_insert_indep hins'
    exact ⟨i,l.injective hei⟩
  refine ⟨⟨_,_,A,L,f,g,hA,?_,hlabel⟩⟩
  apply displays_unique (l := l) (M := M.delete D) _ h
  refine ⟨h.1,fun I ↦ (hi I).trans ?_⟩
  change LinearIndepOn F v I ↔ LinearIndepOn F (stdCols (A.submatrix f g)) I
  rw [← funext (restricted_cols f g A)]
  exact (restrict_supported f v hs I).symm

private lemma finite_display_rows {U V : Type} (l : U ⊕ V ↪ α) : Finite U :=
  Finite.of_injective (rowLabel l) (rowLabel l).injective

private lemma finite_display_cols {U V : Type} (l : U ⊕ V ↪ α) : Finite V :=
  Finite.of_injective (colLabel l) (colLabel l).injective

private theorem larger_of_contract {B : Matrix X Y F} {l : X ⊕ Y ↪ α} {C : Set α}
    (hb : Binary M) (h : Displays B l (M.contract C)) : Nonempty (LargerDisplay B l M) := by
  have hd := display_dual h
  rw [Matroid.dual_contract] at hd
  obtain ⟨w⟩ := larger_of_delete (binary_dual hb) hd
  have := finite_display_rows w.label
  have := finite_display_cols w.label
  letI := Fintype.ofFinite w.rows
  letI := Fintype.ofFinite w.cols
  have hw := display_dual w.displays
  rw [Matroid.dual_dual] at hw
  refine ⟨⟨w.cols,w.rows,w.matrix.transpose,_,w.g,w.f,hw,?_,?_⟩⟩
  · exact congrArg Matrix.transpose w.block_eq
  ext (i | j)
  · exact DFunLike.congr_fun w.labels_eq (.inr i)
  · exact DFunLike.congr_fun w.labels_eq (.inl j)

/-- Every particular labelled display of a minor can be extended to a
standard representation of its binary host (Truemper 3.3.12). -/
private theorem larger_of_minor {B : Matrix X Y F} {l : X ⊕ Y ↪ α}
    (hb : Binary M) (hm : N.IsMinor M) (h : Displays B l N) : Nonempty (LargerDisplay B l M) := by
  obtain ⟨C,D,rfl⟩ := hm
  have hbc := binary_minor hb (N := M.contract C) ⟨C,∅,by simp⟩
  obtain ⟨u⟩ := larger_of_delete hbc h
  have := finite_display_rows u.label
  have := finite_display_cols u.label
  letI := Fintype.ofFinite u.rows
  letI := Fintype.ofFinite u.cols
  obtain ⟨w⟩ := larger_of_contract hb u.displays
  exact ⟨u.trans w⟩

end StandardRepresentations

section BlockRank

open Matrix Submodule Module
local notation "F" => ZMod 2
variable {X Y R T : Type}

private theorem predicts (D : Matrix X Y F) {h : X → F} (hh : h ∈ span F (range D.col)) :
    ∃ ℓ : (Y → F) →ₗ[F] F, ∀ i, ℓ (D.row i) = h i := by
  induction hh using Submodule.span_induction with
  | mem u hu =>
    obtain ⟨j,rfl⟩ := hu
    exact ⟨LinearMap.proj j,fun _ ↦ rfl⟩
  | zero => exact ⟨0,fun _ ↦ rfl⟩
  | add u v _ _ hu hv =>
    obtain ⟨f,hf⟩ := hu
    obtain ⟨g,hg⟩ := hv
    exact ⟨f+g,fun i ↦ by simp [hf,hg]⟩
  | smul c v _ hv =>
    obtain ⟨f,hf⟩ := hv
    exact ⟨c • f,fun i ↦ by simp [hf]⟩

private noncomputable def predictor (D : Matrix X Y F) (h : X → F) : (Y → F) →ₗ[F] F :=
  if hh : h ∈ span F (range D.col) then (predicts D hh).choose else 0

private theorem predictor_row (D : Matrix X Y F) {h : X → F} (hh : h ∈ span F (range D.col))
    (i : X) : predictor D h (D.row i) = h i := by
  simp only [predictor,dif_pos hh]
  exact (predicts D hh).choose_spec i

/-- After appending columns already spanned by the old columns, every row-space
element has a uniquely determined value in each new coordinate. -/
private lemma rowspace_append (D : Matrix X Y F) (H : Matrix X T F)
    (hH : ∀ j, H.col j ∈ span F (range D.col)) (e : Y → F) (v : T → F) :
    Sum.elim e v ∈ span F (range (fromCols D H).row) ↔
      e ∈ span F (range D.row) ∧ ∀ j, v j = predictor D (H.col j) e := by
  let t : (Y → F) →ₗ[F] (Y ⊕ T → F) := LinearMap.pi (Sum.elim (fun j ↦ LinearMap.proj j)
    (fun j ↦ predictor D (H.col j)))
  have eq : (fromCols D H).row = t ∘ D.row := by
    funext i j
    cases j with
    | inl j => rfl
    | inr j => exact (predictor_row D (hH j) i).symm
  rw [eq,range_comp,Submodule.span_image]
  constructor
  · rintro ⟨z,hz,he⟩
    have hze : z = e := funext fun j ↦ congrFun he (.inl j)
    subst z
    exact ⟨hz,fun j ↦ (congrFun he (.inr j)).symm⟩
  rintro ⟨he,hv⟩
  refine ⟨e,he,?_⟩
  ext (j | j)
  · rfl
  · exact (hv j).symm

private lemma rank_fromRows_eq_iff [Fintype Y] [Finite X] [Finite R] (D : Matrix X Y F)
    (E : Matrix R Y F) : (fromRows D E).rank = D.rank ↔ ∀ i, E.row i ∈ span F (range D.row) := by
  classical
  have he : range (fromRows D E).row = range D.row ∪ range E.row := by
    ext v
    constructor
    · rintro ⟨i,rfl⟩
      cases i with
      | inl i => exact Or.inl ⟨i,rfl⟩
      | inr i => exact Or.inr ⟨i,rfl⟩
    · rintro (⟨i,rfl⟩ | ⟨i,rfl⟩)
      · exact ⟨.inl i,rfl⟩
      · exact ⟨.inr i,rfl⟩
  rw [Matrix.rank_eq_finrank_span_row,Matrix.rank_eq_finrank_span_row,he,span_union]
  constructor
  · intro hh
    have hs := Submodule.eq_of_le_of_finrank_eq (S₁ := span F (range D.row))
      (S₂ := span F (range D.row) ⊔ span F (range E.row)) le_sup_left hh.symm
    exact fun i ↦ (sup_eq_left.mp hs.symm) (subset_span (mem_range_self i))
  intro hh
  rw [sup_eq_left.mpr (span_le.mpr (by rintro _ ⟨i,rfl⟩; exact hh i))]

private lemma rank_fromCols_eq_iff [Fintype X] [Fintype Y] [Fintype T] (D : Matrix X Y F)
    (H : Matrix X T F) : (fromCols D H).rank = D.rank ↔ ∀ j, H.col j ∈ span F (range D.col) := by
  have h := rank_fromRows_eq_iff D.transpose H.transpose
  rw [show fromRows D.transpose H.transpose = (fromCols D H).transpose from by
    ext (i | i) j <;> rfl, Matrix.rank_transpose,Matrix.rank_transpose] at h
  exact h

/-- Equality with the rank of the old corner in a bordered matrix. -/
private theorem block_rank_eq [Fintype X] [Fintype Y] [Fintype R] [Fintype T]
    (D : Matrix X Y F) (H : Matrix X T F) (E : Matrix R Y F) (A : Matrix R T F) :
    (fromBlocks D H E A).rank = D.rank ↔
      (∀ j, H.col j ∈ span F (range D.col)) ∧ (∀ i, E.row i ∈ span F (range D.row)) ∧
      ∀ i j, A i j = predictor D (H.col j) (E.row i) := by
  let U := fromCols D H
  let V := fromCols E A
  have he : fromBlocks D H E A = fromRows U V := by ext (i | i) (j | j) <;> rfl
  have h₁ : D.rank ≤ U.rank := U.rank_submatrix_le id Sum.inl
  have h₂ : U.rank ≤ (fromRows U V).rank := (fromRows U V).rank_submatrix_le Sum.inl id
  rw [he]
  constructor
  · intro eq
    have hH := (rank_fromCols_eq_iff D H).mp (show U.rank = D.rank by omega)
    have hV := (rank_fromRows_eq_iff U V).mp (show (fromRows U V).rank = U.rank by omega)
    have hrow (i : R) := (rowspace_append D H hH (E.row i) (A.row i)).mp
      (show Sum.elim (E.row i) (A.row i) ∈ span F (range U.row) from hV i)
    exact ⟨hH,fun i ↦ (hrow i).1,fun i ↦ (hrow i).2⟩
  rintro ⟨hH,hE,hA⟩
  exact ((rank_fromRows_eq_iff U V).mpr (fun i ↦
    (rowspace_append D H hH (E.row i) (A.row i)).mpr ⟨hE i,hA i⟩)).trans
    ((rank_fromCols_eq_iff D H).mpr hH)

end BlockRank

section Borders

open Matrix Submodule
local notation "F" => ZMod 2
variable {X₁ X₂ Y₁ Y₂ R T : Type}

private structure Border (X₁ X₂ Y₁ Y₂ R T : Type) where
  e : Matrix R Y₁ F
  f : Matrix R Y₂ F
  g : Matrix X₁ T F
  h : Matrix X₂ T F
  a : Matrix R T F

private def Border.full (b : Border X₁ X₂ Y₁ Y₂ R T) (A : Matrix X₁ Y₁ F) (D : Matrix X₂ Y₁ F)
    (B : Matrix X₂ Y₂ F) : Matrix ((X₁ ⊕ X₂) ⊕ R) ((Y₁ ⊕ Y₂) ⊕ T) F :=
  fromBlocks (fromBlocks A 0 D B) (fromRows b.g b.h) (fromCols b.e b.f) b.a

private abbrev hostLabels (X₁ X₂ Y₁ Y₂ R T : Type) :=
  ((X₁ ⊕ X₂) ⊕ R) ⊕ ((Y₁ ⊕ Y₂) ⊕ T)

private def oldLabels (R T : Type) :
    (X₁ ⊕ X₂) ⊕ (Y₁ ⊕ Y₂) ↪ hostLabels X₁ X₂ Y₁ Y₂ R T :=
  Function.Embedding.inl.sumMap Function.Embedding.inl

private noncomputable def splitEmbedding {I K : Type} (f : I ↪ K) : I ⊕ ↥(range f)ᶜ ≃ K :=
  ((Equiv.ofInjective f f.injective).sumCongr (Equiv.refl _)).trans (Equiv.Set.sumCompl _)

private theorem displays_reindex {X Y I J : Type} [Fintype X] [Fintype Y] [Fintype I] [Fintype J]
    (f : I ≃ X) (g : J ≃ Y) {K : Matrix X Y F} {l : X ⊕ Y ↪ α} (h : Displays K l M) :
    Displays (K.submatrix f g) ((f.toEmbedding.sumMap g.toEmbedding).trans l) M := by
  let u := f.toEmbedding.sumMap g.toEmbedding
  have hr : range u = univ := by
    apply Function.Surjective.range_eq
    rintro (x | y)
    · exact ⟨.inl (f.symm x),congrArg Sum.inl (f.apply_symm_apply x)⟩
    · exact ⟨.inr (g.symm y),congrArg Sum.inr (g.apply_symm_apply y)⟩
  refine ⟨?_,fun I ↦ ?_⟩
  · change M.E = range (l ∘ u)
    rw [range_comp,hr,image_univ,h.1]
  change M.Indep ((fun x ↦ l (u x)) '' I) ↔ _
  rw [← image_image l u I,h.2]
  have hc : (projection f ∘ stdCols K ∘ u) = stdCols (K.submatrix f g) := funext (restricted_cols f.toEmbedding g.toEmbedding K)
  change LinearIndepOn F (stdCols K) (u '' I) ↔ LinearIndepOn F (stdCols _) I
  rw [← hc,(projection f).linearIndepOn_iff_of_injOn (show Function.Injective (projection f) from
    fun x y eq ↦ funext fun j ↦ (f.apply_symm_apply j) ▸ congrFun eq (f.symm j)).injOn]
  exact ⟨fun h ↦ h.comp_of_image u.injective.injOn,fun h ↦ h.image_of_comp u _⟩

private theorem border_of_minor [Fintype X₁] [Fintype X₂] [Fintype Y₁] [Fintype Y₂]
    {A : Matrix X₁ Y₁ F} {D : Matrix X₂ Y₁ F} {B : Matrix X₂ Y₂ F}
    {l : (X₁ ⊕ X₂) ⊕ (Y₁ ⊕ Y₂) ↪ α}
    (hb : Binary M) (hm : N.IsMinor M) (hn : Displays (fromBlocks A 0 D B) l N) :
    ∃ (R T : Type) (b : Border X₁ X₂ Y₁ Y₂ R T) (label : hostLabels X₁ X₂ Y₁ Y₂ R T ↪ α),
      Displays (b.full A D B) label M ∧ (oldLabels R T).trans label = l := by
  classical
  obtain ⟨w⟩ := larger_of_minor hb hm hn
  have := finite_display_rows w.label
  have := finite_display_cols w.label
  letI := Fintype.ofFinite w.rows
  letI := Fintype.ofFinite w.cols
  let r := splitEmbedding w.f
  let c := splitEmbedding w.g
  let K := w.matrix.submatrix r c
  let b : Border X₁ X₂ Y₁ Y₂ ↥(range w.f)ᶜ ↥(range w.g)ᶜ :=
    ⟨fun i j ↦ K (.inr i) (.inl (.inl j)),fun i j ↦ K (.inr i) (.inl (.inr j)),
     fun i j ↦ K (.inl (.inl i)) (.inr j),fun i j ↦ K (.inl (.inr i)) (.inr j),
     fun i j ↦ K (.inr i) (.inr j)⟩
  have eq : b.full A D B = K := by
    ext (i | i) (j | j)
    · exact (congrFun (congrFun w.block_eq i) j).symm
    · cases i <;> rfl
    · cases j <;> rfl
    · rfl
  refine ⟨_,_,b,(r.toEmbedding.sumMap c.toEmbedding).trans w.label,?_,?_⟩
  · rw [eq]
    exact displays_reindex r c w.displays
  ext (i | j)
  · exact DFunLike.congr_fun w.labels_eq (.inl i)
  · exact DFunLike.congr_fun w.labels_eq (.inr j)

private def Border.source (b : Border X₁ X₂ Y₁ Y₂ R T) (D : Matrix X₂ Y₁ F) : R ⊕ T → Prop :=
  Sum.elim (fun x ↦ b.e.row x ∉ span F (range D.row)) (fun y ↦ b.g.col y ≠ 0)

private def Border.sink (b : Border X₁ X₂ Y₁ Y₂ R T) (D : Matrix X₂ Y₁ F) : R ⊕ T → Prop :=
  Sum.elim (fun x ↦ b.f.row x ≠ 0) (fun y ↦ b.h.col y ∉ span F (range D.col))

private def Border.edge (b : Border X₁ X₂ Y₁ Y₂ R T) (D : Matrix X₂ Y₁ F) : R ⊕ T → R ⊕ T → Prop
  | .inl x,.inr y => b.a x y ≠ 0
  | .inr y,.inl x => b.a x y ≠ predictor D (b.h.col y) (b.e.row x)
  | _,_ => False

/-- A first-shore assignment must take the sources, avoid the sinks and be
closed under all row-to-column and column-to-row implications. -/
private def ClosedCut {V : Type} (source sink : Set V) (edge : V → V → Prop) (S : Set V) : Prop :=
  source ⊆ S ∧ Disjoint S sink ∧ ∀ i ∈ S, ∀ j, edge i j → j ∈ S

private def Border.good (b : Border X₁ X₂ Y₁ Y₂ R T) (D : Matrix X₂ Y₁ F) : Prop :=
  ∃ S, ClosedCut {z | b.source D z} {z | b.sink D z} (b.edge D) S

private def pieces {I J K : Type} (S : Set K) :
    I ⊕ S ↪ (I ⊕ J) ⊕ K :=
  ⟨Sum.elim (fun i ↦ .inl (.inl i)) (fun k ↦ .inr k.val),by
    rintro (i | i) (j | j) h
    · exact congrArg Sum.inl (Sum.inl.inj (Sum.inl.inj h))
    · cases h
    · cases h
    · exact congrArg Sum.inr (Subtype.ext (Sum.inr.inj h))⟩

private def oppositePieces {I J K : Type} (S : Set K) :
    J ⊕ ↥(Sᶜ : Set K) ↪ (I ⊕ J) ⊕ K :=
  ⟨Sum.elim (fun j ↦ .inl (.inr j)) (fun k ↦ .inr k.val),by
    rintro (i | i) (j | j) h
    · exact congrArg Sum.inl (Sum.inr.inj (Sum.inl.inj h))
    · cases h
    · cases h
    · exact congrArg Sum.inr (Subtype.ext (Sum.inr.inj h))⟩

private lemma mem_pieces {I J K : Type} (S : Set K) (z : (I ⊕ J) ⊕ K) :
    z ∈ range (pieces S) ↔ (match z with | .inl (.inl _) => True | .inl (.inr _) => False | .inr k => k ∈ S) := by
  rcases z with (i | j) | k
  · exact iff_true_intro ⟨.inl i,rfl⟩
  · refine iff_false_intro ?_
    rintro ⟨x,hx⟩
    cases x <;> cases hx
  constructor
  · rintro ⟨x,hx⟩
    rcases x with i | ⟨x,hxS⟩
    · cases hx
    · exact Sum.inr.inj hx ▸ hxS
  intro hk
  exact ⟨.inr ⟨k,hk⟩,rfl⟩

private lemma opposite_range {I J K : Type} (S : Set K) :
    range (oppositePieces (I := I) (J := J) S) = (range (pieces S))ᶜ := by
  ext z
  simp only [mem_compl_iff, mem_pieces]
  rcases z with (i | j) | k
  · simp only [not_true_eq_false]
    refine iff_false_intro ?_
    rintro ⟨x,hx⟩
    cases x <;> cases hx
  · exact iff_of_true ⟨.inl j,rfl⟩ id
  constructor
  · rintro ⟨x,hx⟩
    rcases x with j | ⟨x,hxS⟩
    · cases hx
    · exact Sum.inr.inj hx ▸ hxS
  intro hk
  exact ⟨.inr ⟨k,hk⟩,rfl⟩

private lemma rank_zero_iff [Finite X₁] [Fintype Y₁] (A : Matrix X₁ Y₁ F) : A.rank = 0 ↔ A = 0 := by
  constructor
  · intro hh
    have he : span F (range A.col) = ⊥ := by
      apply Submodule.finrank_eq_zero.mp
      rwa [← A.rank_eq_finrank_span_cols]
    ext i j
    have h : A.col j ∈ span F (range A.col) := subset_span (mem_range_self j)
    rw [he,Submodule.mem_bot] at h
    exact congrFun h i
  · rintro rfl
    exact Matrix.rank_zero

private def Border.conditions (b : Border X₁ X₂ Y₁ Y₂ R T) (D : Matrix X₂ Y₁ F)
    (P : Set R) (Q : Set T) : Prop :=
  (∀ x ∉ P, b.e.row x ∈ span F (range D.row)) ∧ (∀ x ∈ P, b.f.row x = 0) ∧
  (∀ y ∉ Q, b.g.col y = 0) ∧ (∀ y ∈ Q, b.h.col y ∈ span F (range D.col)) ∧
  (∀ x ∈ P, ∀ y ∉ Q, b.a x y = 0) ∧
   ∀ x ∉ P, ∀ y ∈ Q, b.a x y = predictor D (b.h.col y) (b.e.row x)

private lemma closed_iff_conditions (b : Border X₁ X₂ Y₁ Y₂ R T) (D : Matrix X₂ Y₁ F)
    (S : Set (R ⊕ T)) : ClosedCut {z | b.source D z} {z | b.sink D z} (b.edge D) S ↔
      b.conditions D (Sum.inl ⁻¹' S) (Sum.inr ⁻¹' S) := by
  classical
  constructor
  · rintro ⟨ht,hd,he⟩
    have hd' := disjoint_left.mp hd
    exact ⟨fun x hx ↦ by_contra fun h ↦ hx (ht (a := .inl x) h),
      fun x hx ↦ by_contra fun h ↦ hd' (a := .inl x) hx h,
      fun y hy ↦ by_contra fun h ↦ hy (ht (a := .inr y) h),
      fun y hy ↦ by_contra fun h ↦ hd' (a := .inr y) hy h,
      fun x hx y hy ↦ by_contra fun h ↦ hy (he (.inl x) hx (.inr y) h),
      fun x hx y hy ↦ by_contra fun h ↦ hx (he (.inr y) hy (.inl x) h)⟩
  rintro ⟨he,hf,hg,hh,ha,hp⟩
  refine ⟨?_,disjoint_left.mpr ?_,?_⟩
  · rintro (x | y) hz
    · exact by_contra fun h ↦ hz (he x h)
    · exact by_contra fun h ↦ hz (hg y h)
  · rintro (x | y) hz hs
    · exact hs (hf x hz)
    · exact hs (hh y hz)
  · rintro (x | y) hz (x' | y') hr
    · exact hr.elim
    · exact by_contra fun h ↦ hr (ha x hz y' h)
    · exact by_contra fun h ↦ hr (hp x' h y hz)
    · exact hr.elim

private theorem border_cut_rank [Fintype X₁] [Fintype X₂] [Fintype Y₁] [Fintype Y₂]
    [Fintype R] [Fintype T] {A : Matrix X₁ Y₁ F} {D : Matrix X₂ Y₁ F} {B : Matrix X₂ Y₂ F}
    (b : Border X₁ X₂ Y₁ Y₂ R T) (l : hostLabels X₁ X₂ Y₁ Y₂ R T ↪ α)
    (hd : Displays (b.full A D B) l M) (P : Set R) (Q : Set T) :
    connectivity M (l '' coordShore (pieces P) (pieces Q)) ≤ D.rank ↔ b.conditions D P Q := by
  classical
  let H : Matrix X₂ Q F := fun i j ↦ b.h i j
  let E : Matrix ↥(Pᶜ : Set R) Y₁ F := fun i j ↦ b.e i j
  let V : Matrix ↥(Pᶜ : Set R) Q F := fun i j ↦ b.a i j
  let K := fromBlocks D H E V
  let J := (b.full A D B).submatrix (pieces P) (oppositePieces Q)
  have hlow : (b.full A D B).submatrix (oppositePieces P) (pieces Q) = K := by
    ext (i | i) (j | j) <;> rfl
  rw [display_cut_rank _ l hd (pieces P) (oppositePieces P) (pieces Q) (oppositePieces Q)
    (opposite_range P) (opposite_range Q),hlow]
  have hle : D.rank ≤ K.rank := K.rank_submatrix_le Sum.inl Sum.inl
  have hj : J = 0 ↔ (∀ x ∈ P, b.f.row x = 0) ∧ (∀ y ∉ Q, b.g.col y = 0) ∧ ∀ x ∈ P, ∀ y ∉ Q, b.a x y = 0 := by
    constructor
    · intro eq
      exact ⟨fun x hx ↦ funext fun j ↦ congrFun (congrFun eq (.inr ⟨x,hx⟩)) (.inl j),
        fun y hy ↦ funext fun i ↦ congrFun (congrFun eq (.inl i)) (.inr ⟨y,hy⟩),
        fun x hx y hy ↦ congrFun (congrFun eq (.inr ⟨x,hx⟩)) (.inr ⟨y,hy⟩)⟩
    rintro ⟨hf,hg,ha⟩
    ext (i | x) (j | y)
    · rfl
    · exact congrFun (hg y y.2) i
    · exact congrFun (hf x x.2) j
    · exact ha x x.2 y y.2
  change K.rank + J.rank ≤ _ ↔ _
  constructor
  · intro h
    obtain ⟨hf,hg,ha⟩ := hj.mp ((rank_zero_iff J).mp (by omega))
    obtain ⟨hh,he,hp⟩ := (block_rank_eq D H E V).mp (by change K.rank = _; omega)
    exact ⟨fun x hx ↦ he ⟨x,hx⟩,hf,hg,fun y hy ↦ hh ⟨y,hy⟩,ha,fun x hx y hy ↦ hp ⟨x,hx⟩ ⟨y,hy⟩⟩
  rintro ⟨he,hf,hg,hh,ha,hp⟩
  have h₁ : K.rank = D.rank := (block_rank_eq D H E V).mpr
    ⟨fun y ↦ hh y y.2,fun x ↦ he x x.2,fun x y ↦ hp x x.2 y y.2⟩
  have h₂ : J.rank = 0 := (rank_zero_iff J).mpr (hj.mpr ⟨hf,hg,ha⟩)
  omega

private def shore₂ {A B C D : Type} (l : (A ⊕ B) ⊕ (C ⊕ D) ↪ α) : Set α :=
  range (fun i : B ↦ l (.inl (.inr i))) ∪ range (fun j : D ↦ l (.inr (.inr j)))

private theorem otherShore {A B C D : Type} (l : (A ⊕ B) ⊕ (C ⊕ D) ↪ α) :
    range l \ firstShore l = shore₂ l := by
  ext z
  constructor
  · rintro ⟨⟨i,rfl⟩,hn⟩
    rcases i with (i | i) | (j | j)
    · exact (hn (Or.inl ⟨i,rfl⟩)).elim
    · exact Or.inl ⟨i,rfl⟩
    · exact (hn (Or.inr ⟨j,rfl⟩)).elim
    · exact Or.inr ⟨j,rfl⟩
  rintro (⟨i,rfl⟩ | ⟨j,rfl⟩)
  all_goals refine ⟨mem_range_self _,?_⟩
  all_goals rintro (⟨a,ha⟩ | ⟨b,hb⟩)
  all_goals first | cases l.injective ha | cases l.injective hb

private def chosenShore (S : Set (R ⊕ T)) : Set (hostLabels X₁ X₂ Y₁ Y₂ R T) :=
  coordShore (pieces (Sum.inl ⁻¹' S)) (pieces (Sum.inr ⁻¹' S))

private lemma chosen_mem (S : Set (R ⊕ T)) (w : hostLabels X₁ X₂ Y₁ Y₂ R T) :
    w ∈ chosenShore S ↔ (match w with
      | .inl (.inl (.inl _)) | .inr (.inl (.inl _)) => True
      | .inl (.inl (.inr _)) | .inr (.inl (.inr _)) => False
      | .inl (.inr x) => Sum.inl x ∈ S
      | .inr (.inr y) => Sum.inr y ∈ S) := by
  have hrow (x : (X₁ ⊕ X₂) ⊕ R) : Sum.inl x ∈ chosenShore (X₁ := X₁) (X₂ := X₂)
      (Y₁ := Y₁) (Y₂ := Y₂) S ↔ x ∈ range (pieces (Sum.inl ⁻¹' S)) := by
    change _ ∈ bothShores _ _ ↔ _
    generalize (range (pieces (I := X₁) (J := X₂) (Sum.inl ⁻¹' S))) = U
    generalize (range (pieces (I := Y₁) (J := Y₂) (Sum.inr ⁻¹' S))) = V
    simp [bothShores]
  have hcol (y : (Y₁ ⊕ Y₂) ⊕ T) : Sum.inr y ∈ chosenShore (X₁ := X₁) (X₂ := X₂)
      (Y₁ := Y₁) (Y₂ := Y₂) S ↔ y ∈ range (pieces (Sum.inr ⁻¹' S)) := by
    change _ ∈ bothShores _ _ ↔ _
    generalize (range (pieces (I := X₁) (J := X₂) (Sum.inl ⁻¹' S))) = U
    generalize (range (pieces (I := Y₁) (J := Y₂) (Sum.inr ⁻¹' S))) = V
    simp [bothShores]
  rcases w with x | y
  · rw [hrow,mem_pieces]
    rcases x with (i | i) | x <;> rfl
  · rw [hcol,mem_pieces]
    rcases y with (j | j) | y <;> rfl

private theorem good_iff_hasCut [Fintype X₁] [Fintype X₂] [Fintype Y₁] [Fintype Y₂]
    [Fintype R] [Fintype T] {A : Matrix X₁ Y₁ F} {D : Matrix X₂ Y₁ F} {B : Matrix X₂ Y₂ F}
    (b : Border X₁ X₂ Y₁ Y₂ R T) (l : hostLabels X₁ X₂ Y₁ Y₂ R T ↪ α)
    (hd : Displays (b.full A D B) l M) :
    b.good D ↔ HasCut M (firstShore ((oldLabels R T).trans l))
      (shore₂ ((oldLabels R T).trans l)) D.rank := by
  classical
  constructor
  · rintro ⟨S,hS⟩
    refine ⟨l '' chosenShore S,hd.1 ▸ image_subset_range ..,?_,?_,
      (border_cut_rank b l hd _ _).mpr ((closed_iff_conditions b D S).mp hS)⟩
    · rintro _ (⟨i,rfl⟩ | ⟨j,rfl⟩)
      all_goals exact mem_image_of_mem _ ((chosen_mem S _).mpr trivial)
    · rintro _ (⟨i,rfl⟩ | ⟨j,rfl⟩)
      all_goals refine ⟨hd.1 ▸ mem_range_self _,?_⟩
      all_goals rintro ⟨z,hz,he⟩; obtain rfl := l.injective he; exact (chosen_mem S _).mp hz
  rintro ⟨U,hU,h₁,h₂,hq⟩
  let S : Set (R ⊕ T) := {z | (match z with | .inl x => l (.inl (.inr x)) | .inr y => l (.inr (.inr y))) ∈ U}
  have eq : l '' chosenShore S = U := by
    ext z
    by_cases hz : z ∈ range l
    · obtain ⟨w,rfl⟩ := hz
      rw [l.injective.mem_set_image,chosen_mem]
      rcases w with ((i | i) | x) | ((j | j) | y)
      · exact iff_of_true trivial (h₁ (Or.inl ⟨i,rfl⟩))
      · exact iff_of_false id (h₂ (Or.inl ⟨i,rfl⟩)).2
      · rfl
      · exact iff_of_true trivial (h₁ (Or.inr ⟨j,rfl⟩))
      · exact iff_of_false id (h₂ (Or.inr ⟨j,rfl⟩)).2
      · rfl
    · exact iff_of_false (fun h ↦ hz (image_subset_range _ _ h)) (fun h ↦ hz (hd.1 ▸ hU h))
  refine ⟨S,(closed_iff_conditions b D S).mpr ((border_cut_rank b l hd _ _).mp ?_)⟩
  change connectivity M (l '' chosenShore S) ≤ D.rank
  rwa [eq]

private def Border.sub {R' T' : Type} (b : Border X₁ X₂ Y₁ Y₂ R T) (r : R' ↪ R) (t : T' ↪ T) :
    Border X₁ X₂ Y₁ Y₂ R' T' :=
  ⟨b.e.submatrix r id,b.f.submatrix r id,b.g.submatrix id t,b.h.submatrix id t,b.a.submatrix r t⟩

private def keepOld {Z I J : Type} (r : I ↪ J) : Z ⊕ I ↪ Z ⊕ J := (Function.Embedding.refl Z).sumMap r

private lemma Border.sub_full {R' T' : Type} (b : Border X₁ X₂ Y₁ Y₂ R T) (r : R' ↪ R) (t : T' ↪ T)
    (A : Matrix X₁ Y₁ F) (D : Matrix X₂ Y₁ F) (B : Matrix X₂ Y₂ F) :
    (b.sub r t).full A D B = (b.full A D B).submatrix (keepOld r) (keepOld t) := by
  ext (i | i) (j | j)
  · rfl
  · cases i <;> rfl
  · cases j <;> rfl
  · rfl

private def oneAt {I : Type} (i : I) : Unit ↪ I := ⟨fun _ ↦ i,fun _ _ _ ↦ Subsingleton.elim ..⟩

private theorem obstruction_row [Fintype X₁] [Fintype X₂] [Fintype Y₁] [Fintype Y₂]
    [Fintype R] [Fintype T] {A : Matrix X₁ Y₁ F} {D : Matrix X₂ Y₁ F} {B : Matrix X₂ Y₂ F}
    {b : Border X₁ X₂ Y₁ Y₂ R T} {C : Set (Matroid α)} (hC : ClosedBinaryClass C)
    (hd : AdmitsDisplay C (b.full A D B)) (x : R) :
    AdmitsDisplay C (fromRows (fromBlocks A 0 D B) (replicateRow Unit (Sum.elim (b.e.row x) (b.f.row x)))) := by
  have h := admits_submatrix hC (keepOld (oneAt x)) Function.Embedding.inl hd
  convert h using 1
  ext (i | i) (j | j) <;> rfl

private theorem obstruction_col [Fintype X₁] [Fintype X₂] [Fintype Y₁] [Fintype Y₂]
    [Fintype R] [Fintype T] {A : Matrix X₁ Y₁ F} {D : Matrix X₂ Y₁ F} {B : Matrix X₂ Y₂ F}
    {b : Border X₁ X₂ Y₁ Y₂ R T} {C : Set (Matroid α)} (hC : ClosedBinaryClass C)
    (hd : AdmitsDisplay C (b.full A D B)) (y : T) :
    AdmitsDisplay C (fromCols (fromBlocks A 0 D B) (replicateCol Unit (Sum.elim (b.g.col y) (b.h.col y)))) := by
  have h := admits_submatrix hC Function.Embedding.inl (keepOld (oneAt y)) hd
  convert h using 1
  ext (i | i) (j | j) <;> rfl

private theorem obstruction_pair [Fintype X₁] [Fintype X₂] [Fintype Y₁] [Fintype Y₂]
    [Fintype R] [Fintype T] {A : Matrix X₁ Y₁ F} {D : Matrix X₂ Y₁ F} {B : Matrix X₂ Y₂ F}
    {b : Border X₁ X₂ Y₁ Y₂ R T} {C : Set (Matroid α)} (hC : ClosedBinaryClass C)
    (hd : AdmitsDisplay C (b.full A D B)) (x : R) (y : T) :
    AdmitsDisplay C (fromBlocks (fromBlocks A 0 D B) (replicateCol Unit (Sum.elim (b.g.col y) (b.h.col y)))
      (replicateRow Unit (Sum.elim (b.e.row x) (b.f.row x))) (fun _ : Unit ↦ fun _ : Unit ↦ b.a x y)) := by
  have h := admits_submatrix hC (keepOld (oneAt x)) (keepOld (oneAt y)) hd
  convert h using 1
  ext (i | i) (j | j)
  · rfl
  · cases i <;> rfl
  · cases j <;> rfl
  · rfl

private theorem sources_miss_sinks [Fintype X₁] [Fintype X₂] [Fintype Y₁] [Fintype Y₂]
    [Fintype R] [Fintype T] {A : Matrix X₁ Y₁ F} {D : Matrix X₂ Y₁ F} {B : Matrix X₂ Y₂ F}
    {b : Border X₁ X₂ Y₁ Y₂ R T} {C : Set (Matroid α)} (hC : ClosedBinaryClass C)
    (hd : AdmitsDisplay C (b.full A D B)) (hex : ExcludesObstructions C A D B) :
    ∀ z, b.source D z → ¬ b.sink D z := by
  rintro (x | y) hsrc hsink
  · exact hex.1 _ _ hsrc hsink (obstruction_row hC hd x)
  · exact hex.2.1 _ _ hsrc hsink (obstruction_col hC hd y)

private def BadHost (A : Matrix X₁ Y₁ F) (D : Matrix X₂ Y₁ F) (B : Matrix X₂ Y₂ F) (M : Matroid α) : Prop :=
  ∃ (R T : Type) (b : Border X₁ X₂ Y₁ Y₂ R T) (l : hostLabels X₁ X₂ Y₁ Y₂ R T ↪ α),
    Displays (b.full A D B) l M ∧ ¬ b.good D

private def MinimalHost (C : Set (Matroid α)) (A : Matrix X₁ Y₁ F) (D : Matrix X₂ Y₁ F) (B : Matrix X₂ Y₂ F)
    (M : Matroid α) : Prop := ∀ H ∈ C, H.E.ncard < M.E.ncard → ¬ BadHost A D B H

private theorem minimal_copy {A : Matrix X₁ Y₁ F} {D : Matrix X₂ Y₁ F} {B : Matrix X₂ Y₂ F}
    {C : Set (Matroid α)} (hm : M ∈ C) (hb : BadHost A D B M) :
    ∃ H ∈ C, BadHost A D B H ∧ MinimalHost C A D B H := by
  classical
  let P (k : ℕ) := ∃ H ∈ C, H.E.ncard = k ∧ BadHost A D B H
  have hh : ∃ k, P k := ⟨_,M,hm,rfl,hb⟩
  obtain ⟨H,hH,hcard,hbad⟩ := Nat.find_spec hh
  exact ⟨H,hH,hbad,fun L hL hlt h ↦ (Nat.find_min hh (hcard ▸ hlt)) ⟨L,hL,rfl,h⟩⟩

private lemma display_size {U V : Type} [Fintype U] [Fintype V] {A : Matrix U V F} {l : U ⊕ V ↪ α}
    (h : Displays A l M) : M.E.ncard = Fintype.card U + Fintype.card V := by
  rw [h.1,ncard_range_of_injective l.injective,Nat.card_eq_fintype_card,Fintype.card_sum]

private theorem small_sub_good [Fintype X₁] [Fintype X₂] [Fintype Y₁] [Fintype Y₂]
    [Fintype R] [Fintype T] {R' T' : Type} [Fintype R'] [Fintype T']
    {A : Matrix X₁ Y₁ F} {D : Matrix X₂ Y₁ F} {B : Matrix X₂ Y₂ F}
    {b : Border X₁ X₂ Y₁ Y₂ R T} {l : hostLabels X₁ X₂ Y₁ Y₂ R T ↪ α}
    {C : Set (Matroid α)} (hC : ClosedBinaryClass C) (hm : M ∈ C)
    (hmin : MinimalHost C A D B M) (hd : Displays (b.full A D B) l M)
    (r : R' ↪ R) (t : T' ↪ T) (hsize : Fintype.card R' + Fintype.card T' < Fintype.card R + Fintype.card T) :
    (b.sub r t).good D := by
  classical
  have hh := admits_submatrix hC (keepOld r) (keepOld t) ⟨M,hm,l,hd⟩
  rw [← b.sub_full r t A D B] at hh
  obtain ⟨H,hH,l',hd'⟩ := hh
  by_contra hbad
  have h₁ := display_size hd
  have h₂ := display_size hd'
  simp only [Fintype.card_sum] at h₁ h₂
  exact hmin H hH (by omega) ⟨R',T',b.sub r t,l',hd',hbad⟩

private def GoodOff {V : Type} (source sink : V → Prop) (edge : V → V → Prop) (z : V) : Prop :=
  ∃ S : Set V, z ∉ S ∧ (∀ i ≠ z, source i → i ∈ S) ∧
    (∀ i ∈ S, ¬ sink i) ∧ ∀ i ∈ S, ∀ j ≠ z, edge i j → j ∈ S

private theorem goodOff_image {V W : Type} {source sink : V → Prop} {edge : V → V → Prop}
    {z : V} (f : W ↪ V) (hout : z ∉ range f) (hc : ∀ i ≠ z, i ∈ range f)
    {S : Set W} (hS : ClosedCut {i | source (f i)} {i | sink (f i)} (fun i j ↦ edge (f i) (f j)) S) :
    GoodOff source sink edge z := by
  refine ⟨f '' S,fun h ↦ hout (image_subset_range _ _ h),?_,?_,?_⟩
  · intro i hi h
    obtain ⟨w,rfl⟩ := hc i hi
    exact mem_image_of_mem _ (hS.1 h)
  · rintro _ ⟨i,hi,rfl⟩
    exact disjoint_left.mp hS.2.1 hi
  · rintro _ ⟨i,hi,rfl⟩ j hj he
    obtain ⟨w,rfl⟩ := hc j hj
    exact mem_image_of_mem _ (hS.2.2 i hi _ he)

private theorem goodOff_of_sub {R' T' : Type} (b : Border X₁ X₂ Y₁ Y₂ R T) (D : Matrix X₂ Y₁ F)
    (r : R' ↪ R) (t : T' ↪ T) {z : R ⊕ T} (hz : z ∉ range (r.sumMap t))
    (hs : ∀ i ≠ z, i ∈ range (r.sumMap t)) (hg : (b.sub r t).good D) :
    GoodOff (b.source D) (b.sink D) (b.edge D) z := by
  obtain ⟨S,hS⟩ := hg
  apply goodOff_image (S := S) (r.sumMap t) hz hs
  refine ⟨?_,disjoint_left.mpr ?_,?_⟩
  · rintro (x | y) h <;> exact hS.1 h
  · rintro (x | y) h h' <;> exact disjoint_left.mp hS.2.1 h h'
  · rintro (i | i) hi (j | j) h <;> exact hS.2.2 _ hi _ h

private theorem goodOff_of_minimal [Fintype X₁] [Fintype X₂] [Fintype Y₁] [Fintype Y₂]
    [Fintype R] [Fintype T] {A : Matrix X₁ Y₁ F} {D : Matrix X₂ Y₁ F} {B : Matrix X₂ Y₂ F}
    {b : Border X₁ X₂ Y₁ Y₂ R T} {l : hostLabels X₁ X₂ Y₁ Y₂ R T ↪ α}
    {C : Set (Matroid α)} (hC : ClosedBinaryClass C) (hm : M ∈ C)
    (hmin : MinimalHost C A D B M) (hd : Displays (b.full A D B) l M) (z : R ⊕ T) :
    GoodOff (b.source D) (b.sink D) (b.edge D) z := by
  classical
  rcases z with x | y
  · let r : {i : R // i ≠ x} ↪ R := ⟨Subtype.val,Subtype.val_injective⟩
    let t := Function.Embedding.refl T
    have hg := small_sub_good hC hm hmin hd r t
      (by have := Fintype.card_subtype_lt (p := fun i : R ↦ i ≠ x) (x := x) (by simp); omega)
    apply goodOff_of_sub b D r t _ _ hg
    · rintro ⟨i,h⟩
      rcases i with ⟨i,hi⟩ | j
      · exact hi (Sum.inl.inj h)
      · cases h
    rintro (i | j) h
    · exact ⟨.inl ⟨i,fun eq ↦ h (congrArg Sum.inl eq)⟩,rfl⟩
    · exact ⟨.inr j,rfl⟩
  · let r := Function.Embedding.refl R
    let t : {j : T // j ≠ y} ↪ T := ⟨Subtype.val,Subtype.val_injective⟩
    have hg := small_sub_good hC hm hmin hd r t
      (by have := Fintype.card_subtype_lt (p := fun j : T ↦ j ≠ y) (x := y) (by simp); omega)
    apply goodOff_of_sub b D r t _ _ hg
    · rintro ⟨i,h⟩
      rcases i with j | ⟨i,hi⟩
      · cases h
      · exact hi (Sum.inr.inj h)
    rintro (i | j) h
    · exact ⟨.inl i,rfl⟩
    · exact ⟨.inr ⟨j,fun eq ↦ h (congrArg Sum.inr eq)⟩,rfl⟩

/-- With two distinct forced first-shore elements, the union of the cuts
obtained by omitting each in turn meets all the constraints. -/
private theorem sources_equal {V : Type} {p q : V → Prop} {edge : V → V → Prop}
    (hoff : ∀ z, GoodOff p q edge z) (hbad : ¬ ∃ S, ClosedCut {i | p i} {i | q i} edge S)
    {u v : V} (hu : p u) (hv : p v) : u = v := by
  by_contra hne
  obtain ⟨U,_,hU,hUq,hUe⟩ := hoff u
  obtain ⟨V,_,hV,hVq,hVe⟩ := hoff v
  have huV := hV u hne hu
  have hvU := hU v (Ne.symm hne) hv
  apply hbad
  refine ⟨U ∪ V,?_,disjoint_left.mpr ?_,?_⟩
  · intro i hi
    by_cases h : i = u
    · exact Or.inr (h ▸ huV)
    · exact Or.inl (hU i h hi)
  · rintro i (hi | hi) h
    · exact hUq i hi h
    · exact hVq i hi h
  · rintro i (hi | hi) j hij
    · by_cases h : j = u
      · exact Or.inr (h ▸ huV)
      · exact Or.inl (hUe i hi j h hij)
    · by_cases h : j = v
      · exact Or.inl (h ▸ hvU)
      · exact Or.inr (hVe i hi j h hij)

private theorem source_edge_of_failure {V : Type} {p q : V → Prop} {edge : V → V → Prop}
    (hoff : ∀ z, GoodOff p q edge z) (hbad : ¬ ∃ S, ClosedCut {i | p i} {i | q i} edge S)
    (hd : ∀ z, p z → ¬ q z) : ∃ u v, p u ∧ edge u v ∧ ¬ p v := by
  classical
  obtain ⟨u,hu⟩ : ∃ u, p u := by
    by_contra! hn
    exact hbad ⟨∅,fun _ h ↦ (hn _ h).elim,empty_disjoint _,fun _ h ↦ h.elim⟩
  by_contra! hn
  apply hbad
  refine ⟨{u},fun i hi ↦ sources_equal hoff hbad hi hu,disjoint_left.mpr ?_,?_⟩
  · rintro i (rfl : i = u)
    exact hd _ hu
  · rintro i (rfl : i = u) v huv
    exact sources_equal hoff hbad (hn _ _ hu huv) hu

private theorem small_cut [Fintype X₁] [Fintype X₂] [Fintype Y₁] [Fintype Y₂]
    {A : Matrix X₁ Y₁ F} {D : Matrix X₂ Y₁ F} {B : Matrix X₂ Y₂ F} {C : Set (Matroid α)}
    (hC : ClosedBinaryClass C) (hmin : MinimalHost C A D B M) (hH : H ∈ C) (hsize : H.E.ncard < M.E.ncard)
    {l : (X₁ ⊕ X₂) ⊕ (Y₁ ⊕ Y₂) ↪ α} (hN : N.IsMinor H) (hd : Displays (fromBlocks A 0 D B) l N) :
    HasCut H (firstShore l) (shore₂ l) D.rank := by
  obtain ⟨R,T,b,lab,hb,hl⟩ := border_of_minor (hC H hH).1 hN hd
  have := finite_display_rows lab
  have := finite_display_cols lab
  have : Finite R := Finite.of_injective (Sum.inr : R → (X₁ ⊕ X₂) ⊕ R) Sum.inr_injective
  have : Finite T := Finite.of_injective (Sum.inr : T → (Y₁ ⊕ Y₂) ⊕ T) Sum.inr_injective
  letI := Fintype.ofFinite R
  letI := Fintype.ofFinite T
  have hg : b.good D := by
    by_contra hbad
    exact hmin _ hH hsize ⟨R,T,b,lab,hb,hbad⟩
  exact hl ▸ (good_iff_hasCut b lab hb).mp hg

private theorem minor_both_operations (h : N.IsMinor M) {e : α} (he : e ∈ N.E) :
    (N.delete {e}).IsMinor (M.delete {e}) ∧ (N.contract {e}).IsMinor (M.contract {e}) := by
  obtain ⟨C,D,rfl⟩ := h
  change e ∈ (M.E \ C) \ D at he
  have hc : Disjoint C {e} := disjoint_singleton_right.mpr he.1.2
  have hd : Disjoint ({e} : Set α) D := disjoint_singleton_left.mpr he.2
  constructor
  · exact ⟨C,D,by rw [Matroid.delete_comm,Matroid.contract_delete_comm M hc]⟩
  · exact ⟨C,D,by rw [← Matroid.contract_delete_comm (M.contract C) hd,Matroid.contract_comm]⟩

private theorem labelled_submatrix {I J I' J' : Type} [Fintype I] [Fintype J] [Fintype I'] [Fintype J']
    {K : Matrix I J F} {l : I ⊕ J ↪ α} (h : Displays K l M) (r : I' ↪ I) (t : J' ↪ J) :
    ∃ H : Matroid α, H.IsMinor M ∧ Displays (K.submatrix r t) ((r.sumMap t).trans l) H := by
  obtain rfl := (displays_iff K l).mp h
  have hm := minor_map l (model_submatrix r t K)
  rw [map_comp] at hm
  exact ⟨_,hm,(displays_iff _ _).mpr rfl⟩

private def colOld {I J : Type} : I ⊕ J ↪ I ⊕ (J ⊕ Unit) :=
  (Function.Embedding.refl I).sumMap Function.Embedding.inl

private def rowOld {I J : Type} : I ⊕ J ↪ (I ⊕ Unit) ⊕ J :=
  Function.Embedding.inl.sumMap (Function.Embedding.refl J)

private theorem display_delete_col {I J : Type} {K : Matrix I J F} {v : Matrix I Unit F}
    {l : I ⊕ (J ⊕ Unit) ↪ α} (h : Displays (fromCols K v) l M) :
    Displays K (colOld.trans l) (M.delete {l (.inr (.inr ()))}) := by
  classical
  let z : I ⊕ (J ⊕ Unit) := .inr (.inr ())
  have hne (i : I ⊕ J) : l (colOld i) ≠ l z := by
    intro h
    rcases i with i | j
    · exact Sum.inl_ne_inr (l.injective h)
    · exact Sum.inl_ne_inr (Sum.inr.inj (l.injective h))
  constructor
  · rw [Matroid.delete_ground,h.1]
    ext a
    constructor
    · rintro ⟨⟨i,rfl⟩,hi⟩
      rcases i with i | (j | ⟨⟩)
      · exact ⟨.inl i,rfl⟩
      · exact ⟨.inr j,rfl⟩
      · exact (hi rfl).elim
    rintro ⟨j,rfl⟩
    exact ⟨mem_range_self _,hne j⟩
  intro S
  have hd : Disjoint (colOld.trans l '' S) {l z} :=
    disjoint_singleton_right.mpr (by rintro ⟨i,_,hi⟩; exact hne i hi)
  rw [Matroid.delete_indep_iff,and_iff_left hd]
  change M.Indep ((fun i ↦ l (colOld i)) '' S) ↔ LinearIndepOn F (stdCols K) S
  rw [← image_image l colOld S,h.2]
  have he : stdCols (fromCols K v) ∘ colOld = stdCols K := by funext i; cases i <;> rfl
  rw [← he]
  exact ⟨fun h ↦ h.comp_of_image colOld.injective.injOn,fun h ↦ h.image_of_comp colOld _⟩

private theorem display_contract_row {I J : Type} [Fintype I] [Fintype J]
    {K : Matrix I J F} {v : Matrix Unit J F} {l : (I ⊕ Unit) ⊕ J ↪ α} (h : Displays (fromRows K v) l M) :
    Displays K (rowOld.trans l) (M.contract {l (.inl (.inr ()))}) := by
  let d := ((Equiv.sumComm J (I ⊕ Unit)).toEmbedding.trans l)
  have hd : Displays (fromCols K.transpose v.transpose) d M.dual := by
    have he : (fromRows K v).transpose = fromCols K.transpose v.transpose := by ext i (j | j) <;> rfl
    exact he ▸ display_dual h
  have h' := display_dual (display_delete_col hd)
  rw [Matroid.dual_delete_dual] at h'
  have hl : (Equiv.sumComm I J).toEmbedding.trans (colOld.trans d) = rowOld.trans l := by
    ext (i | j) <;> rfl
  rw [hl,Matrix.transpose_transpose] at h'
  exact h'

private theorem loop_of_zero_col {I J : Type} {K : Matrix I J F}
    {l : I ⊕ (J ⊕ Unit) ↪ α} (h : Displays (fromCols K (0 : Matrix I Unit F)) l M) :
    M.IsLoop (l (.inr (.inr ()))) := by
  let z : I ⊕ (J ⊕ Unit) := .inr (.inr ())
  apply (Matroid.singleton_not_indep (h.1 ▸ mem_range_self z)).mp
  intro hi
  have hh := (h.2 {z}).mp (by simpa using hi)
  have hn := hh.ne_zero (mem_singleton z)
  exact hn rfl

private theorem coloop_of_zero_row {I J : Type} [Fintype I] [Fintype J] {K : Matrix I J F}
    {l : (I ⊕ Unit) ⊕ J ↪ α} (h : Displays (fromRows K (0 : Matrix Unit J F)) l M) :
    M.IsColoop (l (.inl (.inr ()))) := by
  have hh := display_dual h
  rw [show (fromRows K (0 : Matrix Unit J F)).transpose = fromCols K.transpose 0 by ext i (j | j) <;> rfl] at hh
  exact loop_of_zero_col hh

private theorem no_flexible_label [Fintype X₁] [Fintype X₂] [Fintype Y₁] [Fintype Y₂]
    [Fintype R] [Fintype T] {A : Matrix X₁ Y₁ F} {D : Matrix X₂ Y₁ F} {B : Matrix X₂ Y₂ F}
    {b : Border X₁ X₂ Y₁ Y₂ R T} {l : hostLabels X₁ X₂ Y₁ Y₂ R T ↪ α}
    {C : Set (Matroid α)} (hC : ClosedBinaryClass C) (hm : M ∈ C)
    (hmin : MinimalHost C A D B M) (hd : Displays (b.full A D B) l M) (hbad : ¬ b.good D)
    {z : α} (hz : z ∈ M.E) (hN : Displays (fromBlocks A 0 D B) ((oldLabels R T).trans l) N)
    (h₁ : N.IsMinor (M.delete {z})) (h₂ : N.IsMinor (M.contract {z})) : False := by
  have hlt := ncard_sdiff_singleton_lt_of_mem hz
  have hmd : (M.delete {z}).IsMinor M := ⟨∅,{z},by simp⟩
  have hmc : (M.contract {z}).IsMinor M := ⟨{z},∅,by simp⟩
  have hcut := cut_of_delete_contract hz
    (small_cut hC hmin ((hC M hm).2.1 _ hmd) hlt h₁ hN)
    (small_cut hC hmin ((hC M hm).2.1 _ hmc) hlt h₂ hN)
  exact hbad ((good_iff_hasCut b l hd).mpr hcut)

private theorem border_nonzero [Fintype X₁] [Fintype X₂] [Fintype Y₁] [Fintype Y₂]
    [Fintype R] [Fintype T] {A : Matrix X₁ Y₁ F} {D : Matrix X₂ Y₁ F} {B : Matrix X₂ Y₂ F}
    {b : Border X₁ X₂ Y₁ Y₂ R T} {l : hostLabels X₁ X₂ Y₁ Y₂ R T ↪ α}
    {C : Set (Matroid α)} (hC : ClosedBinaryClass C) (hm : M ∈ C)
    (hmin : MinimalHost C A D B M) (hd : Displays (b.full A D B) l M) (hbad : ¬ b.good D) :
    (∀ x, b.e.row x = 0 → b.f.row x ≠ 0) ∧ ∀ y, b.g.col y = 0 → b.h.col y ≠ 0 := by
  let K := fromBlocks A 0 D B
  constructor
  · intro x he hf
    let r := keepOld (Z := X₁ ⊕ X₂) (oneAt x)
    let t : Y₁ ⊕ Y₂ ↪ (Y₁ ⊕ Y₂) ⊕ T := Function.Embedding.inl
    obtain ⟨H,hh,hH⟩ := labelled_submatrix hd r t
    let lab := (r.sumMap t).trans l
    let z := lab (.inl (.inr ()))
    have eq : (b.full A D B).submatrix r t = fromRows K (0 : Matrix Unit (Y₁ ⊕ Y₂) F) := by
      ext (i | u) (j | j)
      · rfl
      · rfl
      · exact congrFun he j
      · exact congrFun hf j
    rw [eq] at hH
    have hcol := coloop_of_zero_row hH
    have hboth := minor_both_operations hh (show z ∈ H.E from hH.1 ▸ mem_range_self _)
    have hd' : H.contract {z} = H.delete {z} :=
      Matroid.contract_eq_delete_of_subset_coloops (singleton_subset_iff.mpr hcol)
    have hN := display_contract_row hH
    have eqL : rowOld.trans lab = (oldLabels R T).trans l := by ext (i | j) <;> rfl
    change Displays K (rowOld.trans lab) (H.contract {z}) at hN
    rw [eqL] at hN
    exact no_flexible_label hC hm hmin hd hbad (hh.subset (hH.1 ▸ mem_range_self _)) hN
      (hd' ▸ hboth.1) hboth.2
  · intro y hg hh'
    let r : X₁ ⊕ X₂ ↪ (X₁ ⊕ X₂) ⊕ R := Function.Embedding.inl
    let t := keepOld (Z := Y₁ ⊕ Y₂) (oneAt y)
    obtain ⟨H,hh,hH⟩ := labelled_submatrix hd r t
    let lab := (r.sumMap t).trans l
    let z := lab (.inr (.inr ()))
    have eq : (b.full A D B).submatrix r t = fromCols K (0 : Matrix (X₁ ⊕ X₂) Unit F) := by
      ext (i | i) (j | u)
      · rfl
      · exact congrFun hg i
      · rfl
      · exact congrFun hh' i
    rw [eq] at hH
    have hloop := loop_of_zero_col hH
    have hboth := minor_both_operations hh (show z ∈ H.E from hH.1 ▸ mem_range_self _)
    have hd' : H.contract {z} = H.delete {z} :=
      Matroid.contract_eq_delete_of_subset_loops (singleton_subset_iff.mpr hloop)
    have hN := display_delete_col hH
    have eqL : colOld.trans lab = (oldLabels R T).trans l := by ext (i | j) <;> rfl
    change Displays K (colOld.trans lab) (H.delete {z}) at hN
    rw [eqL] at hN
    exact no_flexible_label hC hm hmin hd hbad (hh.subset (hH.1 ▸ mem_range_self _)) hN
      hboth.1 (hd' ▸ hboth.2)

private noncomputable def pivot {I J : Type} (K : Matrix I J F) (x : I) (y : J) : Matrix I J F :=
  fun i j ↦ if i = x ∨ j = y then K i j else K i j + K i y * K x j

private noncomputable def pivotMap {I J : Type} (K : Matrix I J F) (x : I) (y : J) :
    (I → F) →ₗ[F] (I → F) :=
  LinearMap.pi fun i ↦ if i = x then LinearMap.proj i else LinearMap.proj i + K i y • LinearMap.proj x

private lemma pivotMap_apply {I J : Type} (K : Matrix I J F) (x : I) (y : J) (v : I → F) (i : I) :
    pivotMap K x y v i = if i = x then v i else v i + K i y * v x := by
  by_cases h : i = x <;> simp [pivotMap,h]

private lemma double_zero (a : F) : a+a = 0 := (by decide : ∀ a : F, a+a = 0) a

private theorem display_pivot {I J : Type} {K : Matrix I J F} {l : I ⊕ J ↪ α}
    (hd : Displays K l M) (x : I) (y : J) (hxy : K x y = 1) :
    Displays (pivot K x y) ((Equiv.swap (.inl x) (.inr y)).toEmbedding.trans l) M := by
  classical
  let τ : Equiv.Perm (I ⊕ J) := Equiv.swap (.inl x) (.inr y)
  let φ := pivotMap K x y
  have invol (v : I → F) : φ (φ v) = v := by
    ext i
    by_cases hi : i = x <;> simp [φ,pivotMap_apply,hi,add_assoc,double_zero]
  have hinj : Function.Injective φ := (show Function.LeftInverse φ φ from invol).injective
  have he : stdCols (pivot K x y) = φ ∘ stdCols K ∘ τ := by
    funext z i
    rcases z with k | j
    · by_cases hk : k = x
      · subst k
        change (Pi.single x 1 : I → F) i = φ (stdCols K (τ (.inl x))) i
        rw [show τ (.inl x) = .inr y from Equiv.swap_apply_left ..,pivotMap_apply]
        change (Pi.single x 1 : I → F) i = if i = x then K i y else K i y + K i y * K x y
        by_cases hi : i = x <;> simp [Pi.single_apply,hxy,hi,double_zero]
      have hfix : τ (.inl k) = .inl k := Equiv.swap_apply_of_ne_of_ne (fun eq ↦ hk (Sum.inl.inj eq)) Sum.inl_ne_inr
      change (Pi.single k 1 : I → F) i = φ (stdCols K (τ (.inl k))) i
      rw [hfix,pivotMap_apply]
      by_cases hi : i = x <;> simp [stdCols,Pi.single_apply,hi,Ne.symm hk,hk]
    · by_cases hj : j = y
      · subst j
        change pivot K x y i y = φ (stdCols K (τ (.inr y))) i
        rw [show τ (.inr y) = .inl x from Equiv.swap_apply_right ..,pivotMap_apply]
        by_cases hi : i = x <;> simp [pivot,stdCols,Pi.single_apply,hxy,hi]
      have hfix : τ (.inr j) = .inr j := Equiv.swap_apply_of_ne_of_ne Sum.inr_ne_inl (fun eq ↦ hj (Sum.inr.inj eq))
      change pivot K x y i j = φ (stdCols K (τ (.inr j))) i
      rw [hfix,pivotMap_apply]
      change pivot K x y i j = if i = x then K i j else K i j + K i y * K x j
      by_cases hi : i = x <;> simp [pivot,hi,hj]
  constructor
  · change M.E = range (l ∘ τ)
    rw [range_comp,τ.surjective.range_eq,image_univ,hd.1]
  intro U
  change M.Indep ((fun i ↦ l (τ i)) '' U) ↔ LinearIndepOn F (stdCols _) U
  rw [← image_image l τ U,hd.2,he,φ.linearIndepOn_iff_of_injOn hinj.injOn]
  exact ⟨fun h ↦ h.comp_of_image τ.injective.injOn,fun h ↦ h.image_of_comp τ _⟩

private def extracted (K : Matrix ((X₁ ⊕ X₂) ⊕ R) ((Y₁ ⊕ Y₂) ⊕ T) F) : Border X₁ X₂ Y₁ Y₂ R T :=
  ⟨fun x j ↦ K (.inr x) (.inl (.inl j)),fun x j ↦ K (.inr x) (.inl (.inr j)),
   fun i y ↦ K (.inl (.inl i)) (.inr y),fun i y ↦ K (.inl (.inr i)) (.inr y),
   fun x y ↦ K (.inr x) (.inr y)⟩

private lemma extracted_full {K : Matrix ((X₁ ⊕ X₂) ⊕ R) ((Y₁ ⊕ Y₂) ⊕ T) F}
    {A : Matrix X₁ Y₁ F} {D : Matrix X₂ Y₁ F} {B : Matrix X₂ Y₂ F}
    (he : ∀ i j, K (.inl i) (.inl j) = fromBlocks A 0 D B i j) :
    (extracted K).full A D B = K := by
  ext (i | i) (j | j)
  · exact (he i j).symm
  · cases i <;> rfl
  · cases j <;> rfl
  · rfl

private def leftIndex (i : X₁ ⊕ Y₁) : hostLabels X₁ X₂ Y₁ Y₂ R T :=
  i.elim (fun x ↦ .inl (.inl (.inl x))) (fun y ↦ .inr (.inl (.inl y)))

private def rightIndex (i : X₂ ⊕ Y₂) : hostLabels X₁ X₂ Y₁ Y₂ R T :=
  i.elim (fun x ↦ .inl (.inl (.inr x))) (fun y ↦ .inr (.inl (.inr y)))

private def extraIndex (i : R ⊕ T) : hostLabels X₁ X₂ Y₁ Y₂ R T :=
  i.elim (fun x ↦ .inl (.inr x)) (fun y ↦ .inr (.inr y))

private lemma chosen_left (S : Set (R ⊕ T)) (i : X₁ ⊕ Y₁) :
    leftIndex i ∈ chosenShore (X₂ := X₂) (Y₂ := Y₂) S := by
  rcases i with i | i <;> exact (chosen_mem S _).mpr trivial

private lemma chosen_right (S : Set (R ⊕ T)) (i : X₂ ⊕ Y₂) :
    rightIndex i ∉ chosenShore (X₁ := X₁) (Y₁ := Y₁) S := by
  rcases i with i | i <;> exact fun h ↦ (chosen_mem S _).mp h

private lemma chosen_extra (S : Set (R ⊕ T)) (i : R ⊕ T) :
    extraIndex i ∈ chosenShore (X₁ := X₁) (X₂ := X₂) (Y₁ := Y₁) (Y₂ := Y₂) S ↔ i ∈ S := by
  rcases i with i | i <;> exact chosen_mem S _

private lemma left_range (l : hostLabels X₁ X₂ Y₁ Y₂ R T ↪ α) :
    firstShore ((oldLabels R T).trans l) = range (l ∘ leftIndex) := by
  ext z
  constructor
  · rintro (⟨i,rfl⟩ | ⟨j,rfl⟩)
    · exact ⟨.inl i,rfl⟩
    · exact ⟨.inr j,rfl⟩
  rintro ⟨i,rfl⟩
  rcases i with i | j
  · exact Or.inl ⟨i,rfl⟩
  · exact Or.inr ⟨j,rfl⟩

private lemma right_range (l : hostLabels X₁ X₂ Y₁ Y₂ R T ↪ α) :
    shore₂ ((oldLabels R T).trans l) = range (l ∘ rightIndex) := by
  ext z
  constructor
  · rintro (⟨i,rfl⟩ | ⟨j,rfl⟩)
    · exact ⟨.inl i,rfl⟩
    · exact ⟨.inr j,rfl⟩
  rintro ⟨i,rfl⟩
  rcases i with i | j
  · exact Or.inl ⟨i,rfl⟩
  · exact Or.inr ⟨j,rfl⟩

/-- Exchange one original first-shore label with a forced first-shore label.
Any cut solving the new display would still separate the two original shores. -/
private theorem bad_after_swap [Fintype X₁] [Fintype X₂] [Fintype Y₁] [Fintype Y₂]
    [Fintype R] [Fintype T] {A : Matrix X₁ Y₁ F} {D : Matrix X₂ Y₁ F} {B : Matrix X₂ Y₂ F}
    {b b' : Border X₁ X₂ Y₁ Y₂ R T} {l l' : hostLabels X₁ X₂ Y₁ Y₂ R T ↪ α}
    (hd : Displays (b.full A D B) l M) (hd' : Displays (b'.full A D B) l' M) (hbad : ¬ b.good D)
    (i : X₁ ⊕ Y₁) (z : R ⊕ T) (hsrc : b'.source D z)
    (hl : ∀ a, l' a = l (Equiv.swap (leftIndex i) (extraIndex z) a)) : ¬ b'.good D := by
  classical
  rintro ⟨S,hS⟩
  have hz := (chosen_extra (X₁ := X₁) (X₂ := X₂) (Y₁ := Y₁) (Y₂ := Y₂) S z).mpr (hS.1 hsrc)
  have hsub : l' '' chosenShore S ⊆ M.E := hd'.1 ▸ image_subset_range ..
  apply hbad
  apply (good_iff_hasCut b l hd).mpr
  refine ⟨l' '' chosenShore S,hsub,?_,?_,
    (border_cut_rank b' l' hd' _ _).mpr ((closed_iff_conditions b' D S).mp hS)⟩
  · rw [left_range]
    rintro _ ⟨j,rfl⟩
    by_cases h : leftIndex (X₂ := X₂) (Y₂ := Y₂) (R := R) (T := T) j = leftIndex i
    · exact ⟨extraIndex z,hz,by rw [hl,Equiv.swap_apply_right]; exact congrArg l h.symm⟩
    have hne : leftIndex (X₂ := X₂) (Y₂ := Y₂) j ≠ extraIndex z := by
      rcases j with j | j <;> rcases z with z | z <;> simp [leftIndex,extraIndex]
    exact ⟨leftIndex j,chosen_left S j,by rw [hl,Equiv.swap_apply_of_ne_of_ne h hne]; rfl⟩
  · rw [right_range]
    rintro _ ⟨j,rfl⟩
    have hji : rightIndex (X₁ := X₁) (Y₁ := Y₁) (R := R) (T := T) j ≠ leftIndex i := by
      rcases j with j | j <;> rcases i with i | i <;> simp [rightIndex,leftIndex]
    have hjz : rightIndex (X₁ := X₁) (Y₁ := Y₁) j ≠ extraIndex z := by
      rcases j with j | j <;> rcases z with z | z <;> simp [rightIndex,extraIndex]
    have hfix : l' (rightIndex j) = l (rightIndex j) := by rw [hl,Equiv.swap_apply_of_ne_of_ne hji hjz]
    refine ⟨hd.1 ▸ mem_range_self _,?_⟩
    rintro ⟨w,hw,he⟩
    have h : w = rightIndex j := l'.injective (he.trans hfix.symm)
    exact chosen_right S j (h ▸ hw)

section Exchanges

variable [Fintype X₁] [Fintype X₂] [Fintype Y₁] [Fintype Y₂] [Fintype R] [Fintype T]
variable {A : Matrix X₁ Y₁ F} {D : Matrix X₂ Y₁ F} {B : Matrix X₂ Y₂ F}
variable {b : Border X₁ X₂ Y₁ Y₂ R T} {l : hostLabels X₁ X₂ Y₁ Y₂ R T ↪ α} {C : Set (Matroid α)}

private theorem exchange_contradiction (hC : ClosedBinaryClass C) (hm : M ∈ C)
    (hmin : MinimalHost C A D B M) (hd : Displays (b.full A D B) l M) (hbad : ¬ b.good D)
    {K : Matrix ((X₁ ⊕ X₂) ⊕ R) ((Y₁ ⊕ Y₂) ⊕ T) F}
    {l' : hostLabels X₁ X₂ Y₁ Y₂ R T ↪ α} (hK : Displays K l' M)
    (hroot : ∀ i j, K (.inl i) (.inl j) = fromBlocks A 0 D B i j)
    (i : X₁ ⊕ Y₁) (z w : R ⊕ T) (hne : z ≠ w)
    (hz : (extracted K).source D z) (hw : (extracted K).source D w)
    (hl : ∀ a, l' a = l (Equiv.swap (leftIndex i) (extraIndex z) a)) : False := by
  rw [← extracted_full hroot] at hK
  have hbad' := bad_after_swap hd hK hbad i z hz hl
  exact hne (sources_equal (goodOff_of_minimal hC hm hmin hK) hbad' hz hw)

private theorem caseOne_row (hC : ClosedBinaryClass C) (hm : M ∈ C)
    (hmin : MinimalHost C A D B M) (hd : Displays (b.full A D B) l M) (hbad : ¬ b.good D)
    (x : R) (y : T) (he : b.e.row x ∉ span F (range D.row)) (hf : b.f.row x = 0)
    (ha : b.a x y ≠ 0) (i : X₁) (hi : b.e.row x = A.row i) : False := by
  classical
  let r : Equiv.Perm ((X₁ ⊕ X₂) ⊕ R) := Equiv.swap (.inl (.inl i)) (.inr x)
  let t := Equiv.refl ((Y₁ ⊕ Y₂) ⊕ T)
  let K := (b.full A D B).submatrix r t
  apply exchange_contradiction hC hm hmin hd hbad (displays_reindex r t hd) _ (.inl i) (.inl x)
    (.inr y) Sum.inl_ne_inr
  · change (fun j ↦ b.full A D B (r (.inr x)) (.inl (.inl j))) ∉ _
    rw [show r (.inr x) = .inl (.inl i) from Equiv.swap_apply_right ..]
    change A.row i ∉ _
    rwa [← hi]
  · intro h
    have h' := congrFun h i
    change b.full A D B (r (.inl (.inl i))) (.inr y) = 0 at h'
    rw [show r (.inl (.inl i)) = .inr x from Equiv.swap_apply_left ..] at h'
    exact ha h'
  · intro a
    apply congrArg l
    exact DFunLike.congr_fun (Equiv.Perm.sumCongr_swap_refl (β := (Y₁ ⊕ Y₂) ⊕ T) (.inl (.inl i)) (.inr x)) a
  · rintro (k | k) j
    · by_cases hk : k = i
      · subst k
        change b.full A D B (r (.inl (.inl i))) (.inl j) = _
        rw [show r (.inl (.inl i)) = .inr x from Equiv.swap_apply_left ..]
        rcases j with j | j
        · exact congrFun hi j
        · exact congrFun hf j
      change b.full A D B (r (.inl (.inl k))) (.inl j) = _
      rw [show r (.inl (.inl k)) = .inl (.inl k) from
        Equiv.swap_apply_of_ne_of_ne (by simpa using hk) Sum.inl_ne_inr]
      rfl
    change b.full A D B (r (.inl (.inr k))) (.inl j) = _
    rw [show r (.inl (.inr k)) = .inl (.inr k) from
      Equiv.swap_apply_of_ne_of_ne (by simp) Sum.inl_ne_inr]
    rfl

private theorem caseOne_unit (hC : ClosedBinaryClass C) (hm : M ∈ C)
    (hmin : MinimalHost C A D B M) (hd : Displays (b.full A D B) l M) (hbad : ¬ b.good D)
    (x : R) (y : T) (he : b.e.row x ∉ span F (range D.row)) (hf : b.f.row x = 0)
    (hg : b.g.col y = 0) (ha : b.a x y = 1) (j : Y₁) (hj : A.col j ≠ 0)
    (hu : b.e.row x = Pi.single j 1) : False := by
  classical
  let L := b.full A D B
  let p : (X₁ ⊕ X₂) ⊕ R := .inr x
  let q : (Y₁ ⊕ Y₂) ⊕ T := .inl (.inl j)
  have hpq : L p q = 1 := by simpa [L,p,q,Border.full,Pi.single_apply] using congrFun hu j
  have hrow : ∀ k : Y₁ ⊕ Y₂, k ≠ .inl j → L p (.inl k) = 0 := by
    rintro (k | k) h
    · have h' : k ≠ j := by simpa using h
      change b.e x k = 0
      simpa [Pi.single_apply,h'] using congrFun hu k
    exact congrFun hf k
  apply exchange_contradiction hC hm hmin hd hbad (display_pivot hd p q hpq) _ (.inr j) (.inl x)
    (.inr y) Sum.inl_ne_inr
  · change (fun k ↦ pivot L p q p (.inl (.inl k))) ∉ _
    simp only [pivot,true_or,if_true]
    exact he
  · intro hg'
    apply hj
    funext i
    have hi := congrFun hg' i
    change pivot L p q (.inl (.inl i)) (.inr y) = 0 at hi
    have h0 : L (.inl (.inl i)) (.inr y) = 0 := congrFun hg i
    have h1 : L p (.inr y) = 1 := ha
    change L (.inl (.inl i)) q = 0
    show L (.inl (.inl i)) q = 0
    simpa only [pivot,show (.inl (.inl i) : (X₁ ⊕ X₂) ⊕ R) ≠ p from Sum.inl_ne_inr,
        show (.inr y : (Y₁ ⊕ Y₂) ⊕ T) ≠ q from Sum.inr_ne_inl,false_or,if_false,
        h0,h1,mul_one,zero_add] using hi
  · intro a
    apply congrArg l
    simp only [Equiv.coe_toEmbedding,leftIndex,extraIndex,Sum.elim_inr,Sum.elim_inl,p,q,Equiv.swap_apply_def]
    split_ifs <;> grind
  · intro i k
    by_cases h : k = .inl j
    · subst k
      simp [pivot,q,L,Border.full,p]
    change pivot L p q (.inl i) (.inl k) = L (.inl i) (.inl k)
    simp only [pivot,show (.inl i : (X₁ ⊕ X₂) ⊕ R) ≠ p from Sum.inl_ne_inr,
      show (.inl k : (Y₁ ⊕ Y₂) ⊕ T) ≠ q from fun eq ↦ h (Sum.inl.inj eq),hrow k h,false_or,if_false,mul_zero,add_zero]

private lemma predictor_at_col (D : Matrix X₂ Y₁ F) (e : Y₁ → F) (he : e ∈ span F (range D.row))
    (j : Y₁) : predictor D (D.col j) e = e j := by
  apply LinearMap.eqOn_span (g := LinearMap.proj j) _ he
  rintro _ ⟨i,rfl⟩
  exact predictor_row D (subset_span (mem_range_self j)) i

private lemma predictor_at_zero (D : Matrix X₂ Y₁ F) (e : Y₁ → F) (he : e ∈ span F (range D.row)) :
    predictor D 0 e = 0 := by
  apply LinearMap.eqOn_span (g := (0 : (Y₁ → F) →ₗ[F] F)) _ he
  rintro _ ⟨i,rfl⟩
  exact predictor_row D (zero_mem _) i

private lemma rowspan_determined (D : Matrix X₂ Y₁ F) {e e' : Y₁ → F} (he : e ∈ span F (range D.row))
    (he' : e' ∈ span F (range D.row)) (j : Y₁) (hj : D.col j ∈ span F (D.col '' {j}ᶜ))
    (hag : ∀ k ≠ j, e k = e' k) : e j = e' j := by
  obtain ⟨f,hf⟩ := predicts D.transpose he
  obtain ⟨g,hg⟩ := predicts D.transpose he'
  rw [← hf j,← hg j]
  apply LinearMap.eqOn_span _ hj
  rintro _ ⟨k,hk,rfl⟩
  exact (hf k).trans ((hag k hk).trans (hg k).symm)

private theorem caseTwo_col (hC : ClosedBinaryClass C) (hm : M ∈ C)
    (hmin : MinimalHost C A D B M) (hd : Displays (b.full A D B) l M) (hbad : ¬ b.good D)
    (x : R) (y : T) (hg : b.g.col y ≠ 0) (he : b.e.row x ∈ span F (range D.row))
    (ha : b.a x y ≠ predictor D (b.h.col y) (b.e.row x)) (j : Y₁)
    (hj : D.col j ∈ span F (D.col '' {j}ᶜ))
    (hgj : b.g.col y = A.col j) (hhj : b.h.col y = D.col j) : False := by
  classical
  let t : Equiv.Perm ((Y₁ ⊕ Y₂) ⊕ T) := Equiv.swap (.inl (.inl j)) (.inr y)
  let r := Equiv.refl ((X₁ ⊕ X₂) ⊕ R)
  let L := b.full A D B
  let e' : Y₁ → F := fun k ↦ L (.inr x) (t (.inl (.inl k)))
  have ht : t (.inl (.inl j)) = .inr y := Equiv.swap_apply_left ..
  have ht' : t (.inr y) = .inl (.inl j) := Equiv.swap_apply_right ..
  have hfix (k : Y₁) (hk : k ≠ j) : t (.inl (.inl k)) = .inl (.inl k) :=
    Equiv.swap_apply_of_ne_of_ne (by simpa using hk) Sum.inl_ne_inr
  apply exchange_contradiction hC hm hmin hd hbad (displays_reindex r t hd) _ (.inr j) (.inr y)
    (.inl x) Sum.inr_ne_inl
  · change (fun i ↦ L (.inl (.inl i)) (t (.inr y))) ≠ _
    rw [ht']
    change A.col j ≠ _
    rwa [← hgj]
  · intro he'
    have hs := rowspan_determined D he (e' := e') he' j hj (by
      intro k hk
      simp only [e',hfix k hk]
      rfl)
    change b.e x j = L (.inr x) (t (.inl (.inl j))) at hs
    rw [ht] at hs
    rw [hhj,predictor_at_col D _ he] at ha
    exact ha hs.symm
  · intro a
    apply congrArg l
    exact DFunLike.congr_fun (Equiv.Perm.sumCongr_refl_swap (α := (X₁ ⊕ X₂) ⊕ R) (.inl (.inl j)) (.inr y)) a
  · rintro i (k | k)
    · by_cases hk : k = j
      · subst k
        change L (.inl i) (t (.inl (.inl j))) = _
        rw [ht]
        rcases i with i | i
        · exact congrFun hgj i
        · exact congrFun hhj i
      change L (.inl i) (t (.inl (.inl k))) = _
      rw [hfix k hk]
      rfl
    change L (.inl i) (t (.inl (.inr k))) = _
    rw [show t (.inl (.inr k)) = .inl (.inr k) from
      Equiv.swap_apply_of_ne_of_ne (by simp) Sum.inl_ne_inr]
    rfl

private theorem caseTwo_unit (hC : ClosedBinaryClass C) (hm : M ∈ C)
    (hmin : MinimalHost C A D B M) (hd : Displays (b.full A D B) l M) (hbad : ¬ b.good D)
    (x : R) (y : T) (hg : b.g.col y ≠ 0) (he : b.e.row x ∈ span F (range D.row))
    (ha : b.a x y ≠ predictor D (b.h.col y) (b.e.row x)) (i : X₁)
    (hi : A.row i ∉ span F (range D.row))
    (hgi : b.g.col y = Pi.single i 1) (hhi : b.h.col y = 0) : False := by
  classical
  let L := b.full A D B
  let p : (X₁ ⊕ X₂) ⊕ R := .inl (.inl i)
  let q : (Y₁ ⊕ Y₂) ⊕ T := .inr y
  have hpq : L p q = 1 := by
    change b.g i y = 1
    simpa using congrFun hgi i
  have hcol : ∀ k : X₁ ⊕ X₂, k ≠ .inl i → L (.inl k) q = 0 := by
    rintro (k | k) h
    · have h' : k ≠ i := by simpa using h
      change b.g k y = 0
      simpa [Pi.single_apply,h'] using congrFun hgi k
    exact congrFun hhi k
  rw [hhi,predictor_at_zero D _ he] at ha
  have h1 : L (.inr x) q = 1 := (by decide : ∀ a : F, a ≠ 0 → a = 1) _ ha
  apply exchange_contradiction hC hm hmin hd hbad (display_pivot hd p q hpq) _ (.inl i) (.inr y)
    (.inl x) Sum.inr_ne_inl
  · change (fun k ↦ pivot L p q (.inl (.inl k)) q) ≠ _
    simp only [pivot,or_true,if_true]
    exact hg
  · intro h
    have heq : (extracted (pivot L p q)).e.row x = b.e.row x + A.row i := by
      funext k
      change pivot L p q (.inr x) (.inl (.inl k)) = L (.inr x) (.inl (.inl k)) + L p (.inl (.inl k))
      simp only [pivot,show (.inr x : (X₁ ⊕ X₂) ⊕ R) ≠ p from Sum.inr_ne_inl,
        show (.inl (.inl k) : (Y₁ ⊕ Y₂) ⊕ T) ≠ q from Sum.inl_ne_inr,false_or,if_false,h1,one_mul]
    change (extracted (pivot L p q)).e.row x ∈ _ at h
    rw [heq] at h
    exact hi ((add_mem_cancel_left he).mp h)
  · intro a
    apply congrArg l
    simp only [Equiv.coe_toEmbedding,leftIndex,extraIndex,Sum.elim_inr,Sum.elim_inl,p,q,Equiv.swap_apply_def]
    split_ifs <;> rfl
  · intro k j
    by_cases h : k = .inl i
    · subst k
      simp [pivot,p,L,Border.full]
    change pivot L p q (.inl k) (.inl j) = L (.inl k) (.inl j)
    simp only [pivot,show (.inl k : (X₁ ⊕ X₂) ⊕ R) ≠ p from fun eq ↦ h (Sum.inl.inj eq),
      show (.inl j : (Y₁ ⊕ Y₂) ⊕ T) ≠ q from Sum.inl_ne_inr,hcol k h,false_or,if_false,zero_mul,add_zero]

private theorem minimal_obstruction (hC : ClosedBinaryClass C) (hm : M ∈ C)
    (hmin : MinimalHost C A D B M) (hd : Displays (b.full A D B) l M) (hbad : ¬ b.good D)
    (hex : ExcludesObstructions C A D B) : False := by
  classical
  have had : AdmitsDisplay C (b.full A D B) := ⟨M,hm,l,hd⟩
  have hoff := goodOff_of_minimal hC hm hmin hd
  have hsep := sources_miss_sinks hC (b := b) had hex
  have hnon := border_nonzero hC hm hmin hd hbad
  obtain ⟨u,v,hu,hedge,hv⟩ := source_edge_of_failure hoff hbad hsep
  rcases u with x | y <;> rcases v with x' | y'
  · exact hedge.elim
  · have hf : b.f.row x = 0 := by_contra (hsep _ hu)
    have hg : b.g.col y' = 0 := by_contra hv
    have ha : b.a x y' = 1 := (by decide : ∀ a : F, a ≠ 0 → a = 1) _ hedge
    apply hex.2.2 _ _ _ _ _ (.inl _) (obstruction_pair hC (b := b) had x y')
    exact ⟨hu,hf,hg,hnon.2 _ hg,ha,caseOne_row hC hm hmin hd hbad x y' hu hf hedge,
      caseOne_unit hC hm hmin hd hbad x y' hu hf hg ha⟩
  · have hh : b.h.col y ∈ span F (range D.col) := by_contra (hsep _ hu)
    have he : b.e.row x' ∈ span F (range D.row) := by_contra hv
    apply hex.2.2 _ _ _ _ _ (.inr _) (obstruction_pair hC (b := b) had x' y)
    refine ⟨hu,hh,he,fun hf hz ↦ hnon.1 _ hz hf,?_,?_,?_⟩
    · intro h
      exact hedge (((rowspace_append D (replicateCol Unit (b.h.col y)) (fun _ ↦ hh) _ _).mp h).2 ())
    · intro j hj eq
      apply caseTwo_col hC hm hmin hd hbad x' y hu he hedge j hj
      · exact funext fun i ↦ congrFun eq (.inl i)
      · exact funext fun i ↦ congrFun eq (.inr i)
    · intro i hi eq
      apply caseTwo_unit hC hm hmin hd hbad x' y hu he hedge i hi
      · funext k
        have h := congrFun eq (.inl k)
        change b.g k y = (Pi.single (.inl i : X₁ ⊕ X₂) 1 : X₁ ⊕ X₂ → F) (.inl k) at h
        simpa [Pi.single_apply] using h
      · funext k
        have h := congrFun eq (.inr k)
        change b.h k y = (Pi.single (.inl i : X₁ ⊕ X₂) 1 : X₁ ⊕ X₂ → F) (.inr k) at h
        simpa [Pi.single_apply] using h
  · exact hedge.elim

end Exchanges

private theorem cut_of_exclusions [Fintype X₁] [Fintype X₂] [Fintype Y₁] [Fintype Y₂]
    {A : Matrix X₁ Y₁ F} {D : Matrix X₂ Y₁ F} {B : Matrix X₂ Y₂ F} {C : Set (Matroid α)}
    (hC : ClosedBinaryClass C) (hex : ExcludesObstructions C A D B) (hm : M ∈ C)
    (hN : N.IsMinor M) {l : (X₁ ⊕ X₂) ⊕ (Y₁ ⊕ Y₂) ↪ α} (hd : Displays (fromBlocks A 0 D B) l N) :
    HasCut M (firstShore l) (shore₂ l) D.rank := by
  obtain ⟨R,T,b,lab,hb,hl⟩ := border_of_minor (hC M hm).1 hN hd
  have := finite_display_rows lab
  have := finite_display_cols lab
  have : Finite R := Finite.of_injective (Sum.inr : R → (X₁ ⊕ X₂) ⊕ R) Sum.inr_injective
  have : Finite T := Finite.of_injective (Sum.inr : T → (Y₁ ⊕ Y₂) ⊕ T) Sum.inr_injective
  letI := Fintype.ofFinite R
  letI := Fintype.ofFinite T
  suffices hg : b.good D from hl ▸ (good_iff_hasCut b lab hb).mp hg
  by_contra hbad
  obtain ⟨H,hH,⟨U,V,c,f,hf,hc⟩,hmin⟩ := minimal_copy hm (show BadHost A D B M from ⟨R,T,b,lab,hb,hbad⟩)
  have := finite_display_rows f
  have := finite_display_cols f
  have : Finite U := Finite.of_injective (Sum.inr : U → (X₁ ⊕ X₂) ⊕ U) Sum.inr_injective
  have : Finite V := Finite.of_injective (Sum.inr : V → (Y₁ ⊕ Y₂) ⊕ V) Sum.inr_injective
  letI := Fintype.ofFinite U
  letI := Fintype.ofFinite V
  exact minimal_obstruction hC hH hmin hf hc hex

/-- Truemper 6.3.24, with both shores traced on the given labelled minor. -/
theorem inducedSeparationCriterion {C : Set (Matroid α)} (hC : ClosedBinaryClass C) :
    InducedSeparationCriterion C := by
  intro n₁ n₂ m₁ m₂ A D B hex M hm N hN l hd he
  apply (induces_iff_cut hN he).mpr
  have hcut := cut_of_exclusions hC hex hm hN hd
  have hr := connectivity_firstShore A D B l hd
  have hh := he.2
  rw [show 2 = D.rank by omega,hd.1,otherShore]
  exact hcut

end Borders

section Connectivity

open Matrix Submodule
local notation "F" => ZMod 2

private def SmallIndep (M : Matroid α) := ∀ S ⊆ M.E, S.ncard ≤ 2 → M.Indep S

private theorem connected_dual (M : Matroid α) (k : ℕ) : KConnected k M.dual ↔ KConnected k M := by
  have hh (j : ℕ) (S : Set α) : IsSeparation j M.dual S ↔ IsSeparation j M S := by
    unfold IsSeparation
    simp only [Matroid.dual_ground,and_congr_right_iff]
    intro hs _ _
    rw [connectivity_dual M hs]
  simp only [KConnected,hh]

private lemma rank_le_size (M : Matroid α) (S : Set α) : rank M S ≤ S.ncard := by
  rw [← Nat.cast_le (α := ℕ∞),cast_rank,S.toFinite.cast_ncard_eq]
  exact M.eRk_le_encard S

private lemma conn_rank_sum (M : Matroid α) {S : Set α} (hs : S ⊆ M.E) :
    connectivity M S + S.ncard = rank M S + rank M.dual S := by
  have := rank_ground_le M hs
  have := rank_dual M hs
  unfold connectivity
  omega

private lemma small_indep_of_connected (hm : KConnected 3 M) (hn : 4 ≤ M.E.ncard) : SmallIndep M := by
  intro S hS hcard
  have hcs := ncard_sdiff_add_ncard_of_subset hS
  have hlo : S.ncard ≤ connectivity M S :=
    le_of_not_gt (fun h ↦ hm S.ncard (by omega) S ⟨hS,le_rfl,by omega,h⟩)
  have := rank_mono M (sdiff_subset (s := M.E) (t := S))
  have := rank_ground_le M hS
  have := rank_le_size M S
  unfold connectivity at hlo
  exact indep_iff_rank.mpr (by omega)

private theorem short_shore {j : ℕ} {S : Set α} (hm : IsSeparation j M S) (hj : j < 3)
    (hN : N.IsMinor M) (hn : KConnected 3 N) :
    ∃ T, IsSeparation j M T ∧ T.ncard < j + (M.E \ N.E).ncard := by
  let X := S ∩ N.E
  let Y := (M.E \ S) ∩ N.E
  have heq : N.E \ X = Y := by ext i; simp only [X,Y,mem_sdiff,mem_inter_iff]; grind [hN.subset]
  have ht : IsSeparation j M (M.E \ S) := by
    refine ⟨sdiff_subset,hm.2.2.1,?_,?_⟩
    · rw [sdiff_sdiff_cancel_left hm.1]
      exact hm.2.1
    · rw [(connectivityLaws M S hm.1).1]
      exact hm.2.2.2
  have hsmall {U : Set α} (hU : U ⊆ M.E) (hh : (U ∩ N.E).ncard < j) :
      U.ncard < j + (M.E \ N.E).ncard := by
    have := ncard_inter_add_ncard_sdiff_eq_ncard U N.E
    have := ncard_le_ncard (show U \ N.E ⊆ M.E \ N.E from fun _ h ↦ ⟨hU h.1,h.2⟩)
    omega
  by_cases hx : X.ncard < j
  · exact ⟨S,hm,hsmall hm.1 hx⟩
  by_cases hy : Y.ncard < j
  · exact ⟨_,ht,hsmall ht.1 hy⟩
  have hle := (minorLaws M).2.2 N hN S hm.1
  exact (hn j hj X ⟨inter_subset_right,by omega,heq ▸ le_of_not_gt hy,lt_of_le_of_lt hle hm.2.2.2⟩).elim

private theorem connected_one_extra (hs : SmallIndep M) (hd : SmallIndep M.dual)
    (hN : N.IsMinor M) (hn : KConnected 3 N) (hsize : (M.E \ N.E).ncard ≤ 1) : KConnected 3 M := by
  intro j hj S hS
  obtain ⟨T,hT,hc⟩ := short_shore hS hj hN hn
  have hle : T.ncard ≤ 2 := by omega
  have h := conn_rank_sum M hT.1
  rw [indep_iff_rank.mp (hs T hT.1 hle),indep_iff_rank.mp (hd T hT.1 hle)] at h
  have := hT.2.1
  have := hT.2.2.2
  omega

private def SimpleCols {I J : Type} (K : Matrix I J F) :=
  Function.Injective (stdCols K) ∧ ∀ z, stdCols K z ≠ 0

private lemma simple_of_small {I J : Type} {K : Matrix I J F} {l : I ⊕ J ↪ α}
    (hd : Displays K l M) (hs : SmallIndep M) : SimpleCols K := by
  have hi {U : Set (I ⊕ J)} (hu : U.ncard ≤ 2) : LinearIndepOn F (stdCols K) U :=
    (hd.2 U).mp (hs _ (hd.1 ▸ image_subset_range ..) (l.injective.injOn.ncard_image ▸ hu))
  constructor
  · intro i j he
    by_contra hne
    exact hne ((hi (ncard_pair hne).le).injOn (mem_insert i {j}) (by simp) he)
  · exact fun z ↦ (hi (show ({z} : Set (I ⊕ J)).ncard ≤ 2 by simp)).ne_zero rfl

private lemma small_of_simple {I J : Type} {K : Matrix I J F} {l : I ⊕ J ↪ α}
    (hd : Displays K l M) (hs : SimpleCols K) : SmallIndep M := by
  have : Finite (I ⊕ J) := Finite.of_injective l l.injective
  intro S hS hcard
  obtain ⟨U,_,rfl⟩ := subset_image_iff.mp (show S ⊆ l '' univ by simpa [hd.1] using hS)
  rw [l.injective.injOn.ncard_image] at hcard
  apply (hd.2 U).mpr
  change LinearIndepOn F (stdCols K) U
  by_cases heq : U.ncard = 2
  · obtain ⟨x,y,hxy,rfl⟩ := ncard_eq_two.mp heq
    rw [linearIndepOn_pair_iff _ hxy (hs.2 x)]
    intro c
    rcases (by decide : ∀ c : F, c = 0 ∨ c = 1) c with rfl | rfl
    · simpa using (hs.2 y).symm
    · simpa using fun h ↦ hxy (hs.1 h)
  rcases (ncard_le_one_iff_eq (toFinite U)).mp (by omega) with rfl | ⟨i,rfl⟩
  · exact linearIndepOn_empty ..
  · exact LinearIndepOn.singleton (hs.2 i)

private lemma simple_append_col {I J : Type} {K : Matrix I J F} (hs : SimpleCols K) (v : I → F)
    (hv : v ≠ 0) (hf : ∀ z, v ≠ stdCols K z) : SimpleCols (fromCols K (replicateCol Unit v)) := by
  let H := fromCols K (replicateCol Unit v)
  let z : I ⊕ (J ⊕ Unit) := .inr (.inr ())
  have hcases (a : I ⊕ (J ⊕ Unit)) : (∃ i, a = colOld i) ∨ a = z := by
    rcases a with i | j | u
    · exact Or.inl ⟨.inl i,rfl⟩
    · exact Or.inl ⟨.inr j,rfl⟩
    · exact Or.inr rfl
  have hold (a : I ⊕ J) : stdCols H (colOld a) = stdCols K a := by cases a <;> rfl
  constructor
  · intro a b eq
    rcases hcases a with ⟨i,rfl⟩ | rfl <;> rcases hcases b with ⟨j,rfl⟩ | rfl
    · exact congrArg colOld (hs.1 ((hold i).symm.trans (eq.trans (hold j))))
    · exact (hf i (eq.symm.trans (hold i))).elim
    · exact (hf j (eq.trans (hold j))).elim
    · rfl
  intro a
  rcases hcases a with ⟨i,rfl⟩ | rfl
  · exact hold i ▸ hs.2 i
  · exact hv

/-- Adding a coordinate to all the old columns and the corresponding
identity column preserves simplicity. Projection recovers the old columns. -/
private lemma simple_append_row {I J : Type} {K : Matrix I J F} (hs : SimpleCols K)
    (v : Unit → J → F) : SimpleCols (fromRows K v) := by
  let H := fromRows K v
  let p := projection (Sum.inl : I → I ⊕ Unit)
  let z : (I ⊕ Unit) ⊕ J := .inl (.inr ())
  have hcases (a : (I ⊕ Unit) ⊕ J) : (∃ i, a = rowOld i) ∨ a = z := by
    rcases a with i | j
    · rcases i with i | u
      · exact Or.inl ⟨.inl i,rfl⟩
      · exact Or.inr rfl
    · exact Or.inl ⟨.inr j,rfl⟩
  have hold (a : I ⊕ J) : p (stdCols H (rowOld a)) = stdCols K a := by
    rcases a with i | j
    · ext k
      simp [p,projection,stdCols,H,rowOld,Pi.single_apply,Sum.elim_inl]
    · rfl
  have hz : p (stdCols H z) = 0 := by
    ext k
    simp [p,projection,stdCols,z,Pi.single_apply,Sum.elim_inl]
  have hn : stdCols H z ≠ 0 := by
    intro h
    have h' := congrFun h (.inr ())
    simpa [stdCols,z,Pi.single_apply] using h'
  constructor
  · intro a b eq
    have eq' := congrArg p eq
    rcases hcases a with ⟨i,rfl⟩ | rfl <;> rcases hcases b with ⟨j,rfl⟩ | rfl
    · exact congrArg rowOld (hs.1 ((hold i).symm.trans (eq'.trans (hold j))))
    · exact (hs.2 i ((hold i).symm.trans (eq'.trans hz))).elim
    · exact (hs.2 j ((hold j).symm.trans (eq'.symm.trans hz))).elim
    · rfl
  intro a h
  rcases hcases a with ⟨i,rfl⟩ | rfl
  · exact hs.2 i ((hold i).symm.trans ((congrArg p h).trans p.map_zero))
  · exact hn h

private theorem connected_append_col {I J : Type} [Fintype I] [Fintype J]
    {K : Matrix I J F} {l : I ⊕ (J ⊕ Unit) ↪ α} (v : I → F)
    (hd : Displays (fromCols K (replicateCol Unit v)) l M)
    (hn : KConnected 3 (M.delete {l (.inr (.inr ())) }))
    (hc : 4 ≤ (M.delete {l (.inr (.inr ())) }).E.ncard)
    (hv : v ≠ 0) (hf : ∀ z, v ≠ stdCols K z) : KConnected 3 M := by
  let z := l (.inr (.inr ()))
  have hN := display_delete_col hd
  have hs := simple_of_small hN (small_indep_of_connected hn hc)
  have hs' := simple_of_small (display_dual hN)
    (small_indep_of_connected ((connected_dual _ 3).mpr hn) hc)
  have hdual := display_dual hd
  have ht : (fromCols K (replicateCol Unit v)).transpose = fromRows K.transpose (replicateRow Unit v) := by
    ext i j
    cases i <;> rfl
  rw [ht] at hdual
  apply connected_one_extra (small_of_simple hd (simple_append_col hs v hv hf))
    (small_of_simple hdual (simple_append_row hs' _)) (show (M.delete {z}).IsMinor M from ⟨∅,{z},by simp⟩) hn
  change (M.E \ (M.E \ {z})).ncard ≤ 1
  exact (ncard_le_ncard (show M.E \ (M.E \ {z}) ⊆ {z} by grind)).trans (by simp)

end Connectivity

section AdaptedBasis

open Matrix Submodule
local notation "F" => ZMod 2
variable {I J : Type} [Fintype I] [Fintype J]

private lemma display_rank {K : Matrix I J F} {l : I ⊕ J ↪ α} (hd : Displays K l M) (U : Set (I ⊕ J)) :
    rank M (l '' U) = Module.finrank F (span F (stdCols K '' U)) := by
  obtain rfl := (displays_iff K l).mp hd
  rw [show rank ((model K).mapEmbedding l) (l '' U) = rank (model K) U from
    congrArg ENat.toNat ((model K).eRk_map l.injective.injOn (by simp [model_ground]))]
  exact rank_vectors (fun I _ ↦ model_indep K I) (by simp [model_ground])

private lemma display_closure {K : Matrix I J F} {l : I ⊕ J ↪ α} (hd : Displays K l M) (U : Set (I ⊕ J))
    (z : I ⊕ J) : l z ∈ M.closure (l '' U) ↔ stdCols K z ∈ span F (stdCols K '' U) := by
  let X := l '' U
  let V := span F (stdCols K '' U)
  let W := span F (stdCols K '' insert z U)
  have hz : l z ∈ M.E := hd.1 ▸ mem_range_self _
  have hX : X ⊆ M.E := hd.1 ▸ image_subset_range ..
  have hVW : V ≤ W := span_mono (image_mono (subset_insert ..))
  have heq : l z ∈ M.closure X ↔ rank M (insert (l z) X) = rank M X := by
    constructor
    · intro h
      apply le_antisymm _ (rank_mono M (subset_insert ..))
      have h' := rank_mono M (insert_subset h (M.subset_closure X hX))
      simpa [GroupOptimization.BinaryMatroids.rank,Matroid.eRk_closure_eq] using h'
    intro h
    have he := (M.isRkFinite_set X).closure_eq_closure_of_subset_of_eRk_ge_eRk (subset_insert (l z) X)
      (show M.eRk (insert (l z) X) ≤ M.eRk X by rw [← cast_rank,← cast_rank,h])
    rw [he]
    exact M.subset_closure _ (insert_subset hz hX) (mem_insert ..)
  rw [heq,show insert (l z) X = l '' insert z U from (image_insert_eq ..).symm,display_rank hd,display_rank hd]
  constructor
  · intro h
    have hh : V = W := Submodule.eq_of_le_of_finrank_le hVW h.le
    apply (hh.symm ▸ (subset_span (mem_image_of_mem (stdCols K) (mem_insert z U))) : stdCols K z ∈ V)
  intro h
  rw [image_insert_eq,span_insert_eq_span h]

/-- A basis for the second shore, extended to a basis of the full matroid,
gives the zero upper-right block in Truemper's display. -/
private theorem adapted_display (hb : Binary M) {S : Set α} (hS : S ⊆ M.E) :
    ∃ (X₁ X₂ Y₁ Y₂ : Type) (A : Matrix X₁ Y₁ F) (D : Matrix X₂ Y₁ F) (B : Matrix X₂ Y₂ F)
      (l : (X₁ ⊕ X₂) ⊕ (Y₁ ⊕ Y₂) ↪ α), Displays (fromBlocks A 0 D B) l M ∧ firstShore l = S := by
  classical
  let T := M.E \ S
  obtain ⟨V,hV⟩ := M.exists_isBasis T sdiff_subset
  obtain ⟨U,hU,hVU⟩ := hV.exists_isBase
  let L := basisLabels M U
  obtain ⟨K,hd⟩ := display_of_base (l := L) (basisLabels_range hU.subset_ground).symm hb
    (by rwa [basisLabels_rows])
  let P : Set U := {u | u.val ∈ S}
  let Q : Set ↥(M.E \ U) := {u | u.val ∈ S}
  let f := Equiv.Set.sumCompl P
  let g := Equiv.Set.sumCompl Q
  let l := (f.toEmbedding.sumMap g.toEmbedding).trans L
  let H := K.submatrix f g
  have hH : Displays H l M := displays_reindex f g hd
  let U₂ : Set ((↥P ⊕ ↥(Pᶜ : Set U)) ⊕ (↥Q ⊕ ↥(Qᶜ : Set ↥(M.E \ U)) )) :=
    range (fun k : ↥(Pᶜ : Set U) ↦ Sum.inl (.inr k))
  have him : l '' U₂ = V := by
    rw [hVU]
    ext z
    constructor
    · rintro ⟨_,⟨u,rfl⟩,rfl⟩
      exact ⟨u.1.2,hU.subset_ground u.1.2,u.2⟩
    rintro ⟨hzU,hzE,hzS⟩
    exact ⟨.inl (.inr ⟨⟨z,hzU⟩,hzS⟩),⟨_,rfl⟩,rfl⟩
  have hzero (i : ↥P) (j : ↥(Qᶜ : Set ↥(M.E \ U))) : H (.inl i) (.inr j) = 0 := by
    have ht : l (.inr (.inr j)) ∈ T := ⟨j.1.2.1,j.2⟩
    have hc : l (.inr (.inr j)) ∈ M.closure (l '' U₂) := by
      rw [him,hV.closure_eq_closure]
      exact M.subset_closure _ sdiff_subset ht
    have hv := (display_closure hH U₂ _).mp hc
    have hv' : span F (stdCols H '' U₂) ≤ LinearMap.ker (LinearMap.proj (R := F) (.inl i)) := by
      apply span_le.mpr
      rintro _ ⟨_,⟨u,rfl⟩,rfl⟩
      simp [stdCols,LinearMap.mem_ker,Pi.single_apply]
    exact hv' hv
  let A := H.submatrix Sum.inl Sum.inl
  let D := H.submatrix Sum.inr Sum.inl
  let B := H.submatrix Sum.inr Sum.inr
  have he : H = fromBlocks A 0 D B := by
    ext (i | i) (j | j) <;> first | rfl | exact hzero i j
  refine ⟨_,_,_,_,A,D,B,l,he ▸ hH,?_⟩
  ext z
  constructor
  · rintro (⟨i,rfl⟩ | ⟨j,rfl⟩)
    · exact i.2
    · exact j.2
  intro hz
  by_cases hu : z ∈ U
  · exact Or.inl ⟨⟨⟨z,hu⟩,hz⟩,rfl⟩
  · exact Or.inr ⟨⟨⟨z,hS hz,hu⟩,hz⟩,rfl⟩

variable {X₁ X₂ Y₁ Y₂ : Type} [Fintype X₁] [Fintype X₂] [Fintype Y₁] [Fintype Y₂]

private def firstOld : X₁ ⊕ Y₁ ↪ (X₁ ⊕ X₂) ⊕ (Y₁ ⊕ Y₂) :=
  Function.Embedding.inl.sumMap Function.Embedding.inl

private lemma first_image (l : (X₁ ⊕ X₂) ⊕ (Y₁ ⊕ Y₂) ↪ α) : l '' range firstOld = firstShore l := by
  ext z
  constructor
  · rintro ⟨_,⟨i,rfl⟩,rfl⟩
    cases i with
    | inl i => exact Or.inl ⟨i,rfl⟩
    | inr j => exact Or.inr ⟨j,rfl⟩
  rintro (⟨i,rfl⟩ | ⟨j,rfl⟩)
  · exact ⟨_,⟨.inl i,rfl⟩,rfl⟩
  · exact ⟨_,⟨.inr j,rfl⟩,rfl⟩

private lemma first_member (l : (X₁ ⊕ X₂) ⊕ (Y₁ ⊕ Y₂) ↪ α) (i : X₁ ⊕ Y₁) :
    l (firstOld i) ∈ firstShore l := first_image l ▸ mem_image_of_mem l (mem_range_self i)

private theorem first_shore_conditions {A : Matrix X₁ Y₁ F} {D : Matrix X₂ Y₁ F} {B : Matrix X₂ Y₂ F}
    {l : (X₁ ⊕ X₂) ⊕ (Y₁ ⊕ Y₂) ↪ α} (hd : Displays (fromBlocks A 0 D B) l M)
    (hn : ∀ e ∈ firstShore l, ¬ (M.contract (M.E \ firstShore l)).IsLoop e ∧
      ¬ (M.delete (M.E \ firstShore l)).IsColoop e) :
    (∀ j, A.col j ≠ 0) ∧ (∀ i, A.row i ∉ span F (range D.row)) ∧
      ∀ j, D.col j ∈ span F (D.col '' {j}ᶜ) := by
  classical
  let K := fromBlocks A 0 D B
  let S := firstShore l
  let T := M.E \ S
  let L : X₁ ⊕ Y₁ ↪ (X₁ ⊕ X₂) ⊕ (Y₁ ⊕ Y₂) := firstOld
  have hS : S ⊆ M.E := by dsimp only [S]; rw [hd.1,← first_image]; exact image_subset_range ..
  have hg : (M.delete T).E = S := sdiff_sdiff_cancel_left hS
  have spanOther (z : X₁ ⊕ Y₁) : stdCols K (L z) ∈ span F (stdCols K '' (range L \ {L z})) := by
    have hz := first_member l z
    have hnc := (hn _ hz).2
    rw [Matroid.isColoop_iff_notMem_closure_compl (hg ▸ hz),not_not,hg] at hnc
    have hdj : Disjoint (S \ {l (L z)}) T := disjoint_of_subset_left sdiff_subset disjoint_sdiff_right
    rw [Matroid.delete_closure_eq_of_disjoint _ hdj] at hnc
    apply (display_closure hd _ _).mp
    rw [image_sdiff l.injective,first_image,image_singleton]
    exact hnc.1
  constructor
  · intro j hj
    let R : X₂ → (X₁ ⊕ X₂) ⊕ (Y₁ ⊕ Y₂) := fun k ↦ .inl (.inr k)
    have hsub : l '' range R ⊆ T := by
      rw [show T = shore₂ l by dsimp only [T,S]; rw [hd.1,otherShore]]
      rintro _ ⟨_,⟨k,rfl⟩,rfl⟩
      exact Or.inl ⟨k,rfl⟩
    have hv : stdCols K (L (.inr j)) ∈ Pi.spanSubset F (range (Sum.inr : X₂ → X₁ ⊕ X₂)) := by
      apply Pi.mem_spanSubset_iff.mpr
      rintro (i | k) hi
      · exact congrFun hj i
      · exact (hi (mem_range_self k)).elim
    have hsp : span F (stdCols K '' range R) = Pi.spanSubset F (range (Sum.inr : X₂ → X₁ ⊕ X₂)) := by
      change span F (stdCols K '' range R) = span F ((Pi.basisFun F _) '' range Sum.inr)
      rw [← range_comp,← range_comp]
      congr 2
    have hcl := (display_closure hd (range R) (L (.inr j))).mpr (hsp ▸ hv)
    exact (hn _ (first_member l (.inr j))).1 (Matroid.contract_isLoop_iff_mem_closure.mpr
      ⟨M.closure_subset_closure hsub hcl,fun h ↦ h.2 (first_member l (.inr j))⟩)
  constructor
  · intro i hi
    obtain ⟨g,hg'⟩ := predicts D.transpose hi
    let f : ((X₁ ⊕ X₂) → F) →ₗ[F] F := LinearMap.proj (.inl i)
    let p := projection (Sum.inr : X₂ → X₁ ⊕ X₂)
    have hz (k : X₁) : p (stdCols K (L (.inl k))) = 0 := by
      ext t
      simp [p,projection,stdCols,firstOld,L,Pi.single_apply,Sum.elim_inl]
    have hh := LinearMap.eqOn_span (f := f) (g := g.comp p) (s := stdCols K '' (range L \ {L (.inl i)})) (by
      rintro _ ⟨_,⟨⟨u,rfl⟩,hne⟩,rfl⟩
      rcases u with k | j
      · have hk : i ≠ k := fun h ↦ hne (h ▸ rfl)
        rw [LinearMap.comp_apply,hz,map_zero]
        simp [f,stdCols,L,firstOld,Pi.single_apply,hk]
      · exact (hg' j).symm) (spanOther (.inl i))
    rw [LinearMap.comp_apply,hz,map_zero] at hh
    simpa [f,stdCols,L,firstOld,Pi.single_apply] using hh
  intro j
  let p := projection (Sum.inr : X₂ → X₁ ⊕ X₂)
  let W := span F (D.col '' {j}ᶜ)
  have hh : span F (stdCols K '' (range L \ {L (.inr j)})) ≤ W.comap p := by
    apply span_le.mpr
    rintro _ ⟨_,⟨⟨u,rfl⟩,hne⟩,rfl⟩
    rcases u with k | t
    · have he : p (stdCols K (L (.inl k))) = 0 := by
        ext u
        simp [p,projection,stdCols,L,firstOld,Pi.single_apply]
      exact show p (stdCols K (L (.inl k))) ∈ W from he ▸ zero_mem W
    · exact subset_span (mem_image_of_mem D.col (show t ∈ ({j}ᶜ : Set Y₁) from fun h ↦ hne (h ▸ rfl)))
  exact hh (spanOther (.inr j))

end AdaptedBasis

section SingleElement

open Matrix Submodule
local notation "F" => ZMod 2

private theorem connected_append_row {I J : Type} [Fintype I] [Fintype J]
    {K : Matrix I J F} {l : (I ⊕ Unit) ⊕ J ↪ α} (v : J → F)
    (hd : Displays (fromRows K (replicateRow Unit v)) l M)
    (hn : KConnected 3 (M.contract {l (.inl (.inr ())) }))
    (hc : 4 ≤ (M.contract {l (.inl (.inr ())) }).E.ncard)
    (hv : v ≠ 0) (hf : ∀ z, v ≠ stdCols K.transpose z) : KConnected 3 M := by
  let f := (Equiv.sumComm J (I ⊕ Unit)).toEmbedding.trans l
  have hh := display_dual hd
  rw [show (fromRows K (replicateRow Unit v)).transpose = fromCols K.transpose (replicateCol Unit v) by
    ext i (j | j) <;> rfl] at hh
  have he : M.dual.delete {f (.inr (.inr ()))} = (M.contract {l (.inl (.inr ()))}).dual :=
    (Matroid.dual_contract ..).symm
  apply (connected_dual _ 3).mp (connected_append_col v hh _ _ hv hf)
  · rw [he]
    exact (connected_dual _ 3).mpr hn
  · exact hc

private theorem conn_image {β : Type} (f : α ↪ β) {U : Set α} (hU : U ⊆ M.E) :
    connectivity (M.mapEmbedding f) (f '' U) = connectivity M U := by
  have hr {S : Set α} (hS : S ⊆ M.E) : rank (M.mapEmbedding f) (f '' S) = rank M S :=
    congrArg ENat.toNat (M.eRk_map f.injective.injOn hS)
  simp only [connectivity,Matroid.mapEmbedding_ground_eq,← image_sdiff f.injective,hr hU,hr sdiff_subset,hr Subset.rfl]

private theorem sep_image {β : Type} (f : α ↪ β) {U : Set α} (hU : U ⊆ M.E) (j : ℕ) :
    IsSeparation j (M.mapEmbedding f) (f '' U) ↔ IsSeparation j M U := by
  simp only [IsSeparation,conn_image f hU,Matroid.mapEmbedding_ground_eq,← image_sdiff f.injective,
    f.injective.injOn.ncard_image,hU,image_mono (f := f) hU,true_and]

private theorem display_map {β I J : Type} [Fintype β] [Fintype I] [Fintype J] {K : Matrix I J F} {l : I ⊕ J ↪ α}
    (hd : Displays K l M) (f : α ↪ β) : Displays K (l.trans f) (M.mapEmbedding f) := by
  have eq := (displays_iff K l).mp hd
  rw [eq,map_comp]
  exact (displays_iff ..).mpr rfl

private theorem first_map {β X₁ X₂ Y₁ Y₂ : Type} [Fintype β] [Fintype X₁] [Fintype X₂] [Fintype Y₁] [Fintype Y₂] (l : (X₁ ⊕ X₂) ⊕ (Y₁ ⊕ Y₂) ↪ α) (f : α ↪ β) :
    firstShore (l.trans f) = f '' firstShore l := by
  rw [← first_image,← first_image,image_image]
  rfl

private def LocalTest (C : Set (Matroid α)) (M : Matroid α) (S : Set α) :=
  ∀ H ∈ C, KConnected 3 H → SingleStep M H → IsSeparation 3 H S

variable {X₁ X₂ Y₁ Y₂ : Type} [Fintype X₁] [Fintype X₂] [Fintype Y₁] [Fintype Y₂]
variable {A : Matrix X₁ Y₁ F} {D : Matrix X₂ Y₁ F} {B : Matrix X₂ Y₂ F}
variable {C : Set (Matroid α)}

private theorem local_at_copy {K : Matrix (X₁ ⊕ X₂) (Y₁ ⊕ Y₂) F}
    {l l' : (X₁ ⊕ X₂) ⊕ (Y₁ ⊕ Y₂) ↪ α} (hC : ClosedBinaryClass C) (hd : Displays K l N)
    (hn : KConnected 3 N) (hc : 4 ≤ N.E.ncard) (ht : LocalTest C N (firstShore l))
    (hd' : Displays K l' M) :
    KConnected 3 M ∧ 4 ≤ M.E.ncard ∧ LocalTest C M (firstShore l') := by
  obtain ⟨σ,hσ⟩ := Equiv.Perm.exists_extending_pair l' l l'.injective l.injective
  have hl : l'.trans σ.toEmbedding = l := by ext z; exact hσ z
  have hN : M.mapEquiv σ = N := by
    have hh := display_map hd' σ.toEmbedding
    rw [hl] at hh
    exact ((displays_iff ..).mp hh).trans ((displays_iff ..).mp hd).symm
  have hg : M.E.ncard = N.E.ncard := by rw [← hN,Matroid.mapEquiv_ground_eq,σ.injective.injOn.ncard_image]
  refine ⟨(connected_map σ.toEmbedding).mp (show KConnected 3 (M.mapEquiv σ) from hN ▸ hn),hg ▸ hc,?_⟩
  intro H hH hconn step
  have hh := step_map σ.toEmbedding step
  change SingleStep (M.mapEquiv σ) (H.mapEquiv σ) at hh
  have hsep := ht (H.mapEquiv σ) ((hC H hH).2.2 σ) ((connected_map σ.toEmbedding).mpr hconn) (hN ▸ hh)
  have hs : firstShore l' ⊆ H.E := by
    rw [← first_image]
    exact (show l' '' range firstOld ⊆ M.E from hd'.1 ▸ image_subset_range ..).trans (step_strict step).1.subset
  apply (sep_image σ.toEmbedding hs 3).mp
  rwa [← first_map,hl]

private lemma fixed_side {R T : Type} [Fintype R] [Fintype T]
    (b : Border X₁ X₂ Y₁ Y₂ R T) (l : hostLabels X₁ X₂ Y₁ Y₂ R T ↪ α)
    (hd : Displays (b.full A D B) l M) (hc : connectivity M (firstShore ((oldLabels R T).trans l)) ≤ D.rank) :
    (∀ x, b.e.row x ∈ span F (range D.row)) ∧ ∀ y, b.g.col y = 0 := by
  have he : l '' chosenShore (∅ : Set (R ⊕ T)) = firstShore ((oldLabels R T).trans l) := by
    rw [left_range,range_comp]
    apply congrArg (l '' ·)
    ext w
    rw [chosen_mem]
    rcases w with ((i | i) | x) | ((j | j) | y)
    all_goals simp only [mem_empty_iff_false]
    · exact iff_true_intro ⟨.inl i,rfl⟩ |>.symm
    · refine iff_false_intro ?_ |>.symm
      rintro ⟨a,ha⟩; cases a <;> cases ha
    · refine iff_false_intro ?_ |>.symm
      rintro ⟨a,ha⟩; cases a <;> cases ha
    · exact iff_true_intro ⟨.inr j,rfl⟩ |>.symm
    · refine iff_false_intro ?_ |>.symm
      rintro ⟨a,ha⟩; cases a <;> cases ha
    · refine iff_false_intro ?_ |>.symm
      rintro ⟨a,ha⟩; cases a <;> cases ha
  rw [← he] at hc
  have hh := (border_cut_rank b l hd _ _).mp hc
  exact ⟨fun x ↦ hh.1 x (by simp),fun y ↦ hh.2.2.1 y (by simp)⟩

private theorem row_side {e : Y₁ → F} {f : Y₂ → F} {l : ((X₁ ⊕ X₂) ⊕ Unit) ⊕ (Y₁ ⊕ Y₂) ↪ α}
    (hd : Displays (fromRows (fromBlocks A 0 D B) (replicateRow Unit (Sum.elim e f))) l M)
    (hs : connectivity M (firstShore (rowOld.trans l)) ≤ D.rank) : e ∈ span F (range D.row) := by
  let b : Border X₁ X₂ Y₁ Y₂ Unit Empty :=
    ⟨replicateRow Unit e,replicateRow Unit f,0,0,0⟩
  let r := Equiv.refl ((X₁ ⊕ X₂) ⊕ Unit)
  let t := Equiv.sumEmpty (Y₁ ⊕ Y₂) Empty
  let lab := (r.toEmbedding.sumMap t.toEmbedding).trans l
  have hh := displays_reindex r t hd
  have he : b.full A D B = (fromRows (fromBlocks A 0 D B) (replicateRow Unit (Sum.elim e f))).submatrix r t := by
    ext (i | i) (j | k)
    · rfl
    · exact k.elim
    · cases j <;> rfl
    · exact k.elim
  rw [← he] at hh
  have hl : (oldLabels Unit Empty).trans lab = rowOld.trans l := by ext (i | j) <;> rfl
  exact (fixed_side b lab hh (hl ▸ hs)).1 ()

private theorem col_side {g : X₁ → F} {h : X₂ → F} {l : (X₁ ⊕ X₂) ⊕ ((Y₁ ⊕ Y₂) ⊕ Unit) ↪ α}
    (hd : Displays (fromCols (fromBlocks A 0 D B) (replicateCol Unit (Sum.elim g h))) l M)
    (hs : connectivity M (firstShore (colOld.trans l)) ≤ D.rank) : g = 0 := by
  let b : Border X₁ X₂ Y₁ Y₂ Empty Unit :=
    ⟨0,0,replicateCol Unit g,replicateCol Unit h,0⟩
  let r := Equiv.sumEmpty (X₁ ⊕ X₂) Empty
  let t := Equiv.refl ((Y₁ ⊕ Y₂) ⊕ Unit)
  let lab := (r.toEmbedding.sumMap t.toEmbedding).trans l
  have hh := displays_reindex r t hd
  have he : b.full A D B = (fromCols (fromBlocks A 0 D B) (replicateCol Unit (Sum.elim g h))).submatrix r t := by
    ext (i | k) (j | j)
    · rfl
    · cases i <;> rfl
    · exact k.elim
    · exact k.elim
  rw [← he] at hh
  have hl : (oldLabels Empty Unit).trans lab = colOld.trans l := by ext (i | j) <;> rfl
  exact (fixed_side b lab hh (hl ▸ hs)).2 ()

private theorem fresh_row {e : Y₁ → F} {f : Y₂ → F} (he : e ∉ span F (range D.row))
    (hu : f = 0 → ∀ j, e ≠ Pi.single j 1) (ha : f = 0 → ∀ i, e ≠ A.row i) :
    Sum.elim e f ≠ 0 ∧ ∀ z, Sum.elim e f ≠ stdCols (fromBlocks A 0 D B).transpose z := by
  classical
  have henz : e ≠ 0 := fun h ↦ he (h ▸ zero_mem _)
  constructor
  · intro h
    exact henz (funext fun j ↦ congrFun h (.inl j))
  rintro ((j | j) | (i | i)) h
  · have hf : f = 0 := by
      funext k
      simpa [stdCols,Pi.single_apply] using congrFun h (.inr k)
    apply hu hf j
    funext k
    simpa [stdCols,Pi.single_apply] using congrFun h (.inl k)
  · apply henz
    funext k
    simpa [stdCols,Pi.single_apply] using congrFun h (.inl k)
  · exact ha (funext fun k ↦ congrFun h (.inr k)) i (funext fun k ↦ congrFun h (.inl k))
  · apply he
    have hd : e = D.row i := funext fun k ↦ congrFun h (.inl k)
    exact hd ▸ subset_span (mem_range_self i)

private theorem fresh_col {g : X₁ → F} {h : X₂ → F} (hg : g ≠ 0)
    (hu : ∀ i, Sum.elim g h ≠ Pi.single (.inl i) 1)
    (hc : ∀ j, Sum.elim g h ≠ Sum.elim (A.col j) (D.col j)) :
    Sum.elim g h ≠ 0 ∧ ∀ z, Sum.elim g h ≠ stdCols (fromBlocks A 0 D B) z := by
  classical
  constructor
  · intro eq
    exact hg (funext fun k ↦ congrFun eq (.inl k))
  rintro ((i | i) | (j | j)) eq
  · apply hu i
    refine eq.trans ?_
    ext k
    simp [stdCols,Pi.single_apply]
  · apply hg
    funext k
    simpa [stdCols,Pi.single_apply] using congrFun eq (.inl k)
  · apply hc j
    refine eq.trans ?_
    funext k
    cases k <;> rfl
  · exact hg (funext fun k ↦ congrFun eq (.inl k))

private theorem local_no_row {l : (X₁ ⊕ X₂) ⊕ (Y₁ ⊕ Y₂) ↪ α}
    (hC : ClosedBinaryClass C) (hd : Displays (fromBlocks A 0 D B) l N) (hn : KConnected 3 N)
    (hc : 4 ≤ N.E.ncard) (hr : D.rank = 2) (ht : LocalTest C N (firstShore l))
    {e : Y₁ → F} {f : Y₂ → F} (he : e ∉ span F (range D.row))
    (hf : Sum.elim e f ≠ 0 ∧ ∀ z, Sum.elim e f ≠ stdCols (fromBlocks A 0 D B).transpose z) :
    ¬ AdmitsDisplay C (fromRows (fromBlocks A 0 D B) (replicateRow Unit (Sum.elim e f))) := by
  rintro ⟨H,hH,lab,hh⟩
  have hN := display_contract_row hh
  obtain ⟨hn',hc',ht'⟩ := local_at_copy hC hd hn hc ht hN
  have hconn := connected_append_row _ hh hn' hc' hf.1 hf.2
  have hsep := ht' _ hH hconn ⟨_,hh.1 ▸ mem_range_self _,Or.inr rfl⟩
  apply he (row_side hh _)
  have := hsep.2.2.2
  omega

private theorem local_no_col {l : (X₁ ⊕ X₂) ⊕ (Y₁ ⊕ Y₂) ↪ α}
    (hC : ClosedBinaryClass C) (hd : Displays (fromBlocks A 0 D B) l N) (hn : KConnected 3 N)
    (hc : 4 ≤ N.E.ncard) (hr : D.rank = 2) (ht : LocalTest C N (firstShore l))
    {g : X₁ → F} {h : X₂ → F} (hg : g ≠ 0)
    (hf : Sum.elim g h ≠ 0 ∧ ∀ z, Sum.elim g h ≠ stdCols (fromBlocks A 0 D B) z) :
    ¬ AdmitsDisplay C (fromCols (fromBlocks A 0 D B) (replicateCol Unit (Sum.elim g h))) := by
  rintro ⟨H,hH,lab,hh⟩
  obtain ⟨hn',hc',ht'⟩ := local_at_copy hC hd hn hc ht (display_delete_col hh)
  have hconn := connected_append_col _ hh hn' hc' hf.1 hf.2
  have hsep := ht' _ hH hconn ⟨_,hh.1 ▸ mem_range_self _,Or.inl rfl⟩
  apply hg (col_side hh _)
  have := hsep.2.2.2
  omega

private theorem drop_pair {I J : Type} [Fintype I] [Fintype J]
    (hC : ClosedBinaryClass C) {K : Matrix I J F} {u : Matrix I Unit F}
    {v : Matrix Unit J F} {a : Matrix Unit Unit F} (hh : AdmitsDisplay C (fromBlocks K u v a)) :
    AdmitsDisplay C (fromRows K v) ∧ AdmitsDisplay C (fromCols K u) := by
  constructor
  · have h := admits_submatrix hC (Function.Embedding.refl (I ⊕ Unit)) Function.Embedding.inl hh
    convert h using 1
    ext (i | i) j <;> rfl
  · have h := admits_submatrix hC Function.Embedding.inl (Function.Embedding.refl (J ⊕ Unit)) hh
    convert h using 1
    ext i (j | j) <;> rfl

private theorem local_exclusions {l : (X₁ ⊕ X₂) ⊕ (Y₁ ⊕ Y₂) ↪ α}
    (hC : ClosedBinaryClass C) (hd : Displays (fromBlocks A 0 D B) l N) (hn : KConnected 3 N)
    (hc : 4 ≤ N.E.ncard) (hr : D.rank = 2) (ht : LocalTest C N (firstShore l))
    (hcol : ∀ j, A.col j ≠ 0) (hrow : ∀ i, A.row i ∉ span F (range D.row))
    (hred : ∀ j, D.col j ∈ span F (D.col '' {j}ᶜ)) : ExcludesObstructions C A D B := by
  classical
  refine ⟨?_,?_,?_⟩
  · intro e f he hf
    exact local_no_row hC hd hn hc hr ht he (fresh_row he (fun h ↦ (hf h).elim) (fun h ↦ (hf h).elim))
  · intro g h hg hh
    apply local_no_col hC hd hn hc hr ht hg (fresh_col hg _ _)
    · intro i eq
      have he : h = 0 := by
        funext k
        simpa [Pi.single_apply] using congrFun eq (.inr k)
      exact hh (he ▸ zero_mem _)
    · intro j eq
      have he : h = D.col j := funext fun k ↦ congrFun eq (.inr k)
      exact hh (he ▸ subset_span (mem_range_self j))
  · intro e f g h a cases hh
    rcases cases with ⟨he,_,_,_,_,hi,hj⟩ | ⟨hg,_,_,_,_,hj,hi⟩
    · exact local_no_row hC hd hn hc hr ht he
        (fresh_row he (fun _ j ↦ hj j (hcol j)) (fun _ ↦ hi)) (drop_pair hC hh).1
    · exact local_no_col hC hd hn hc hr ht hg
        (fresh_col hg (fun i ↦ hi i (hrow i)) (fun j ↦ hj j (hred j))) (drop_pair hC hh).2

/-- Truemper 6.3.25. The single-element hypothesis checks an arbitrary copy
of the chosen minor by extending its labelling to an ambient permutation. -/
theorem singleElementSeparationCriterion {C : Set (Matroid α)} (hC : ClosedBinaryClass C) :
    SingleElementSeparationCriterion C := by
  classical
  intro N hN hn S hs hsh ht M hM _ σ hMinor
  obtain ⟨X₁,X₂,Y₁,Y₂,A,D,B,l,hd,hl⟩ := adapted_display (hC N hN).1 hs.1.1
  have := finite_display_rows l
  have := finite_display_cols l
  have : Finite X₁ := Finite.of_injective (Sum.inl : X₁ → X₁ ⊕ X₂) Sum.inl_injective
  have : Finite X₂ := Finite.of_injective (Sum.inr : X₂ → X₁ ⊕ X₂) Sum.inr_injective
  have : Finite Y₁ := Finite.of_injective (Sum.inl : Y₁ → Y₁ ⊕ Y₂) Sum.inl_injective
  have : Finite Y₂ := Finite.of_injective (Sum.inr : Y₂ → Y₁ ⊕ Y₂) Sum.inr_injective
  letI := Fintype.ofFinite X₁
  letI := Fintype.ofFinite X₂
  letI := Fintype.ofFinite Y₁
  letI := Fintype.ofFinite Y₂
  subst S
  obtain ⟨hcol,hrow,hred⟩ := first_shore_conditions hd hsh
  have hsize := ncard_sdiff_add_ncard_of_subset hs.1.1
  have := hs.1.2.1
  have := hs.1.2.2.1
  have hc : 4 ≤ N.E.ncard := by omega
  have hr := connectivity_firstShore A D B l hd
  have hconn := hs.2
  have hr' : D.rank = 2 := by omega
  have hex := local_exclusions hC hd hn hc hr' ht hcol hrow hred
  have hm := display_map hd σ.toEmbedding
  have hh := cut_of_exclusions hC hex hM hMinor hm
  have he : IsExactSeparation 3 (N.mapEquiv σ) (σ '' firstShore l) := by
    exact ⟨(sep_image σ.toEmbedding hs.1.1 3).mpr hs.1,(conn_image σ.toEmbedding hs.1.1) ▸ hs.2⟩
  apply (induces_iff_cut hMinor he).mpr
  change HasCut M (σ.toEmbedding '' firstShore l) ((N.mapEmbedding σ.toEmbedding).E \ (σ.toEmbedding '' firstShore l)) 2
  rwa [← first_map l σ.toEmbedding,hm.1,otherShore,← hr']

end SingleElement

section ShortExtensions

open Matrix Submodule
local notation "F" => ZMod 2

private theorem spans_cols {r : ℕ} {K : Matrix (Fin r) α F} (hr : Represents K M) {X : Set α}
    (hX : X ⊆ M.E) : M.Spanning X ↔ ∀ z ∈ M.E, K.col z ∈ span F (K.col '' X) := by
  have hle := Submodule.span_mono (R := F) (image_mono (f := K.col) hX)
  rw [Matroid.spanning_iff_eRk_le hX,← Matroid.eRk_ground,← cast_rank,← cast_rank,Nat.cast_le,
    rank_columns hr Subset.rfl,rank_columns hr hX]
  constructor
  · intro h z hz
    rw [Submodule.eq_of_le_of_finrank_le hle h]
    exact subset_span (mem_image_of_mem _ hz)
  · intro h
    apply Submodule.finrank_mono (span_le.mpr ?_)
    rintro _ ⟨z,hz,rfl⟩
    exact h z hz

/-- The complement of a cocircuit spans a hyperplane. A functional vanishing
on it has support exactly the cocircuit by minimality. -/
private theorem cocircuit_functional {r : ℕ} {K : Matrix (Fin r) α F} (hr : Represents K M) {Q : Set α}
    (hq : M.IsCocircuit Q) : ∃ g : (Fin r → F) →ₗ[F] F, ∀ z ∈ M.E, g (K.col z) = if z ∈ Q then 1 else 0 := by
  classical
  have hmin := Matroid.isCocircuit_iff_minimal_compl_nonspanning.mp hq
  have hn : ¬ M.Spanning (M.E \ Q) := hmin.1
  rw [spans_cols hr sdiff_subset] at hn
  push_neg at hn
  obtain ⟨z,hz,hnz⟩ := hn
  obtain ⟨f,hf,hker⟩ := Submodule.exists_le_ker_of_notMem hnz
  let Y := {a ∈ M.E | f (K.col a) ≠ 0}
  have hy : Y ⊆ Q := by
    intro a ha
    by_contra h
    exact ha.2 (hker (subset_span (mem_image_of_mem _ (show a ∈ M.E \ Q from ⟨ha.1,h⟩))))
  have hh : span F (K.col '' (M.E \ Y)) ≤ LinearMap.ker f := by
    apply span_le.mpr
    rintro _ ⟨a,ha,rfl⟩
    exact not_not.mp fun h ↦ ha.2 ⟨ha.1,h⟩
  have hyq : Q ⊆ Y := hmin.2 (fun h ↦ hf (hh ((spans_cols hr sdiff_subset).mp h z hz))) hy
  refine ⟨f,fun a ha ↦ ?_⟩
  by_cases haQ : a ∈ Q
  · rw [if_pos haQ]
    exact (by decide : ∀ c : F, c ≠ 0 → c = 1) _ (hyq haQ).2
  rw [if_neg haQ]
  exact not_not.mp fun h ↦ haQ (hy ⟨ha,h⟩)

private theorem circuit_meets_evenly (hb : Binary M) {P Q : Set α} (hp : M.IsCircuit P)
    (hq : M.IsCocircuit Q) : Even (P ∩ Q).ncard := by
  classical
  obtain ⟨r,K,hr⟩ := hb
  obtain ⟨f,hf⟩ := cocircuit_functional hr hq
  apply ZMod.natCast_eq_zero_iff_even.mp
  have he : (∑ a ∈ P.toFinset, f (K.col a)) = ∑ a ∈ P.toFinset, if a ∈ Q then (1 : F) else 0 := by
    apply Finset.sum_congr rfl
    exact fun a ha ↦ hf a (hp.subset_ground (by simpa using ha))
  rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one,← map_sum] at he
  change f (colSum K.col P) = _ at he
  rw [circuit_sum hr hp,map_zero] at he
  have ht : P.toFinset.filter (· ∈ Q) = (P ∩ Q).toFinset := by ext a; simp
  simpa only [ht,← ncard_eq_toFinset_card'] using he.symm

private theorem triple_of_dep {P : Set α} (hs : SmallIndep M) (hp : P ⊆ M.E)
    (hcard : P.ncard = 3) (hdep : ¬ M.Indep P) : M.IsCircuit P := by
  refine Matroid.isCircuit_iff_forall_ssubset.mpr ⟨⟨hdep,hp⟩,fun {I} hI ↦ ?_⟩
  have := ncard_lt_ncard hI
  exact hs _ (hI.subset.trans hp) (by omega)

private theorem connected_two_extra (hb : Binary M) (hs : SmallIndep M) (hd : SmallIndep M.dual)
    (hminor : N.IsMinor M) (hn : KConnected 3 N) (hsize : (M.E \ N.E).ncard ≤ 2) : KConnected 3 M := by
  intro j hj S hS
  obtain ⟨T,hT,hc⟩ := short_shore hS hj hminor hn
  have hsum := conn_rank_sum M hT.1
  have hl := hT.2.1
  have hu := hT.2.2.2
  by_cases hsmall : T.ncard ≤ 2
  · rw [indep_iff_rank.mp (hs T hT.1 hsmall),indep_iff_rank.mp (hd T hT.1 hsmall)] at hsum
    omega
  have hthree : T.ncard = 3 := by omega
  obtain ⟨U,hU,hU2⟩ := exists_subset_card_eq (show 2 ≤ T.ncard by omega)
  have ho := rank_mono M hU
  have ho' := rank_mono M.dual hU
  rw [indep_iff_rank.mp (hs _ (hU.trans hT.1) hU2.le),hU2] at ho
  rw [indep_iff_rank.mp (hd _ (hU.trans hT.1) hU2.le),hU2] at ho'
  have ht := triple_of_dep hs hT.1 hthree (fun hi ↦ by have := indep_iff_rank.mp hi; omega)
  have ht' := triple_of_dep hd hT.1 hthree (fun hi ↦ by have := indep_iff_rank.mp hi; omega)
  obtain ⟨k,hk⟩ := circuit_meets_evenly hb ht ht'
  rw [inter_self,hthree] at hk
  omega

end ShortExtensions

section Copies

private def Copy (N P : Matroid α) : Prop := ∃ σ : Equiv.Perm α, N.mapEquiv σ = P

private theorem copy_refl (N : Matroid α) : Copy N N := ⟨_,map_refl N⟩

private theorem Copy.trans {L P : Matroid α} (h : Copy N L) (h' : Copy L P) : Copy N P := by
  obtain ⟨σ,rfl⟩ := h
  obtain ⟨τ,rfl⟩ := h'
  exact ⟨σ.trans τ,(map_comp N σ.toEmbedding τ.toEmbedding).symm⟩

private theorem Copy.symm {L : Matroid α} (h : Copy N L) : Copy L N := by
  obtain ⟨σ,rfl⟩ := h
  exact ⟨σ.symm,map_cancel N σ⟩

private theorem Copy.dual {L : Matroid α} (h : Copy N L) : Copy N.dual L.dual := by
  obtain ⟨σ,rfl⟩ := h
  refine ⟨σ,?_⟩
  symm
  exact Matroid.map_dual (hf := σ.injective.injOn)

private theorem Copy.connected {L : Matroid α} (h : Copy N L) (hn : KConnected 3 N) : KConnected 3 L := by
  obtain ⟨σ,rfl⟩ := h
  exact (connected_map σ.toEmbedding).mpr hn

private lemma Copy.card {L : Matroid α} (h : Copy N L) : L.E.ncard = N.E.ncard := by
  obtain ⟨σ,rfl⟩ := h
  exact σ.injective.injOn.ncard_image

private theorem copy_of_display {I J : Type} [Fintype I] [Fintype J] {K : Matrix I J (ZMod 2)}
    {l l' : I ⊕ J ↪ α} (h : Displays K l N) (h' : Displays K l' M) : Copy N M := by
  obtain ⟨σ,hσ⟩ := Equiv.Perm.exists_extending_pair l l' l.injective l'.injective
  have hh := display_map h σ.toEmbedding
  rw [show l.trans σ.toEmbedding = l' by ext z; exact hσ z] at hh
  exact ⟨σ,((displays_iff ..).mp hh).trans ((displays_iff ..).mp h').symm⟩

private def PairRemoval (N H : Matroid α) (x y : α) :=
  x ∈ H.E ∧ y ∈ H.E ∧ x ≠ y ∧ Copy N ((H.contract {y}).delete {x})

private def OneAbove (N H : Matroid α) := ∃ L, Copy N L ∧ SingleStep L H

private def WeakFound (C : Set (Matroid α)) (N : Matroid α) :=
  ∃ H ∈ C, KConnected 3 H ∧ (OneAbove N H ∨ ∃ x y, PairRemoval N H x y)

private lemma step_dual (h : SingleStep N H) : SingleStep N.dual H.dual := by
  obtain ⟨e,he,h | h⟩ := h
  · exact ⟨e,he,Or.inr (h ▸ (Matroid.dual_delete ..).symm)⟩
  · exact ⟨e,he,Or.inl (h ▸ (Matroid.dual_contract ..).symm)⟩

private lemma removal_dual {x y : α} (h : PairRemoval N H x y) : PairRemoval N.dual H.dual y x := by
  refine ⟨h.2.1,h.1,h.2.2.1.symm,?_⟩
  have hh := h.2.2.2.dual
  rw [Matroid.dual_delete,Matroid.dual_contract,← Matroid.contract_delete_comm _ (by simpa using h.2.2.1 : Disjoint ({x} : Set α) {y})] at hh
  exact hh

private def dualClass (C : Set (Matroid α)) := {H : Matroid α | H.dual ∈ C}

private theorem dual_minor (h : N.IsMinor M) : N.dual.IsMinor M.dual := by
  obtain ⟨U,V,_,_,hd,rfl⟩ := h.exists_eq_contract_delete_disjoint
  exact ⟨V,U,by rw [Matroid.dual_contract_delete,Matroid.contract_delete_comm _ hd.symm]⟩

private theorem closed_dual {C : Set (Matroid α)} (hC : ClosedBinaryClass C) : ClosedBinaryClass (dualClass C) := by
  intro H hH
  have hh := hC H.dual hH
  refine ⟨by simpa using binary_dual hh.1,fun N hN ↦ hh.2.1 _ (dual_minor hN),?_⟩
  intro σ
  change (H.mapEquiv σ).dual ∈ C
  rw [show (H.mapEquiv σ).dual = H.dual.mapEquiv σ from Matroid.map_dual (hf := σ.injective.injOn)]
  exact hh.2.2 σ

private theorem weak_of_dual {C : Set (Matroid α)} (h : WeakFound (dualClass C) N.dual) : WeakFound C N := by
  obtain ⟨H,hH,hc,ho | ⟨x,y,hp⟩⟩ := h
  · obtain ⟨L,hl,hs⟩ := ho
    refine ⟨H.dual,hH,(connected_dual H 3).mpr hc,Or.inl ⟨L.dual,?_,step_dual hs⟩⟩
    simpa using hl.dual
  · exact ⟨H.dual,hH,(connected_dual H 3).mpr hc,Or.inr ⟨y,x,by simpa using removal_dual hp⟩⟩

end Copies

section ParallelRoot

open Matrix Submodule
local notation "F" => ZMod 2
variable {I J : Type} [Fintype I] [Fintype J]

private def tailUnit (I : Type) : I ⊕ Unit → F := Sum.elim 0 (fun _ ↦ 1)

private lemma parallel_block (A : Matrix I J F) (d : Matrix Unit J F) :
    fromBlocks A 0 d (1 : Matrix Unit Unit F) = fromCols (fromRows A d) (replicateCol Unit (tailUnit I)) := by
  ext (i | u) (j | t) <;> rfl

private lemma finite_one (d : Unit → F) : d = 0 ∨ d = fun _ ↦ 1 := by
  rcases (by decide : ∀ c : F, c = 0 ∨ c = 1) (d ()) with h | h
  · exact Or.inl (funext fun _ ↦ h)
  · exact Or.inr (funext fun _ ↦ h)

private lemma simple_rows_distinct {A : Matrix I J F} (hs : SimpleCols A.transpose) :
    (∀ i, A.row i ≠ 0) ∧ (∀ i j, A.row i ≠ Pi.single j 1) ∧ Function.Injective A.row := by
  refine ⟨fun i ↦ hs.2 (.inr i),?_,fun i j hi ↦ Sum.inr.inj (hs.1 (a₁ := .inr i) (a₂ := .inr j) hi)⟩
  intro i j eq
  apply (show (.inr i : J ⊕ I) ≠ .inl j from Sum.inr_ne_inl) (hs.1 _)
  simpa [stdCols] using eq

private theorem parallel_root_conditions {A : Matrix I J F} {d : Matrix Unit J F}
    (hs : SimpleCols (fromRows A d)) (ht : SimpleCols (fromRows A d).transpose) :
    (∀ j, A.col j ≠ 0) ∧ (∀ i, A.row i ∉ span F (range d.row)) ∧
    (∀ j, d.col j ∈ span F (d.col '' {j}ᶜ)) ∧ ∀ h : Unit → F, h ∈ span F (range d.col) := by
  classical
  obtain ⟨hn,hu,hi⟩ := simple_rows_distinct ht
  have hd : d.row () ≠ 0 := hn (.inr ())
  have exists_other (j : J) : ∃ k ≠ j, d () k = 1 := by
    by_contra! h
    have heq : ∀ k ≠ j, d () k = 0 := fun k hk ↦ (by decide : ∀ a : F, a ≠ 1 → a = 0) _ (h k hk)
    by_cases hz : d () j = 0
    · apply hd
      funext k
      by_cases hk : k = j
      · exact hk ▸ hz
      · exact heq k hk
    apply hu (.inr ()) j
    funext k
    by_cases hk : k = j
    · subst k
      simpa [Pi.single_apply] using (by decide : ∀ a : F, a ≠ 0 → a = 1) _ hz
    · simpa [Pi.single_apply,hk] using heq k hk
  have hspan : ∀ h : Unit → F, h ∈ span F (range d.col) := by
    intro h
    rcases finite_one h with rfl | rfl
    · exact zero_mem _
    obtain ⟨j,hj⟩ : ∃ j, d () j ≠ 0 := by by_contra! hn; exact hd (funext hn)
    have hj' := (by decide : ∀ a : F, a ≠ 0 → a = 1) _ hj
    exact subset_span ⟨j,funext fun _ ↦ hj'⟩
  refine ⟨?_,?_,?_,hspan⟩
  · intro j eq
    have hvan (i : I) : A i j = 0 := congrFun eq i
    by_cases hz : d () j = 0
    · apply hs.2 (.inr j)
      funext k
      rcases k with k | u
      · exact hvan k
      · exact hz
    apply (show (.inr j : (I ⊕ Unit) ⊕ J) ≠ .inl (.inr ()) from Sum.inr_ne_inl) (hs.1 _)
    funext k
    rcases k with k | u
    · simpa [stdCols,Pi.single_apply] using hvan k
    · simpa [stdCols,Pi.single_apply] using (by decide : ∀ a : F, a ≠ 0 → a = 1) _ hz
  · intro i h
    have hr : range d.row = {d.row ()} := by ext w; exact ⟨fun ⟨_,h⟩ ↦ h.symm,fun h ↦ ⟨(),h.symm⟩⟩
    rw [hr,mem_span_singleton] at h
    obtain ⟨a,ha⟩ := h
    rcases (by decide : ∀ c : F, c = 0 ∨ c = 1) a with rfl | rfl
    · exact hn (.inl i) (show A.row i = 0 by simpa using ha.symm)
    · exact Sum.inl_ne_inr (hi (a₁ := .inl i) (a₂ := .inr ()) (show A.row i = d.row () by simpa using ha.symm))
  intro j
  rcases finite_one (d.col j) with h | h
  · rw [h]; exact zero_mem _
  obtain ⟨k,hk,hk'⟩ := exists_other j
  exact subset_span ⟨k,hk,(funext fun _ ↦ hk').trans h.symm⟩

private def RootCopy (N : Matroid α) (K : Matrix I J F) :=
  ∃ L : Matroid α, Copy N L ∧ ∃ l, Displays K l L

private theorem RootCopy.at_display {K : Matrix I J F} (h : RootCopy N K) {l : I ⊕ J ↪ α}
    (hd : Displays K l M) : Copy N M := by
  obtain ⟨L,hL,lab,hh⟩ := h
  exact hL.trans (copy_of_display hh hd)

private theorem RootCopy.simple {K : Matrix I J F} (h : RootCopy N K) (hn : KConnected 3 N)
    (hc : 4 ≤ N.E.ncard) : SimpleCols K ∧ SimpleCols K.transpose := by
  obtain ⟨L,hL,lab,hh⟩ := h
  have hs := hL.connected hn
  have hsize : 4 ≤ L.E.ncard := hL.card ▸ hc
  exact ⟨simple_of_small hh (small_indep_of_connected hs hsize),
    simple_of_small (display_dual hh) (small_indep_of_connected ((connected_dual _ 3).mpr hs) hsize)⟩

private theorem weak_col {C : Set (Matroid α)} {K : Matrix I J F} (hK : RootCopy N K) (hn : KConnected 3 N)
    (hc : 4 ≤ N.E.ncard) {v : I → F} (hv : v ≠ 0) (hf : ∀ z, v ≠ stdCols K z)
    (ha : AdmitsDisplay C (fromCols K (replicateCol Unit v))) : WeakFound C N := by
  obtain ⟨H,hH,l,hd⟩ := ha
  have hh := hK.at_display (display_delete_col hd)
  exact ⟨H,hH,connected_append_col v hd (hh.connected hn) (hh.card ▸ hc) hv hf,
    Or.inl ⟨_,hh,_,hd.1 ▸ mem_range_self _,Or.inl rfl⟩⟩

private theorem weak_row {C : Set (Matroid α)} {K : Matrix I J F} (hK : RootCopy N K) (hn : KConnected 3 N)
    (hc : 4 ≤ N.E.ncard) {v : J → F} (hv : v ≠ 0) (hf : ∀ z, v ≠ stdCols K.transpose z)
    (ha : AdmitsDisplay C (fromRows K (replicateRow Unit v))) : WeakFound C N := by
  obtain ⟨H,hH,l,hd⟩ := ha
  have hh := hK.at_display (display_contract_row hd)
  exact ⟨H,hH,connected_append_row v hd (hh.connected hn) (hh.card ▸ hc) hv hf,
    Or.inl ⟨_,hh,_,hd.1 ▸ mem_range_self _,Or.inr rfl⟩⟩

private theorem split_parallel_simple {A : Matrix I J F} {d : Matrix Unit J F} (hs : SimpleCols (fromRows A d))
    (e : J → F) (f : Unit → F) (hf : f ≠ 0) :
    SimpleCols (fromRows (fromBlocks A 0 d (1 : Matrix Unit Unit F)) (replicateRow Unit (Sum.elim e f))) := by
  let K := fromRows A d
  let K' := fromRows K (replicateRow Unit e)
  let w : (I ⊕ Unit) ⊕ Unit → F := Sum.elim (tailUnit I) f
  have h1 : f () = 1 := by rcases finite_one f with h | h; exact (hf h).elim; exact congrFun h ()
  have he : fromRows (fromBlocks A 0 d (1 : Matrix Unit Unit F)) (replicateRow Unit (Sum.elim e f)) =
      fromCols K' (replicateCol Unit w) := by
    ext (i | u) (j | t)
    · cases i <;> rfl
    · cases i <;> rfl
    · rfl
    · rfl
  rw [he]
  apply simple_append_col (simple_append_row hs _) w
  · intro h
    exact one_ne_zero (congrFun h (.inl (.inr ())))
  rintro ((i | u) | j) h
  · have h' := congrFun h (.inr ())
    change f () = _ at h'
    simpa [stdCols,Pi.single_apply,h1] using h'
  · have h' := congrFun h (.inl (.inr ()))
    simpa [w,tailUnit,stdCols,Pi.single_apply] using h'
  · have heq : stdCols K (.inl (.inr ())) = stdCols K (.inr j) := by
      funext k
      have hh := congrFun h (.inl k)
      rcases k with i | u
      all_goals simpa [w,tailUnit,K',K,stdCols,Pi.single_apply,Sum.elim_inl,Sum.elim_inr] using hh
    exact Sum.inl_ne_inr (hs.1 heq)

private theorem split_parallel_weak {C : Set (Matroid α)} (hC : ClosedBinaryClass C)
    {A : Matrix I J F} {d : Matrix Unit J F} (hK : RootCopy N (fromRows A d))
    (hn : KConnected 3 N) (hc : 4 ≤ N.E.ncard) {e : J → F} {f : Unit → F}
    (he : e ∉ span F (range d.row)) (hf : f ≠ 0)
    (hh : AdmitsDisplay C (fromRows (fromBlocks A 0 d (1 : Matrix Unit Unit F)) (replicateRow Unit (Sum.elim e f)))) :
    WeakFound C N := by
  obtain ⟨H,hH,lab,hd⟩ := hh
  let x := lab (.inr (.inr ()))
  let y := lab (.inl (.inr ()))
  have hP := display_contract_row hd
  rw [parallel_block] at hP
  have hN := display_delete_col hP
  have hcopy : Copy N ((H.contract {y}).delete {x}) := hK.at_display hN
  obtain ⟨hs,ht⟩ := hK.simple hn hc
  have hsp := split_parallel_simple hs e f hf
  have hP' := display_dual hP
  have htP : (fromCols (fromRows A d) (replicateCol Unit (tailUnit I))).transpose =
      fromRows (fromRows A d).transpose (replicateRow Unit (tailUnit I)) := by ext (i | i) j <;> rfl
  rw [htP] at hP'
  have hsP := simple_append_row ht (replicateRow Unit (tailUnit I))
  have hdual := display_dual hd
  have heq : (fromRows (fromBlocks A 0 d (1 : Matrix Unit Unit F)) (replicateRow Unit (Sum.elim e f))).transpose =
      fromCols (fromBlocks A 0 d (1 : Matrix Unit Unit F)).transpose (replicateCol Unit (Sum.elim e f)) := by
    ext i (j | j) <;> rfl
  rw [heq] at hdual
  have hfresh := fresh_row (A := A) (B := (1 : Matrix Unit Unit F)) he (fun h ↦ (hf h).elim) (fun h ↦ (hf h).elim)
  have hsd : SimpleCols (fromBlocks A 0 d (1 : Matrix Unit Unit F)).transpose := by rwa [parallel_block,htP]
  have hconn := connected_two_extra (hC H hH).1 (small_of_simple hd hsp)
    (small_of_simple hdual (simple_append_col hsd _ hfresh.1 hfresh.2))
    (H.contract_delete_isMinor {y} {x}) (hcopy.connected hn)
    (by
      change (H.E \ ((H.E \ {y}) \ {x})).ncard ≤ 2
      exact (ncard_le_ncard (show H.E \ ((H.E \ {y}) \ {x}) ⊆ {x,y} by grind)).trans (by simpa using ncard_insert_le x {y}))
  exact ⟨H,hH,hconn,Or.inr ⟨x,y,hd.1 ▸ mem_range_self _,hd.1 ▸ mem_range_self _,
    fun h ↦ Sum.inr_ne_inl (lab.injective h),hcopy⟩⟩

private theorem weak_parallel_root {C : Set (Matroid α)} (hC : ClosedBinaryClass C)
    (hm : M ∈ C) (hconn : KConnected 3 M) (hn : KConnected 3 N) (hc : 6 ≤ N.E.ncard)
    {P : Matroid α} (hP : P.IsMinor M) {A : Matrix I J F} {d : Matrix Unit J F}
    {l : (I ⊕ Unit) ⊕ (J ⊕ Unit) ↪ α} (hd : Displays (fromBlocks A 0 d (1 : Matrix Unit Unit F)) l P)
    (hK : RootCopy N (fromRows A d)) : WeakFound C N := by
  classical
  by_contra hno
  obtain ⟨hs,ht⟩ := hK.simple hn (by omega)
  obtain ⟨hA,hA',hdred,hspan⟩ := parallel_root_conditions hs ht
  have hex : ExcludesObstructions C A d (1 : Matrix Unit Unit F) := by
    refine ⟨fun e f he hf hh ↦ hno (split_parallel_weak hC hK hn (by omega) he hf hh),
      fun g h _ hh ↦ (hh (hspan h)).elim,?_⟩
    intro e f g h a hcase hmixed
    obtain ⟨hrow,hcol⟩ := drop_pair hC hmixed
    rcases hcase with ⟨he,_,_,_,_,hne,hunit⟩ | ⟨hg,_,_,_,_,hcol',hunit⟩
    · have had := admits_submatrix hC (Function.Embedding.refl ((I ⊕ Unit) ⊕ Unit)) Function.Embedding.inl hrow
      have hsub : AdmitsDisplay C (fromRows (fromRows A d) (replicateRow Unit e)) := by
        convert had using 1
        ext ((i | i) | u) j <;> rfl
      have hnz : e ≠ 0 := fun h ↦ he (h ▸ zero_mem _)
      apply hno (weak_row hK hn (by omega) hnz _ hsub)
      rintro (j | (i | u)) heq
      · apply hunit j (hA j)
        simpa [stdCols] using heq
      · exact hne i heq
      · exact he (heq ▸ subset_span (mem_range_self u))
    · have had := admits_submatrix hC (Function.Embedding.refl (I ⊕ Unit))
        (rowOld (I := J) (J := Unit)) hcol
      have hsub : AdmitsDisplay C (fromCols (fromRows A d) (replicateCol Unit (Sum.elim g h))) := by
        convert had using 1
        ext (i | i) (j | u) <;> rfl
      obtain ⟨hnz,hfr⟩ := fresh_col (B := (1 : Matrix Unit Unit F)) hg (fun i ↦ hunit i (hA' i))
        (fun j ↦ hcol' j (hdred j))
      apply hno (weak_col hK hn (by omega) hnz _ hsub)
      rintro (i | j) heq
      · exact hfr (.inl i) heq
      · apply hfr (.inr (.inl j))
        refine heq.trans ?_
        funext k
        cases k <;> rfl
  obtain ⟨U,hU,hleft,hright,hq⟩ := cut_of_exclusions hC hex hm hP hd
  have hc' : 6 ≤ Fintype.card I + 1 + Fintype.card J := by
    obtain ⟨L,hl,f,hf⟩ := hK
    have hh := display_size hf
    rw [hl.card,Fintype.card_sum,Fintype.card_unit] at hh
    omega
  have hsize : (firstShore l).ncard = Fintype.card I + Fintype.card J := by
    rw [← first_image,l.injective.injOn.ncard_image,ncard_range_of_injective firstOld.injective,
      Nat.card_eq_fintype_card,Fintype.card_sum]
  have hpair : ({l (.inl (.inr ())),l (.inr (.inr ()))} : Set α) ⊆ shore₂ l :=
    pair_subset (Or.inl ⟨(),rfl⟩) (Or.inr ⟨(),rfl⟩)
  have hh := ncard_le_ncard (hpair.trans hright)
  rw [ncard_pair (fun eq ↦ Sum.inl_ne_inr (l.injective eq))] at hh
  have hh' := ncard_le_ncard hleft
  have hu := d.rank_le_card_height
  rw [Fintype.card_unit] at hu
  exact hconn 2 (by decide) U ⟨hU,by omega,hh,by omega⟩

private noncomputable def splitOne (i : I) : {k : I // k ≠ i} ⊕ Unit ≃ I :=
  Equiv.ofBijective (Sum.elim Subtype.val (fun _ ↦ i)) ⟨by
    rintro (a | u) (b | v) eq
    · exact congrArg Sum.inl (Subtype.ext eq)
    · exact (a.2 eq).elim
    · exact (b.2 eq.symm).elim
    · rfl,fun k ↦ by
      by_cases h : k = i
      · exact ⟨.inr (),h.symm⟩
      · exact ⟨.inl ⟨k,h⟩,rfl⟩⟩

private theorem weak_unit {C : Set (Matroid α)} (hC : ClosedBinaryClass C) (hm : M ∈ C)
    (hm3 : KConnected 3 M) (hn : KConnected 3 N) (hc : 6 ≤ N.E.ncard)
    {P : Matroid α} (hP : P.IsMinor M) {K : Matrix I J F} (hK : RootCopy N K)
    (i : I) {lab : I ⊕ (J ⊕ Unit) ↪ α} (hd : Displays (fromCols K (replicateCol Unit (Pi.single i 1))) lab P) :
    WeakFound C N := by
  classical
  let r := splitOne i
  let A : Matrix {k : I // k ≠ i} J F := fun k j ↦ K k j
  let d := replicateRow Unit (K.row i)
  have heq : (fromCols K (replicateCol Unit (Pi.single i 1))).submatrix r (Equiv.refl _) =
      fromBlocks A 0 d (1 : Matrix Unit Unit F) := by
    ext (k | u) (j | t)
    · rfl
    · change (Pi.single i 1 : I → F) k.val = 0
      simp [Pi.single_apply,k.2]
    · rfl
    · change (Pi.single i 1 : I → F) i = 1
      simp
  have hh := displays_reindex r (Equiv.refl _) hd
  rw [heq] at hh
  apply weak_parallel_root hC hm hm3 hn hc hP hh
  obtain ⟨L,hL,f,hf⟩ := hK
  refine ⟨L,hL,(r.toEmbedding.sumMap (Equiv.refl J).toEmbedding).trans f,?_⟩
  have hbase := displays_reindex r (Equiv.refl J) hf
  convert hbase using 1
  ext (k | u) j <;> rfl

private theorem weak_nonzero_col {C : Set (Matroid α)} (hC : ClosedBinaryClass C) (hm : M ∈ C)
    (hm3 : KConnected 3 M) (hn : KConnected 3 N) (hc : 6 ≤ N.E.ncard)
    {P : Matroid α} (hP : P.IsMinor M) {K : Matrix I J F} (hK : RootCopy N K)
    {v : I → F} {lab : I ⊕ (J ⊕ Unit) ↪ α} (hd : Displays (fromCols K (replicateCol Unit v)) lab P)
    (hv : v ≠ 0) : WeakFound C N := by
  classical
  by_cases h : ∀ z, v ≠ stdCols K z
  · exact weak_col hK hn (by omega) hv h ⟨P,(hC M hm).2.1 P hP,lab,hd⟩
  push_neg at h
  obtain ⟨i | j,heq⟩ := h
  · have he : v = Pi.single i 1 := by simpa [stdCols] using heq
    exact weak_unit hC hm hm3 hn hc hP hK i (he ▸ hd)
  have hj : v = K.col j := heq
  obtain ⟨i,hi⟩ : ∃ i, v i ≠ 0 := by by_contra! hz; exact hv (funext hz)
  have h1 : K i j = 1 := (by decide : ∀ a : F, a ≠ 0 → a = 1) _ (by rwa [hj] at hi)
  have hh := display_pivot hd i (.inl j) h1
  have hmat : pivot (fromCols K (replicateCol Unit v)) i (.inl j) =
      fromCols (pivot K i j) (replicateCol Unit (Pi.single i 1)) := by
    ext k (t | u)
    · simp [pivot,fromCols_apply_inl]
    change pivot (fromCols K (replicateCol Unit v)) i (.inl j) k (.inr u) = (Pi.single i 1 : I → F) k
    by_cases hk : k = i
    · subst k; simp [pivot,hj,h1]
    · simp [pivot,hk,hj,h1,Pi.single_apply,Matrix.col,double_zero]
  rw [hmat] at hh
  apply weak_unit hC hm hm3 hn hc hP _ i hh
  obtain ⟨L,hL,l,hroot⟩ := hK
  exact ⟨L,hL,_,display_pivot hroot i j h1⟩

private theorem weak_block_col {R T : Type} [Fintype R] [Fintype T] {C : Set (Matroid α)}
    (hC : ClosedBinaryClass C) (hm : M ∈ C) (hm3 : KConnected 3 M) (hn : KConnected 3 N)
    (hc : 6 ≤ N.E.ncard) {K : Matrix I J F} (hK : RootCopy N K)
    {G : Matrix I T F} {E : Matrix R J F} {L : Matrix R T F} {l : (I ⊕ R) ⊕ (J ⊕ T) ↪ α}
    (hd : Displays (fromBlocks K G E L) l M) (hg : G ≠ 0) : WeakFound C N := by
  obtain ⟨y,hy⟩ : ∃ y, G.col y ≠ 0 := by
    by_contra! h
    exact hg (by ext i j; exact congrFun (h j) i)
  let f : I ↪ I ⊕ R := Function.Embedding.inl
  let g := keepOld (Z := J) (oneAt y)
  obtain ⟨P,hP,hp⟩ := labelled_submatrix hd f g
  have he : (fromBlocks K G E L).submatrix f g = fromCols K (replicateCol Unit (G.col y)) := by
    ext i (j | j) <;> rfl
  rw [he] at hp
  exact weak_nonzero_col hC hm hm3 hn hc hP hK hp hy

/-- The weak splitter theorem, Truemper 6.4.1. A nonzero row or column
connecting the minor to the remaining indices is the first extension. -/
private theorem weak_splitter {C : Set (Matroid α)} (hC : ClosedBinaryClass C) (hm : M ∈ C)
    (hm3 : KConnected 3 M) (hn : KConnected 3 N) (hc : 6 ≤ N.E.ncard)
    (hp : N.IsStrictMinor M) : WeakFound C N := by
  classical
  obtain ⟨U,hU⟩ := N.exists_isBase
  let lab := basisLabels N U
  obtain ⟨K,hK⟩ := display_of_base (l := lab) (basisLabels_range hU.subset_ground).symm
    (binary_minor (hC M hm).1 hp.1) (by rw [basisLabels_rows]; exact hU)
  obtain ⟨w⟩ := larger_of_minor (hC M hm).1 hp.1 hK
  have := finite_display_rows w.label
  have := finite_display_cols w.label
  letI := Fintype.ofFinite w.rows
  letI := Fintype.ofFinite w.cols
  let r := splitEmbedding w.f
  let c := splitEmbedding w.g
  let P := w.matrix.submatrix r c
  let G := P.submatrix Sum.inl Sum.inr
  let E := P.submatrix Sum.inr Sum.inl
  let L := P.submatrix Sum.inr Sum.inr
  let l := (r.toEmbedding.sumMap c.toEmbedding).trans w.label
  have heq : P = fromBlocks K G E L := by
    ext (i | i) (j | j) <;> first | rfl | exact congrFun (congrFun w.block_eq i) j
  have hM : Displays (fromBlocks K G E L) l M := heq ▸ displays_reindex r c w.displays
  have hroot : RootCopy N K := ⟨N,copy_refl _,lab,hK⟩
  by_cases hg : G = 0
  · by_cases he : E = 0
    · have hleft : N.E = firstShore l := by
        apply hK.1.trans
        rw [← first_image,← range_comp]
        congr 1
        funext z
        cases z with
        | inl i => exact (DFunLike.congr_fun w.labels_eq (.inl i)).symm
        | inr j => exact (DFunLike.congr_fun w.labels_eq (.inr j)).symm
      rw [hg,he] at hM
      have hzero := connectivity_firstShore K (0 : Matrix ↥(range w.f)ᶜ ↥(N.E \ U) F) L l hM
      have hlt := ncard_lt_ncard hp.ssubset
      have hc' := ncard_sdiff_add_ncard_of_subset hp.1.subset
      rw [← hleft,Matrix.rank_zero] at hzero
      exact (hm3 1 (by decide) N.E ⟨hp.1.subset,by omega,by omega,by omega⟩).elim
    apply weak_of_dual
    have hh := display_dual hM
    rw [fromBlocks_transpose] at hh
    apply weak_block_col (closed_dual hC) (show M.dual ∈ dualClass C by simpa [dualClass] using hm)
      ((connected_dual M 3).mpr hm3) ((connected_dual N 3).mpr hn) hc (K := K.transpose)
      ⟨N.dual,copy_refl _,_,display_dual hK⟩ hh
    exact fun eq ↦ he (by simpa using congrArg Matrix.transpose eq)
  exact weak_block_col hC hm hm3 hn hc hroot hM hg

end ParallelRoot

section PairGeometry

open Matrix Submodule
local notation "F" => ZMod 2

private def Tri (M : Matroid α) (T : Set α) := M.IsCircuit T ∧ T.ncard = 3

private lemma PairRemoval.size {x y : α} (h : PairRemoval N H x y) : H.E.ncard = N.E.ncard + 2 := by
  have h1 := ncard_sdiff_singleton_add_one h.2.1
  have h2 := ncard_sdiff_singleton_add_one (show x ∈ H.E \ {y} from ⟨h.1,h.2.2.1⟩)
  have h3 := h.2.2.2.card
  change ((H.E \ {y}) \ {x}).ncard = N.E.ncard at h3
  omega

private lemma small_of_contraction {x : α} (hx : M.Indep {x}) (hs : SmallIndep (M.contract {x})) : SmallIndep M := by
  intro U hU hc
  have hg : U \ {x} ⊆ (M.contract {x}).E := sdiff_subset_sdiff_left hU
  have hi := hs _ hg ((ncard_le_ncard (sdiff_subset : U \ {x} ⊆ U)).trans hc)
  exact (hx.contract_indep_iff.mp hi).2.subset (by grind)

private lemma rep_pair {r : ℕ} {A : Matrix (Fin r) α F} (hA : Represents A M) {a b : α}
    (ha : a ∈ M.E) (hb : b ∈ M.E) (hne : a ≠ b) (hna : A.col a ≠ 0) (hnb : A.col b ≠ 0) :
    M.Indep {a,b} ↔ A.col a ≠ A.col b := by
  rw [hA _ (pair_subset ha hb)]
  refine ⟨fun hi h ↦ hne (hi.injOn (mem_insert a {b}) (by simp) h),fun h ↦ ?_⟩
  apply (linearIndepOn_pair_iff A.col hne hna).mpr
  intro c
  rcases (by decide : ∀ c : F, c = 0 ∨ c = 1) c with rfl | rfl
  · simpa using hnb.symm
  · simpa using h

private lemma small_of_injective_rep {r : ℕ} {A : Matrix (Fin r) α F} (hA : Represents A M)
    (hz : ∀ a ∈ M.E, A.col a ≠ 0) (hi : InjOn A.col M.E) : SmallIndep M := by
  intro U hU hc
  by_cases h2 : U.ncard = 2
  · obtain ⟨a,b,hab,rfl⟩ := ncard_eq_two.mp h2
    have ha := hU (mem_insert a {b})
    have hb := hU (show b ∈ ({a,b} : Set α) by simp)
    exact (rep_pair hA ha hb hab (hz _ ha) (hz _ hb)).mpr fun eq ↦ hab (hi ha hb eq)
  rcases (ncard_le_one_iff_eq U.toFinite).mp (by omega) with rfl | ⟨a,rfl⟩
  · exact M.empty_indep
  · exact (hA _ hU).mpr (LinearIndepOn.singleton (hz _ (hU rfl)))

private lemma same_col_swap {r : ℕ} {A : Matrix (Fin r) α F} (hA : Represents A M) {a b : α}
    (ha : a ∈ M.E) (hb : b ∈ M.E) (he : A.col a = A.col b) : M.mapEquiv (Equiv.swap a b) = M := by
  classical
  let σ := Equiv.swap a b
  have hm (i : α) : σ i ∈ M.E ↔ i ∈ M.E := by
    by_cases hi : i = a <;> by_cases hj : i = b <;> simp [σ,Equiv.swap_apply_def,hi,hj,ha,hb]
  have hg : σ '' M.E = M.E := by
    ext i
    rw [Equiv.image_eq_preimage_symm]
    exact hm i
  have hcol : A.col ∘ σ = A.col := by
    funext i
    by_cases hi : i = a <;> by_cases hj : i = b <;> simp [σ,Equiv.swap_apply_def,hi,hj,he]
  apply Matroid.ext_indep (by simpa [Matroid.mapEquiv_ground_eq] using hg)
  intro U hU
  have hU' : U ⊆ M.E := hg ▸ hU
  have hσU : σ '' U ⊆ M.E := by rw [← hg]; exact image_mono hU'
  rw [Matroid.mapEquiv_indep_iff]
  change M.Indep (σ '' U) ↔ M.Indep U
  rw [hA _ hσU,hA _ hU']
  constructor
  · intro h
    simpa only [hcol] using h.comp_of_image σ.injective.injOn
  intro h
  have hh : LinearIndepOn F (A.col ∘ σ) U := by rwa [hcol]
  exact hh.image_of_comp σ _

/-- In a nonsimple extension of a simple minor all parallel pairs involve
the new label. With no loops there is exactly one duplicate column. -/
private theorem unique_parallel {x : α} (hb : Binary M) (hx : x ∈ M.E)
    (hnon : ∀ z ∈ M.E, M.Indep {z}) (hold : SmallIndep (M.delete {x})) (hbad : ¬ SmallIndep M) :
    ∃ b ∈ M.E, x ≠ b ∧ ¬ M.Indep {x,b} ∧ Copy (M.delete {x}) (M.delete {b}) ∧
      ∀ U ⊆ M.E, U.ncard = 2 → ¬ M.Indep U → U = {x,b} := by
  classical
  obtain ⟨r,A,hA⟩ := hb
  have hzero (z : α) (hz : z ∈ M.E) : A.col z ≠ 0 :=
    ((hA {z} (singleton_subset_iff.mpr hz)).mp (hnon z hz)).ne_zero rfl
  have hinj : InjOn A.col (M.E \ {x}) := by
    intro i hi j hj eq
    by_contra hne
    have hI := hold {i,j} (pair_subset hi hj) (ncard_pair hne).le
    exact (rep_pair hA hi.1 hj.1 hne (hzero _ hi.1) (hzero _ hj.1)).mp hI.of_delete eq
  obtain ⟨b,hbE,hxb,heq⟩ : ∃ b ∈ M.E, x ≠ b ∧ A.col x = A.col b := by
    by_contra! hn
    apply hbad (small_of_injective_rep hA hzero _)
    intro i hi j hj eq
    by_cases hix : i = x
    · subst i
      exact by_contra fun h ↦ hn j hj h eq
    by_cases hjx : j = x
    · subst j
      exact by_contra fun h ↦ hn i hi (Ne.symm h) eq.symm
    exact hinj ⟨hi,hix⟩ ⟨hj,hjx⟩ eq
  let σ := Equiv.swap x b
  have hm : M.mapEquiv σ = M := same_col_swap hA hx hbE heq
  have hcopy : Copy (M.delete {x}) (M.delete {b}) := by
    refine ⟨σ,?_⟩
    change (M.delete {x}).mapEmbedding σ.toEmbedding = _
    rw [map_delete,show M.mapEmbedding σ.toEmbedding = M from hm]
    simp [σ]
  refine ⟨b,hbE,hxb,fun h ↦ (rep_pair hA hx hbE hxb (hzero _ hx) (hzero _ hbE)).mp h heq,hcopy,?_⟩
  intro U hU hc hh
  obtain ⟨i,j,hij,rfl⟩ := ncard_eq_two.mp hc
  have hi := hU (mem_insert i {j})
  have hj := hU (show j ∈ ({i,j} : Set α) by simp)
  have he : A.col i = A.col j := by_contra fun hn ↦ hh ((rep_pair hA hi hj hij (hzero _ hi) (hzero _ hj)).mpr hn)
  by_cases hix : i = x
  · subst i
    rw [hinj ⟨hj,hij.symm⟩ ⟨hbE,hxb.symm⟩ (he.symm.trans heq)]
  by_cases hjx : j = x
  · subst j
    rw [hinj ⟨hi,hix⟩ ⟨hbE,hxb.symm⟩ (he.trans heq),Set.pair_comm]
  exact (hij (hinj ⟨hi,hix⟩ ⟨hj,hjx⟩ he)).elim

/-- Contracting a member of a removal pair produces a unique parallel pair.
Lifting it gives the only triangle through the contracted element. -/
private theorem contract_triangle {x y : α} (hp : PairRemoval N H x y) (hb : Binary H)
    (hc : KConnected 3 H) (hn : KConnected 3 N) (hs : 6 ≤ N.E.ncard)
    (hbad : ¬ KConnected 3 (H.contract {y})) :
    ∃ b, x ≠ b ∧ PairRemoval N H b y ∧ Tri H {y,x,b} ∧
      ∀ T, Tri H T → y ∈ T → T = {y,x,b} := by
  classical
  let P := H.contract {y}
  have hcard := hp.size
  have hsimple := small_indep_of_connected hc (by omega)
  have hcosimple := small_indep_of_connected ((connected_dual H 3).mpr hc) (by change 4 ≤ H.E.ncard; omega)
  have hIy : H.Indep {y} := hsimple _ (singleton_subset_iff.mpr hp.2.1) (by simp)
  have hPN : KConnected 3 (P.delete {x}) := hp.2.2.2.connected hn
  have hcard' := hp.2.2.2.card
  change (P.delete {x}).E.ncard = N.E.ncard at hcard'
  have hps := small_indep_of_connected hPN (by omega)
  have hpd := small_indep_of_connected ((connected_dual _ 3).mpr hPN) (by change 4 ≤ (P.delete {x}).E.ncard; omega)
  have hx : x ∈ P.E := ⟨hp.1,hp.2.2.1⟩
  have hIxd : P.dual.Indep {x} := by
    change (H.contract {y}).dual.Indep {x}
    rw [Matroid.dual_contract,Matroid.delete_indep_iff]
    exact ⟨hcosimple _ (singleton_subset_iff.mpr hp.1) (by simp),by simpa using hp.2.2.1⟩
  have hds : SmallIndep P.dual := small_of_contraction hIxd (by
    rw [← Matroid.dual_delete]; exact hpd)
  have hps' : ¬ SmallIndep P := by
    intro h
    exact hbad (connected_one_extra h hds (show (P.delete {x}).IsMinor P from ⟨∅,{x},by simp⟩) hPN
      (by change (P.E \ (P.E \ {x})).ncard ≤ 1; exact (ncard_le_ncard (show P.E \ (P.E \ {x}) ⊆ {x} by grind)).trans (by simp)))
  have hnloop (z : α) (hz : z ∈ P.E) : P.Indep {z} := by
    apply hIy.contract_indep_iff.mpr
    refine ⟨by simpa using hz.2,?_⟩
    rw [singleton_union]
    exact hsimple _ (pair_subset hz.1 hp.2.1) (ncard_pair hz.2).le
  obtain ⟨b,hbP,hxb,hdep,hcopy,hu⟩ := unique_parallel (binary_contract hb (singleton_subset_iff.mpr hp.2.1)) hx hnloop hps hps'
  have hyb : y ≠ b := Ne.symm hbP.2
  have hyx := hp.2.2.1.symm
  have h3 : ({y,x,b} : Set α).ncard = 3 := by rw [ncard_insert_of_notMem (by simp [hyx,hyb]),ncard_pair hxb]
  have ht : Tri H {y,x,b} := by
    refine ⟨triple_of_dep hsimple (insert_subset hp.2.1 (pair_subset hp.1 hbP.1)) h3 ?_,h3⟩
    intro h
    apply hdep (hIy.contract_indep_iff.mpr ⟨by simp [disjoint_singleton_right,hyx,hyb],?_⟩)
    simpa [union_singleton] using h
  refine ⟨b,hxb,⟨hbP.1,hp.2.1,hbP.2,hp.2.2.2.trans hcopy⟩,ht,?_⟩
  intro T hT hy
  have hg : T \ {y} ⊆ P.E := sdiff_subset_sdiff_left hT.1.subset_ground
  have hh := hu (T \ {y}) hg (by rw [ncard_sdiff_singleton_of_mem hy,hT.2]) fun h ↦ hT.1.not_indep
    (by simpa [sdiff_union_of_subset (singleton_subset_iff.mpr hy)] using (hIy.contract_indep_iff.mp h).2)
  calc T = insert y (T \ {y}) := by simp [hy]
       _ = {y,x,b} := by rw [hh]

private def deletable (N H : Matroid α) : Set α := {x | ∃ y, PairRemoval N H x y}
private def contractible (N H : Matroid α) : Set α := {y | ∃ x, PairRemoval N H x y}

private def NoOne (N H : Matroid α) := ∀ P : Matroid α, P.IsMinor H → KConnected 3 P → ¬ OneAbove N P

private lemma noOne_dual (h : NoOne N H) : NoOne N.dual H.dual := by
  rintro P hp hc ⟨L,hl,hstep⟩
  apply h P.dual (by simpa using dual_minor hp) ((connected_dual P 3).mpr hc)
  exact ⟨L.dual,by simpa using hl.dual,step_dual hstep⟩

private theorem triangle_at (hnone : NoOne N H) (hb : Binary H) (hc : KConnected 3 H)
    (hn : KConnected 3 N) (hs : 6 ≤ N.E.ncard) {y : α} (hy : y ∈ contractible N H) :
    ∃ a b, a ≠ b ∧ PairRemoval N H a y ∧ PairRemoval N H b y ∧ Tri H {y,a,b} ∧
      ∀ T, Tri H T → y ∈ T → T = {y,a,b} := by
  obtain ⟨a,ha⟩ := hy
  have hbad : ¬ KConnected 3 (H.contract {y}) := by
    intro h
    apply hnone _ (show (H.contract {y}).IsMinor H from ⟨{y},∅,by simp⟩) h
    exact ⟨_,ha.2.2.2,a,⟨ha.1,ha.2.2.1⟩,Or.inl rfl⟩
  obtain ⟨b,hab,hb',ht,hu⟩ := contract_triangle ha hb hc hn hs hbad
  exact ⟨a,b,hab,ha,hb',ht,hu⟩

private theorem triad_at (hnone : NoOne N H) (hb : Binary H) (hc : KConnected 3 H)
    (hn : KConnected 3 N) (hs : 6 ≤ N.E.ncard) {x : α} (hx : x ∈ deletable N H) :
    ∃ a b, a ≠ b ∧ PairRemoval N H x a ∧ PairRemoval N H x b ∧ Tri H.dual {x,a,b} ∧
      ∀ T, Tri H.dual T → x ∈ T → T = {x,a,b} := by
  obtain ⟨y,hy⟩ := hx
  obtain ⟨a,b,hab,ha,hb',ht,hu⟩ := triangle_at (noOne_dual hnone) (binary_dual hb)
    ((connected_dual H 3).mpr hc) ((connected_dual N 3).mpr hn) hs
    (show x ∈ contractible N.dual H.dual from ⟨y,removal_dual hy⟩)
  exact ⟨a,b,hab,by simpa using removal_dual ha,by simpa using removal_dual hb',ht,hu⟩

private lemma tri_meet_two (hb : Binary H) {T D : Set α} (ht : Tri H T) (hd : Tri H.dual D)
    (hne : (T ∩ D).Nonempty) : (T ∩ D).ncard = 2 := by
  obtain ⟨k,hk⟩ := circuit_meets_evenly hb ht.1 hd.1
  have h1 := hne.ncard_pos
  have h2 := ncard_le_ncard (inter_subset_left : T ∩ D ⊆ T)
  have h3 := ht.2
  omega

private theorem pair_sides_disjoint (hnone : NoOne N H) (hb : Binary H) (hc : KConnected 3 H)
    (hn : KConnected 3 N) (hs : 6 ≤ N.E.ncard) : Disjoint (deletable N H) (contractible N H) := by
  apply disjoint_left.mpr
  intro z hx hy
  obtain ⟨a,b,_,ha,hb',hT,_⟩ := triangle_at hnone hb hc hn hs hy
  let T : Set α := {z,a,b}
  have hX : T ⊆ deletable N H := insert_subset hx (pair_subset ⟨z,ha⟩ ⟨z,hb'⟩)
  have one (i : α) (hi : i ∈ T) : ∃ D, Tri H.dual D ∧ i ∈ D ∧
      ∀ U, Tri H.dual U → i ∈ U → U = D := by
    obtain ⟨p,q,_,_,_,hd,hu⟩ := triad_at hnone hb hc hn hs (hX hi)
    exact ⟨_,hd,by simp,hu⟩
  obtain ⟨D,hd,hzD,hu⟩ := one z (mem_insert ..)
  have hd2 : (T ∩ D).ncard = 2 := tri_meet_two hb hT hd ⟨z,mem_insert ..,hzD⟩
  obtain ⟨w,hwT,hwD⟩ : (T \ D).Nonempty := by
    rw [← ncard_pos]
    have := ncard_inter_add_ncard_sdiff_eq_ncard T D
    have h3 : T.ncard = 3 := hT.2
    omega
  obtain ⟨E,he,hwE,_⟩ := one w hwT
  have he2 : (T ∩ E).ncard = 2 := tri_meet_two hb hT he ⟨w,hwT,hwE⟩
  obtain ⟨v,⟨hv,hvD⟩,_,hvE⟩ : ((T ∩ D) ∩ (T ∩ E)).Nonempty := by
    rw [← ncard_pos]
    have h1 := ncard_union_add_ncard_inter (T ∩ D) (T ∩ E)
    have h2 := ncard_le_ncard (union_subset (inter_subset_left (s := T) (t := D))
      (inter_subset_left (s := T) (t := E)))
    have h3 : T.ncard = 3 := hT.2
    omega
  obtain ⟨_,_,_,uniq⟩ := one v hv
  exact hwD (((uniq E he hvE).trans (uniq D hd hvD).symm) ▸ hwE)

private lemma triple_sum {r : ℕ} {A : Matrix (Fin r) α F} (hA : Represents A H) {a b c : α}
    (h : H.IsCircuit {a,b,c}) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    A.col c = A.col a + A.col b := by
  have eq := circuit_sum hA h
  simp only [colSum,toFinset_insert,toFinset_singleton] at eq
  rw [Finset.sum_insert (by simp [hab,hac]),Finset.sum_insert (by simp [hbc]),Finset.sum_singleton,← add_assoc] at eq
  have hdouble : A.col c + A.col c = 0 := funext fun i ↦ double_zero (A i c)
  calc A.col c = (A.col a + A.col b + A.col c) + A.col c := by rw [eq,zero_add]
       _ = A.col a + A.col b := by rw [add_assoc,hdouble,add_zero]

private lemma triangle_third_unique (hb : Binary H) (hs : SmallIndep H) {a b c d : α} (hab : a ≠ b)
    (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d)
    (ht : Tri H {a,b,c}) (hu : Tri H {a,b,d}) : c = d := by
  obtain ⟨r,A,hA⟩ := hb
  have he := (triple_sum hA ht.1 hab hac hbc).trans (triple_sum hA hu.1 hab had hbd).symm
  by_contra hcd
  have hg : ({c,d} : Set α) ⊆ H.E := pair_subset (ht.1.subset_ground (by simp)) (hu.1.subset_ground (by simp))
  have hi := (hA _ hg).mp (hs _ hg (ncard_pair hcd).le)
  exact hcd (hi.injOn (mem_insert c {d}) (by simp) he)

/-- If a triad centred at a deletable element meets a triangle centred
at a contractible element, the two centres are both in the intersection. -/
private theorem spoke_incident {X Y : Set α} (hdj : Disjoint X Y) (hb : Binary H) {x a b y p q : α}
    (hx : x ∈ X) (ha : a ∈ X) (hb' : b ∈ X) (hy : y ∈ Y) (hp : p ∈ Y) (hq : q ∈ Y)
    (ht : Tri H {y,a,b}) (hd : Tri H.dual {x,p,q}) : (x = a ∨ x = b) ↔ (y = p ∨ y = q) := by
  have hdis {u v : α} (hu : u ∈ X) (hv : v ∈ Y) : u ≠ v := fun h ↦ disjoint_left.mp hdj hu (h ▸ hv)
  have hay := hdis ha hy
  have hby := hdis hb' hy
  have hxy := hdis hx hy
  have hap := hdis ha hp
  have haq := hdis ha hq
  have hbp := hdis hb' hp
  have hbq := hdis hb' hq
  constructor
  · intro hor
    by_contra h
    have he : ({y,a,b} : Set α) ∩ {x,p,q} = {x} := by ext z; simp only [mem_inter_iff,mem_insert_iff,mem_singleton_iff]; grind
    have hh := circuit_meets_evenly hb ht.1 hd.1
    simp [he] at hh
  intro hor
  by_contra h
  have he : ({y,a,b} : Set α) ∩ {x,p,q} = {y} := by ext z; simp only [mem_inter_iff,mem_insert_iff,mem_singleton_iff]; grind
  have hh := circuit_meets_evenly hb ht.1 hd.1
  simp [he] at hh

private lemma Tri.rotate {M : Matroid α} {a b c : α} (h : Tri M {a,b,c}) : Tri M {b,c,a} := by
  rwa [show ({b,c,a} : Set α) = {a,b,c} by ext z; simp only [mem_insert_iff,mem_singleton_iff]; tauto]

private lemma Tri.swap_ends {M : Matroid α} {a b c : α} (h : Tri M {a,b,c}) : Tri M {a,c,b} := by
  rwa [Set.pair_comm c b]

private def pairGraph (N H : Matroid α) : SimpleGraph ↥(deletable N H) where
  Adj x z := x ≠ z ∧ ∃ y ∈ contractible N H, Tri H {y,x.val,z.val} ∧ PairRemoval N H x y ∧ PairRemoval N H z y
  symm := ⟨fun _ _ ⟨hne,y,hy,ht,ha,hb⟩ ↦ ⟨hne.symm,y,hy,ht.swap_ends,hb,ha⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

private theorem exists_spoke_cycle (hnone : NoOne N H) (hb : Binary H) (hc : KConnected 3 H)
    (hn : KConnected 3 N) (hs : 6 ≤ N.E.ncard) {x y : α} (hp : PairRemoval N H x y) :
    ∃ r, 3 ≤ r ∧ Nonempty (SimpleGraph.Copy (SimpleGraph.cycleGraph r) (pairGraph N H)) := by
  classical
  let X := deletable N H
  let Y := contractible N H
  let G := pairGraph N H
  have : Nonempty ↥X := ⟨⟨x,y,hp⟩⟩
  have hdj := pair_sides_disjoint hnone hb hc hn hs
  have hdis {x y : α} (hx : x ∈ X) (hy : y ∈ Y) : x ≠ y := fun h ↦ disjoint_left.mp hdj hx (h ▸ hy)
  have hsimple := small_indep_of_connected hc (by have := hp.size; omega)
  have degree (u : ↥X) : 2 ≤ G.degree u := by
    obtain ⟨p,q,hpq,hp',hq',hd,_⟩ := triad_at hnone hb hc hn hs u.property
    have hpY : p ∈ Y := ⟨u.val,hp'⟩
    have hqY : q ∈ Y := ⟨u.val,hq'⟩
    have nbr {v : α} (hv : v ∈ Y) (h : v = p ∨ v = q) :
        ∃ z : ↥X, G.Adj u z ∧ Tri H {v,u.val,z.val} := by
      obtain ⟨a,b,hab,ha,hb',ht,_⟩ := triangle_at hnone hb hc hn hs hv
      have haX : a ∈ X := ⟨v,ha⟩
      have hbX : b ∈ X := ⟨v,hb'⟩
      obtain eq | eq := (spoke_incident hdj hb u.property haX hbX hv hpY hqY ht hd).mpr h
      · refine ⟨⟨b,hbX⟩,⟨fun e ↦ hab (eq.symm.trans (congrArg Subtype.val e)),v,hv,?_,?_,hb'⟩,?_⟩
        all_goals rwa [eq]
      refine ⟨⟨a,haX⟩,⟨fun e ↦ hab ((congrArg Subtype.val e).symm.trans eq),v,hv,?_,?_,ha⟩,?_⟩
      · rw [eq]; exact ht.swap_ends
      · rwa [eq]
      · rw [eq]; exact ht.swap_ends
    obtain ⟨z,hz,ht⟩ := nbr hpY (Or.inl rfl)
    obtain ⟨w,hw,ht'⟩ := nbr hqY (Or.inr rfl)
    apply Finset.one_lt_card_iff.mpr
    refine ⟨z,w,(G.mem_neighborFinset u z).mpr hz,(G.mem_neighborFinset u w).mpr hw,?_⟩
    rintro rfl
    exact hpq (triangle_third_unique hb hsimple (fun eq ↦ hz.1 (Subtype.ext eq))
      (hdis u.2 hpY) (hdis u.2 hqY) (hdis z.2 hpY) (hdis z.2 hqY) ht.rotate ht'.rotate)
  have hh : ∑ _ : ↥X, 2 ≤ ∑ x, G.degree x := Finset.sum_le_sum fun i _ ↦ degree i
  rw [Finset.sum_const,Finset.card_univ,smul_eq_mul,G.sum_degrees_eq_twice_card_edges] at hh
  have hcard : Nat.card ↥X ≤ G.edgeSet.ncard := by
    rw [Nat.card_eq_fintype_card,← G.coe_edgeFinset,ncard_coe_finset]
    omega
  obtain ⟨w,p,hw⟩ := G.exists_isCycle_of_card_le hcard
  exact ⟨p.length,hw.three_le_length,(SimpleGraph.cycleGraph_isContained_iff hw.three_le_length).mpr ⟨w,p,hw,rfl⟩⟩

open Fin.NatCast

private lemma cycle_shift {r : ℕ} [NeZero r] (i : Fin r) {k : ℕ} (hk : 0 < k) (hr : k < r) : i + (k : Fin r) ≠ i := by
  rw [ne_eq,add_eq_left,Fin.natCast_eq_zero]
  exact Nat.not_dvd_of_pos_of_lt hk hr

private lemma cycle_next {r : ℕ} [NeZero r] (hr : 3 ≤ r) (i : Fin r) : i+1 ≠ i := by
  simpa using cycle_shift i (k := 1) (by decide) (by omega)

private lemma cycle_edge {r : ℕ} [NeZero r] (hr : 3 ≤ r) {i j : Fin r} (h : ({i,i+1} : Set (Fin r)) = {j,j+1}) : i = j := by
  rcases pair_eq_pair_iff.mp h with ⟨hh,_⟩ | ⟨h₁,h₂⟩
  · exact hh
  have hh : i + (2 : Fin r) = i := by rw [show (2 : Fin r) = 1+1 by norm_num,← add_assoc,h₂,← h₁]
  exact (cycle_shift i (k := 2) (by decide) (by omega) (by simpa using hh)).elim

private structure PairFan (N H : Matroid α) (r : ℕ) [NeZero r] where
  s : Fin r ↪ α
  t : Fin r ↪ α
  distinct : ∀ i j, s i ≠ t j
  triangles : ∀ i, Tri H {s i,s (i+1),t i}
  triads : ∀ i, Tri H.dual {s i,t i,t (i-1)}
  paired : ∀ i, PairRemoval N H (s i) (t i)

private theorem fan_of_cycle (hnone : NoOne N H) (hb : Binary H) (hc : KConnected 3 H)
    (hn : KConnected 3 N) (hs : 6 ≤ N.E.ncard) {r : ℕ} [NeZero r] (hr : 3 ≤ r)
    (c : SimpleGraph.Copy (SimpleGraph.cycleGraph r) (pairGraph N H)) : Nonempty (PairFan N H r) := by
  classical
  let s : Fin r ↪ α := ⟨fun i ↦ (c i).val,Subtype.val_injective.comp c.injective⟩
  have hsX (i : Fin r) : s i ∈ deletable N H := (c i).2
  have adj (i : Fin r) : (pairGraph N H).Adj (c i) (c (i+1)) := by
    apply c.toHom.map_rel'
    apply SimpleGraph.cycleGraph_adj'.mpr
    exact Or.inr (by rw [add_sub_cancel_left,Fin.val_one',Nat.mod_eq_of_lt (by omega)])
  have edge (i : Fin r) : ∃ y ∈ contractible N H, Tri H {y,s i,s (i+1)} ∧
      PairRemoval N H (s i) y ∧ PairRemoval N H (s (i+1)) y := (adj i).2
  choose t htY ht hp hp' using edge
  have hdj := pair_sides_disjoint hnone hb hc hn hs
  have hst (i j : Fin r) : s i ≠ t j := fun eq ↦ disjoint_left.mp hdj (hsX i) (eq ▸ htY j)
  let T (i : Fin r) : Set α := {t i,s i,s (i+1)}
  have hpre (i : Fin r) : s ⁻¹' T i = {i,i+1} := by ext u; simp [T,s.injective.eq_iff,hst]
  have hti : Function.Injective t := by
    intro i j hij
    obtain ⟨_,_,_,_,_,_,hu⟩ := triangle_at hnone hb hc hn hs (htY i)
    have eq : T i = T j := (hu _ (ht i) (mem_insert ..)).trans
      (hu _ (ht j) (hij ▸ mem_insert ..)).symm
    exact cycle_edge hr ((hpre i).symm.trans ((congrArg (preimage s) eq).trans (hpre j)))
  refine ⟨⟨s,⟨t,hti⟩,hst,fun i ↦ (ht i).rotate,?_,hp⟩⟩
  intro i
  obtain ⟨p,q,_,hsp,hsq,hd,_⟩ := triad_at hnone hb hc hn hs (hsX i)
  have hep (j : Fin r) (he : s i = s j ∨ s i = s (j+1)) : t j = p ∨ t j = q :=
    (spoke_incident hdj hb (hsX i) (hsX j) (hsX (j+1)) (htY j) ⟨s i,hsp⟩ ⟨s i,hsq⟩ (ht j) hd).mp he
  have hp₁ := hep i (Or.inl rfl)
  have hp₂ := hep (i-1) (Or.inr (by rw [sub_add_cancel]))
  have H₁ : t i ∈ ({s i,p,q} : Set α) := by simp only [mem_insert_iff,mem_singleton_iff]; tauto
  have H₂ : t (i-1) ∈ ({s i,p,q} : Set α) := by simp only [mem_insert_iff,mem_singleton_iff]; tauto
  have hne : t i ≠ t (i-1) := by
    intro eq
    have he := hti eq
    exact cycle_next hr i (by nth_rw 1 [he]; rw [sub_add_cancel])
  have hcard : ({s i,t i,t (i-1)} : Set α).ncard = 3 := by
    rw [ncard_insert_of_notMem (by simp [hst]),ncard_pair hne]
  have heq : ({s i,t i,t (i-1)} : Set α) = {s i,p,q} :=
    eq_of_subset_of_ncard_le (insert_subset (mem_insert ..) (pair_subset H₁ H₂)) (hcard ▸ hd.2.le)
  exact heq ▸ hd

private def PairFan.label {r : ℕ} [NeZero r] (w : PairFan N H r) : Fin (r+r) ↪ α where
  toFun := Fin.addCases w.s w.t
  inj' := by
    intro a b
    induction a using Fin.addCases <;> induction b using Fin.addCases <;>
      simp only [Fin.addCases_left,Fin.addCases_right,w.s.injective.eq_iff,w.t.injective.eq_iff,Fin.castAdd_inj,Fin.natAdd_inj]
    · exact id
    · exact fun he ↦ (w.distinct _ _ he).elim
    · exact fun he ↦ (w.distinct _ _ he.symm).elim
    · exact id

private lemma PairFan.spoke {r : ℕ} [NeZero r] (w : PairFan N H r) (i : Fin r) :
    w.label (spoke i) = w.s i := by
  change Fin.addCases (motive := fun _ ↦ α) w.s w.t (Fin.castAdd r i) = _
  rw [Fin.addCases_left]

private lemma PairFan.rim {r : ℕ} [NeZero r] (w : PairFan N H r) (i : Fin r) :
    w.label (rim i) = w.t i := by
  change Fin.addCases (motive := fun _ ↦ α) w.s w.t (Fin.natAdd r i) = _
  rw [Fin.addCases_right]

private theorem pairFan_standard {r : ℕ} [NeZero r] (hr : 3 ≤ r) (w : PairFan N H r)
    (hb : Binary H) (hc : KConnected 3 H) :
    ∃ W : Matroid (Fin (r+r)), IsStandardWheel r W ∧ W.mapEmbedding w.label = H := by
  classical
  obtain ⟨n,A,hA⟩ := hb
  let D (i : Fin r) : Set α := {w.s i,w.t i,w.t (i-1)}
  have row (i : Fin r) : ∃ f : (Fin n → F) →ₗ[F] F, ∀ z ∈ H.E, f (A.col z) = if z ∈ D i then 1 else 0 := by
    obtain ⟨f,hf⟩ := cocircuit_functional hA (w.triads i).1
    refine ⟨f,fun z hz ↦ ?_⟩
    by_cases h : z ∈ D i <;> simpa only [← show D i = {w.s i,w.t i,w.t (i-1)} from rfl,h,if_pos,if_neg] using hf z hz
  choose f hf using row
  let P := LinearMap.pi f
  let g := Fintype.linearCombination F (fun i ↦ A.col (w.s i))
  have leftSpoke (i : Fin r) : P (A.col (w.s i)) = Pi.single i 1 := by
    funext j
    change f j (A.col (w.s i)) = _
    rw [hf j _ (w.paired i).1]
    simp only [D,mem_insert_iff,mem_singleton_iff,w.s.injective.eq_iff,w.distinct,or_false,Pi.single_apply]
    by_cases he : i = j <;> simp_all [eq_comm]
  have leftMap : P.comp g = LinearMap.id := (Pi.basisFun F (Fin r)).ext fun i ↦ by simp [g,leftSpoke]
  have leftInv (v) : P (g v) = v := DFunLike.congr_fun leftMap v
  have hinj : Function.Injective g := (show Function.LeftInverse P g from leftInv).injective
  have hcol (z : Fin (r+r)) : A.col (w.label z) = g ((wheelMatrix r).col z) := by
    induction z using Fin.addCases with
    | left i =>
      rw [w.spoke,spoke_col]
      simp [g]
    | right i =>
      rw [w.rim,rim_col,map_add]
      have hnext : wheelNext i = i+1 := Fin.ext (by
        simp only [wheelNext,Fin.val_add,Fin.val_one',Nat.mod_eq_of_lt (show 1 < r by omega)])
      rw [hnext]
      simpa [g] using triple_sum hA (w.triangles i).1
        (fun eq ↦ cycle_next hr i (w.s.injective eq).symm) (w.distinct _ _) (w.distinct _ _)
  let U := range w.label
  have hU : U ⊆ H.E := by
    rintro _ ⟨z,rfl⟩
    induction z using Fin.addCases with
    | left i => rw [w.spoke]; exact (w.paired i).1
    | right i => rw [w.rim]; exact (w.paired i).2.1
  have hspan : span F (A.col '' U) ≤ LinearMap.range g := by
    apply span_le.mpr
    rintro _ ⟨_,⟨i,rfl⟩,rfl⟩
    exact ⟨_,(hcol i).symm⟩
  have hker : span F (A.col '' (H.E \ U)) ≤ LinearMap.ker P := by
    apply span_le.mpr
    rintro _ ⟨z,hz,rfl⟩
    change P (A.col z) = 0
    ext i
    change f i (A.col z) = 0
    rw [hf i _ hz.1,if_neg]
    rintro (he | he | he)
    · exact hz.2 ⟨spoke i,(w.spoke i).trans he.symm⟩
    · exact hz.2 ⟨rim i,(w.rim i).trans he.symm⟩
    · exact hz.2 ⟨rim (i-1),(w.rim _).trans he.symm⟩
  have hbot : span F (A.col '' U) ⊓ span F (A.col '' (H.E \ U)) = ⊥ := by
    apply le_antisymm _ bot_le
    rintro u ⟨h₁,h₂⟩
    obtain ⟨v,rfl⟩ := hspan h₁
    have he : v = 0 := (leftInv v).symm.trans (hker h₂)
    simp [he]
  have hsup : span F (A.col '' U) ⊔ span F (A.col '' (H.E \ U)) = span F (A.col '' H.E) := by
    rw [← Submodule.span_union,← image_union,union_sdiff_cancel hU]
  have heq : U = H.E := by
    apply hU.antisymm
    intro z hz
    by_contra hout
    apply hc 1 (by decide) U ⟨hU,(show U.Nonempty from ⟨w.s 0,spoke 0,w.spoke 0⟩).ncard_pos,
      (show (H.E \ U).Nonempty from ⟨z,hz,hout⟩).ncard_pos,?_⟩
    have hh := Submodule.finrank_sup_add_finrank_inf_eq (span F (A.col '' U)) (span F (A.col '' (H.E \ U)))
    rw [hsup,hbot,finrank_bot,add_zero] at hh
    rw [connectivity,rank_columns hA hU,rank_columns hA sdiff_subset,rank_columns hA Subset.rfl,← hh]
    omega
  obtain ⟨W,hw,_⟩ := existsUnique_standardWheel r
  refine ⟨W,hw,Matroid.ext_indep (by rw [Matroid.mapEmbedding_ground_eq,hw.1,image_univ]; exact heq) ?_⟩
  intro Y hY
  have heY : Y ⊆ H.E := by simpa only [Matroid.mapEmbedding_ground_eq,hw.1,image_univ,← heq] using hY
  obtain ⟨X,hX,rfl⟩ := subset_image_iff.mp hY
  rw [Matroid.mapEmbedding,Matroid.map_image_indep_iff hX,hw.2 X hX,hA _ heY]
  have eqv : LinearIndepOn F (A.col ∘ w.label) X ↔ LinearIndepOn F (g ∘ (wheelMatrix r).col) X :=
    linearIndepOn_congr fun i _ ↦ hcol i
  have hi := eqv.trans (g.linearIndepOn_iff_of_injOn hinj.injOn)
  exact hi.symm.trans ⟨fun h ↦ h.image_of_comp w.label A.col,fun h ↦ h.comp_of_image w.label.injective.injOn⟩

private lemma spoke_ne_rim {r : ℕ} (i j : Fin r) : spoke i ≠ rim j := by
  intro eq
  have he := congrArg Fin.val eq
  simp only [spoke,rim,Fin.val_castAdd,Fin.val_natAdd] at he
  omega

private lemma surviving_complement (r : ℕ) : (range (survivingEdges r))ᶜ = {spoke (Fin.last r),rim (Fin.last r)} := by
  let S : Set (Fin ((r+1)+(r+1))) := {spoke (Fin.last r),rim (Fin.last r)}
  suffices h : range (survivingEdges r) = Sᶜ by rw [h,compl_compl]
  apply eq_of_subset_of_ncard_le (ht := toFinite _)
  · rintro _ ⟨z,rfl⟩
    induction z using Fin.addCases with
    | left i =>
      change survivingEdges r (spoke i) ∉ ({spoke (Fin.last r),rim (Fin.last r)} : Set _)
      rw [surviving_spoke]
      simp only [mem_insert_iff,mem_singleton_iff,spoke_ne_rim,or_false,spoke,ne_eq,Fin.castAdd_inj]
      exact Fin.castSucc_ne_last i
    | right i =>
      change survivingEdges r (rim i) ∉ ({spoke (Fin.last r),rim (Fin.last r)} : Set _)
      rw [surviving_rim]
      simp only [mem_insert_iff,mem_singleton_iff,(spoke_ne_rim _ _).symm,false_or,rim,ne_eq,Fin.natAdd_inj]
      exact Fin.castSucc_ne_last i
  have hc := ncard_add_ncard_compl S
  rw [show S.ncard = 2 from ncard_pair (spoke_ne_rim (Fin.last r) (Fin.last r)),Nat.card_eq_fintype_card,Fintype.card_fin] at hc
  rw [ncard_range_of_injective (survivingEdges r).injective,Nat.card_eq_fintype_card,Fintype.card_fin]
  omega

private theorem standard_trim {r : ℕ} [NeZero r] {L : Matroid (Fin (r+r))} {W : Matroid (Fin ((r+1)+(r+1)))}
    (hl : IsStandardWheel r L) (hw : IsStandardWheel (r+1) W) :
    L.mapEmbedding (survivingEdges r) = (W.contract {rim (Fin.last r)}).delete {spoke (Fin.last r)} := by
  rw [standardWheel_restrict hl hw,surviving_complement,Matroid.delete_eq_delete_iff,Matroid.contract_ground]
  ext z
  simp only [mem_inter_iff,mem_sdiff,mem_insert_iff,mem_singleton_iff]
  tauto

private theorem strong_pair {x y : α} (hp : PairRemoval N H x y) (hnone : NoOne N H) (hb : Binary H)
    (hc : KConnected 3 H) (hn : KConnected 3 N) (hs : 6 ≤ N.E.ncard) :
    ∃ L, Copy N L ∧ WheelStep L H := by
  obtain ⟨r,hr,⟨c⟩⟩ := exists_spoke_cycle hnone hb hc hn hs hp
  have : NeZero r := ⟨by omega⟩
  obtain ⟨w⟩ := fan_of_cycle hnone hb hc hn hs hr c
  obtain ⟨W,hw,hWH⟩ := pairFan_standard hr w hb hc
  have hwl : IsWheelOfOrder r H := ⟨W,w.label,hw,hWH⟩
  have hcard := wheel_card hwl
  have hsize := hp.size
  cases r with
  | zero => omega
  | succ r =>
    have hr' : 3 ≤ r := by omega
    have : NeZero r := ⟨by omega⟩
    obtain ⟨L,hL,_⟩ := existsUnique_standardWheel r
    let i := Fin.last r
    have hpair := w.paired i
    refine ⟨_,hpair.2.2.2,H.contract_delete_isMinor _ _,r,hr',?_,hwl⟩
    refine ⟨L,(survivingEdges r).trans w.label,hL,?_⟩
    rw [← map_comp,standard_trim hL hw,map_delete,map_contract,image_singleton,image_singleton,
      w.spoke,w.rim,hWH]

end PairGeometry

section Ascent

private theorem Copy.binary {L : Matroid α} (h : Copy N L) (hb : Binary N) : Binary L := by
  obtain ⟨σ,rfl⟩ := h
  obtain ⟨r,A,hA⟩ := hb
  let K : Matrix (Fin r) α (ZMod 2) := fun i x ↦ A i (σ.symm x)
  refine ⟨r,K,fun X hX ↦ ?_⟩
  have hg : σ.symm '' X ⊆ N.E := by
    intro z hz
    obtain ⟨w,hw,rfl⟩ := hz
    obtain ⟨u,hu,eq⟩ := hX hw
    simpa [← eq] using hu
  rw [Matroid.mapEquiv_indep_iff,hA _ hg]
  change LinearIndepOn (ZMod 2) A.col (σ.symm '' X) ↔ LinearIndepOn (ZMod 2) (A.col ∘ σ.symm) X
  exact ⟨fun h ↦ h.comp_of_image σ.symm.injective.injOn,fun h ↦ h.image_of_comp σ.symm _⟩

private def minorClass (M : Matroid α) : Set (Matroid α) := {H | ∃ P, P.IsMinor M ∧ Copy H P}

private theorem minorClass_closed (hb : Binary M) : ClosedBinaryClass (minorClass M) := by
  rintro H ⟨P,hP,hHP⟩
  refine ⟨hHP.symm.binary (binary_minor hb hP),?_,?_⟩
  · intro Q hQ
    obtain ⟨τ,he⟩ := hHP
    have hh : (Q.mapEquiv τ).IsMinor (H.mapEquiv τ) := minor_map τ.toEmbedding hQ
    exact ⟨Q.mapEquiv τ,(he ▸ hh : (Q.mapEquiv τ).IsMinor P).trans hP,τ,rfl⟩
  intro σ
  exact ⟨P,hP,(show Copy H (H.mapEquiv σ) from ⟨σ,rfl⟩).symm.trans hHP⟩

private theorem strong_in_class {C : Set (Matroid α)} (hC : ClosedBinaryClass C) (hm : M ∈ C)
    (hm3 : KConnected 3 M) (hn : KConnected 3 N) (hs : 6 ≤ N.E.ncard) (hp : N.IsStrictMinor M) :
    ∃ H ∈ C, KConnected 3 H ∧ ∃ L, Copy N L ∧ (SingleStep L H ∨ WheelStep L H) := by
  obtain ⟨H,hH,hconn,hstep | ⟨x,y,hpair⟩⟩ := weak_splitter hC hm hm3 hn hs hp
  · obtain ⟨L,hL,ht⟩ := hstep
    exact ⟨H,hH,hconn,L,hL,Or.inl ht⟩
  by_cases hsingle : ∃ P, P.IsMinor H ∧ KConnected 3 P ∧ OneAbove N P
  · obtain ⟨P,hP,hc,⟨L,hL,hstep⟩⟩ := hsingle
    exact ⟨P,(hC H hH).2.1 P hP,hc,L,hL,Or.inl hstep⟩
  have hnone : NoOne N H := fun P hP hc ho ↦ hsingle ⟨P,hP,hc,ho⟩
  obtain ⟨L,hL,hw⟩ := strong_pair hpair hnone (hC H hH).1 hconn hn hs
  exact ⟨H,hH,hconn,L,hL,Or.inr hw⟩

/-- A single ascent can be chosen inside the given host after relabelling
the specified minor. A two-element ascent consists of consecutive wheels. -/
theorem splitterAscent : HasSplitterAscent := by
  intro α _ M N hb hm hn hs hp
  obtain ⟨σ,hσ⟩ := hp
  have hR : Copy N (N.mapEquiv σ) := ⟨σ,rfl⟩
  obtain ⟨P,hP,hc,L,hL,hstep⟩ := strong_in_class (minorClass_closed hb)
    (show M ∈ minorClass M from ⟨M,Matroid.IsMinor.refl,copy_refl _⟩) hm (hR.connected hn) (hR.card ▸ hs) hσ
  obtain ⟨Q,hQ,τ,rfl⟩ := hP
  have hfirst := (hR.trans hL).trans (show Copy L (L.mapEquiv τ) from ⟨τ,rfl⟩)
  obtain ⟨ρ,hρ⟩ := hfirst
  refine ⟨ρ,P.mapEquiv τ,hQ,(connected_map τ.toEmbedding).mpr hc,?_⟩
  rw [hρ]
  exact hstep.imp (step_map τ.toEmbedding) (wheelStep_map τ)

end Ascent

theorem main : Statement := by
  have nested := nested_of_ascent splitterAscent
  exact ⟨nested,fun _ _ C hC ↦
    ⟨splitterCriterion_of_nested nested hC,inducedSeparationCriterion hC,singleElementSeparationCriterion hC⟩⟩

end GroupOptimization.Splitter
