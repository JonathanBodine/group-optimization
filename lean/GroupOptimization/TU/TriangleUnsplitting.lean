import GroupOptimization.Statements.TriangleSums
import GroupOptimization.Matroid.BinaryRegular

/-! # R12 connectivity and unsplitting disjoint triangles -/

namespace GroupOptimization.TriangleSums

open BinaryMatroids Set Matrix

private abbrev F := ZMod 2
private abbrev A := tableau r12Block

/-- The selected columns belong to the shore, have trivial kernel, and span it. -/
private abbrev BasisCert {k : ℕ} (X : Set (Fin 12)) (b : Fin k → Fin 12) : Prop :=
  (∀ i, b i ∈ X) ∧
  (∀ w : Fin k → F, (A.submatrix id b).mulVec w = 0 → w = 0) ∧
  ∀ j ∈ X, ∃ w : Fin k → F, (A.submatrix id b).mulVec w = A.col j

private theorem rank_of_cert {R : Matroid (Fin 12)} (hR : IsR12 R) {X : Set (Fin 12)}
    {k : ℕ} {b : Fin k → Fin 12} (h : BasisCert X b) : rank R X = k := by
  let B := A.submatrix id b
  have hi : Function.Injective B.mulVecLin := by
    apply (LinearMap.ker_eq_bot.mp ?_)
    exact LinearMap.ker_eq_bot'.mpr h.2.1
  have hs : Submodule.span F (A.col '' X) = LinearMap.range B.mulVecLin := by
    apply le_antisymm
    · apply Submodule.span_le.mpr
      rintro _ ⟨j, hj, rfl⟩
      exact h.2.2 j hj
    · rw [B.range_mulVecLin]
      apply Submodule.span_mono
      rintro _ ⟨i, rfl⟩
      exact ⟨b i, h.1 i, rfl⟩
  rw [rank_columns hR.2 (hR.1.symm ▸ subset_univ _), hs,
    LinearMap.finrank_range_of_inj hi, Module.finrank_fin_fun]

private def replacePivot (missing pivot spare : Fin 12) : Fin 12 :=
  if pivot = missing then spare else pivot

-- After a deletion, replace a missing basis column by another column on the same shore.
private def basisA (c : Fin 12) : Fin 4 → Fin 12 :=
  ![replacePivot c 0 8, replacePivot c 1 9, replacePivot c 4 8, replacePivot c 5 9]

private def basisB (c : Fin 12) : Fin 4 → Fin 12 :=
  ![replacePivot c 2 7, replacePivot c 3 7, replacePivot c 6 7, replacePivot c 10 11]

section Certificates

set_option maxRecDepth 16000
set_option maxHeartbeats 4000000

private theorem certA : BasisCert a12 ![0, 1, 4, 5] := by
  unfold BasisCert a12
  decide

private theorem certB : BasisCert b12 ![2, 3, 6, 10] := by
  unfold BasisCert b12 a12
  decide

private theorem certInsertA : ∀ c ∈ b12, BasisCert (a12 ∪ {c}) ![0, 1, 4, 5, c] := by
  unfold BasisCert b12 a12
  decide

private theorem certInsertB : ∀ c ∈ a12, BasisCert (b12 ∪ {c}) ![2, 3, 6, 10, c] := by
  unfold BasisCert b12 a12
  decide

private theorem certEraseA : ∀ c ∈ a12, BasisCert (a12 \ {c}) (basisA c) := by
  unfold BasisCert a12
  decide

private theorem certEraseB : ∀ c ∈ b12, BasisCert (b12 \ {c}) (basisB c) := by
  unfold BasisCert b12 a12
  decide

private theorem certGround : BasisCert univ (Fin.castAdd 6) := by
  have hid : A.submatrix id (Fin.castAdd 6) = 1 := by decide
  refine ⟨fun _ ↦ trivial, ?_, ?_⟩
  · simp [hid]
  · intro j _
    exact ⟨A.col j, by simp [hid]⟩

end Certificates

private theorem barrier : R12Barrier := by
  intro R hR
  have hA := rank_of_cert hR certA
  have hB := rank_of_cert hR certB
  have hE : rank R R.E = 6 := hR.1.symm ▸ rank_of_cert hR certGround
  have hAc : R.E \ a12 = b12 := by rw [hR.1]; ext; simp [b12]
  have hBc : R.E \ b12 = a12 := by rw [hR.1]; simp [b12]
  refine ⟨hA, hB, hE, ?_, ?_, ?_⟩
  · simp [connectivity, hAc, hA, hB, hE]
  · intro c hc
    have he : R.E \ (a12 ∪ {c}) = (R.E \ a12) \ {c} := by tauto_set
    rw [connectivity, he, hAc, rank_of_cert hR (certInsertA c hc),
      rank_of_cert hR (certEraseB c hc), hE]
  · intro c hc
    have he : R.E \ (b12 ∪ {c}) = (R.E \ b12) \ {c} := by tauto_set
    rw [connectivity, he, hBc, rank_of_cert hR (certInsertB c hc),
      rank_of_cert hR (certEraseA c hc), hE]

variable {α : Type} {M : Matroid α}
  {S : Set (Set α)} {T X Y : Set α} {e : α}

/-- An ordered pair of complementary shores in the ground set. -/
private def Cut (M : Matroid α) (X Y : Set α) : Prop := X ⊆ M.E ∧ Y = M.E \ X

private theorem Cut.swap (h : Cut M X Y) : Cut M Y X := by
  obtain ⟨hX, rfl⟩ := h
  exact ⟨sdiff_subset, (sdiff_sdiff_cancel_left hX).symm⟩

private theorem Cut.move (h : Cut M X Y) (he : e ∈ Y) :
    Cut M (insert e X) (Y \ {e}) := by
  obtain ⟨hX, rfl⟩ := h
  refine ⟨insert_subset he.1 hX, ?_⟩
  ext x
  simp only [mem_sdiff, mem_singleton_iff, mem_insert_iff]
  tauto

private def Minority (T X Y : Set α) (e : α) : Prop :=
  e ∈ T ∧ e ∈ Y ∧ T \ {e} ⊆ X

private theorem position (h : Cut M X Y) (hT : T ⊆ M.E) (hc : T.ncard = 3) :
    T ⊆ X ∨ T ⊆ Y ∨ (∃ e, Minority T X Y e) ∨ (∃ e, Minority T Y X e) := by
  obtain ⟨x, y, z, _, _, _, rfl⟩ := ncard_eq_three.mp hc
  obtain ⟨_, rfl⟩ := h
  simp only [insert_subset_iff, singleton_subset_iff] at hT ⊢
  simp only [Minority, subset_def, mem_sdiff, mem_insert_iff, mem_singleton_iff]
  by_cases hx : x ∈ X <;> by_cases hy : y ∈ X <;> by_cases hz : z ∈ X
  · exact .inl ⟨hx, hy, hz⟩
  · exact .inr (.inr (.inl ⟨z, by grind⟩))
  · exact .inr (.inr (.inl ⟨y, by grind⟩))
  · exact .inr (.inr (.inr ⟨x, by grind⟩))
  · exact .inr (.inr (.inl ⟨x, by grind⟩))
  · exact .inr (.inr (.inr ⟨y, by grind⟩))
  · exact .inr (.inr (.inr ⟨z, by grind⟩))
  · exact .inr (.inl ⟨⟨hT.1, hx⟩, ⟨hT.2.1, hy⟩, ⟨hT.2.2, hz⟩⟩)

private theorem Minority.rank_eq (h : Minority T X Y e) (hC : M.IsCircuit T) :
    rank M (insert e X) = rank M X := by
  have he := M.closure_subset_closure h.2.2 (hC.mem_closure_sdiff_singleton_of_mem h.1)
  unfold BinaryMatroids.rank
  rw [← M.eRk_closure_eq (insert e X), Matroid.closure_insert_eq_of_mem_closure he,
    M.eRk_closure_eq]

/-- A circuit which meets both shores in a minority split witnesses positive connectivity. -/
private theorem Minority.positive [Fintype α] (h : Minority T X Y e) (hC : M.IsCircuit T)
    (hc : T.ncard = 3) (hXY : Cut M X Y) : rank M M.E < rank M X + rank M Y := by
  have hsing : M.Indep {e} := by
    apply hC.ssubset_indep
    refine (singleton_subset_iff.mpr h.1).ssubset_of_ne ?_
    rintro rfl
    simp at hc
  have h₁ : rank M {e} = 1 := (indep_iff_rank.mp hsing).trans (ncard_singleton _)
  have h₂ := rank_mono M (singleton_subset_iff.mpr
    (show e ∈ insert e X ∩ Y from ⟨mem_insert _ _, h.2.1⟩))
  have h₃ := rank_submod M (insert e X) Y
  have h₄ : insert e X ∪ Y = M.E := by
    obtain ⟨hX, rfl⟩ := hXY
    have he := h.2.1.1
    rw [insert_union, union_sdiff_cancel hX, insert_eq_of_mem he]
  rw [h₄, h.rank_eq hC] at h₃
  omega

private theorem circuit_of_three (hS : IsVirtualSeparatorFamily M S) (hT : T ∈ S)
    (hc : T.ncard = 3) : M.IsCircuit T := by
  rcases (hS.2 T hT).2 with h | h
  · omega
  · exact h.2

private theorem unsplit_one [Fintype α] (hS : IsVirtualSeparatorFamily M S) (hX : IsSeparation 1 M X) :
    Unsplit M S X := by
  refine ⟨hX.1, fun T hT hc ↦ ?_⟩
  have hXY : Cut M X (M.E \ X) := ⟨hX.1, rfl⟩
  have hC := circuit_of_three hS hT hc
  have hz := hX.2.2.2
  unfold connectivity at hz
  rcases position hXY hC.subset_ground hc with h | h | ⟨e, he⟩ | ⟨e, he⟩
  · exact .inl h
  · exact .inr h
  · have := he.positive hC hc hXY
    omega
  · have := he.positive hC hc hXY.swap
    omega

private def Settled (S : Set (Set α)) (X Y : Set α) : Prop :=
  ∀ T ∈ S, T.ncard = 3 → T ⊆ X ∨ T ⊆ Y

private theorem Settled.swap (h : Settled S X Y) : Settled S Y X :=
  fun T hT hc ↦ (h T hT hc).symm

private theorem Settled.extend (h : Settled S X Y) (hT : T.ncard = 3 → T ⊆ X ∨ T ⊆ Y) :
    Settled (insert T S) X Y := by
  rintro U (rfl | hU) hc
  · exact hT hc
  · exact h U hU hc

private theorem Settled.move (h : Settled S X Y) (hm : Minority T X Y e)
    (hd : ∀ U ∈ S, Disjoint T U) : Settled (insert T S) (insert e X) (Y \ {e}) := by
  apply Settled.extend
  · intro U hU hc
    rcases h U hU hc with hX | hY
    · exact .inl (hX.trans (subset_insert _ _))
    · have he : e ∉ U := fun heU ↦ disjoint_left.mp (hd U hU) hm.1 heU
      right
      exact fun u hu ↦ ⟨hY hu, fun hEq ↦ he (mem_singleton_iff.mp hEq ▸ hu)⟩
  · intro _
    left
    intro u hu
    by_cases hue : u = e
    · exact .inl hue
    · exact .inr (hm.2.2 ⟨hu, hue⟩)

/-- A predicate preserved when the receiving shore already spans the transferred element. -/
private def Stable (M : Matroid α) (P : Set α → Set α → Prop) : Prop :=
  ∀ X Y, Cut M X Y → P X Y → ∀ e ∈ Y, rank M (insert e X) = rank M X →
    P (insert e X) (Y \ {e})

private theorem settle [Fintype α] (P : Set α → Set α → Prop) (grow : Stable M P)
    (shrink : Stable M (fun X Y ↦ P Y X)) (hXY : Cut M X Y) (hP : P X Y)
    (hS : IsVirtualSeparatorFamily M S) :
    ∃ U V, Cut M U V ∧ P U V ∧ Settled S U V := by
  classical
  induction S, S.toFinite using Set.Finite.induction_on with
  | empty => exact ⟨X, Y, hXY, hP, by simp [Settled]⟩
  | @insert T S hTS _ ih =>
    obtain ⟨hD, hd⟩ := (pairwiseDisjoint_insert_of_notMem hTS).mp hS.1
    obtain ⟨U, V, huv, hp, hs⟩ := ih ⟨hD, fun Z hZ ↦ hS.2 Z (.inr hZ)⟩
    by_cases hc : T.ncard = 3
    · have hC := circuit_of_three hS (mem_insert T S) hc
      rcases position huv hC.subset_ground hc with h | h | ⟨e, he⟩ | ⟨e, he⟩
      · exact ⟨U, V, huv, hp, hs.extend (fun _ ↦ .inl h)⟩
      · exact ⟨U, V, huv, hp, hs.extend (fun _ ↦ .inr h)⟩
      · exact ⟨_, _, huv.move he.2.1, grow U V huv hp e he.2.1 (he.rank_eq hC), hs.move he hd⟩
      · exact ⟨_, _, (huv.swap.move he.2.1).swap,
          shrink V U huv.swap hp e he.2.1 (he.rank_eq hC), (hs.swap.move he hd).swap⟩
    · exact ⟨U, V, huv, hp, hs.extend (fun h ↦ (hc h).elim)⟩

private theorem rank_le_card [Fintype α] (M : Matroid α) (X : Set α) : rank M X ≤ X.ncard := by
  rw [← Nat.cast_le (α := ℕ∞), cast_rank, X.toFinite.cast_ncard_eq]
  exact M.eRk_le_encard X

/-- The additive equation for connectivity one also keeps track of both ranks. -/
private def TwoCut (M : Matroid α) (X Y : Set α) : Prop :=
  rank M X + rank M Y = rank M M.E + 1 ∧ 2 ≤ rank M X ∧ 2 ≤ rank M Y

private theorem TwoCut.swap (h : TwoCut M X Y) : TwoCut M Y X :=
  ⟨(Nat.add_comm ..).trans h.1, h.2.2, h.2.1⟩

private theorem stable_two [Fintype α] (hK : KConnected 2 M) : Stable M (TwoCut M) := by
  intro X Y hXY hp e he hRank
  obtain ⟨hsum, hx, hy⟩ := hp
  have hnew := hXY.move he
  have hle := rank_mono M (sdiff_subset : Y \ {e} ⊆ Y)
  have hcard := rank_le_card M Y
  have hdel := ncard_sdiff_singleton_add_one he
  have hpos : 1 ≤ connectivity M (insert e X) := by
    by_contra! hn
    apply hK 1 (by decide) (insert e X)
    refine ⟨hnew.1, (ncard_pos (insert e X).toFinite).mpr ⟨e, mem_insert _ _⟩, ?_, hn⟩
    rw [← hnew.2]
    omega
  unfold connectivity at hpos
  rw [← hnew.2, hRank] at hpos
  unfold TwoCut
  rw [hRank]
  omega

private theorem unsplit_two [Fintype α] (hS : IsVirtualSeparatorFamily M S) (hK : KConnected 2 M)
    (hX : IsExactSeparation 2 M X) (hx : 2 ≤ rank M X) (hy : 2 ≤ rank M (M.E \ X)) :
    ∃ U, Unsplit M S U ∧ IsExactSeparation 2 M U ∧
      2 ≤ rank M U ∧ 2 ≤ rank M (M.E \ U) := by
  have hxy : Cut M X (M.E \ X) := ⟨hX.1.1, rfl⟩
  have h₀ := hX.2
  unfold connectivity at h₀
  have hp : TwoCut M X (M.E \ X) := ⟨by omega, hx, hy⟩
  have hg := stable_two hK
  have hs : Stable M (fun X Y ↦ TwoCut M Y X) :=
    fun U V huv hp e he hr ↦ (hg U V huv hp.swap e he hr).swap
  obtain ⟨U, V, ⟨hu, rfl⟩, ⟨hsum, hru, hrv⟩, hdone⟩ := settle _ hg hs hxy hp hS
  have hcut : connectivity M U = 1 := by unfold connectivity; omega
  exact ⟨U, ⟨hu, hdone⟩, ⟨⟨hu, hru.trans (rank_le_card M _), hrv.trans (rank_le_card M _),
    by omega⟩, by omega⟩, hru, hrv⟩

variable {R : Matroid (Fin 12)} {f : Fin 12 ↪ α} {U V : Set (Fin 12)}

private theorem rank_image (hE : R.E = univ) (f : Fin 12 ↪ α) (U : Set (Fin 12)) :
    rank (R.mapEmbedding f) (f '' U) = rank R U :=
  congrArg ENat.toNat (R.eRk_map f.injective.injOn (hE.symm ▸ subset_univ U))

private theorem connectivity_image (hE : R.E = univ) (f : Fin 12 ↪ α) (U : Set (Fin 12)) :
    connectivity (R.mapEmbedding f) (f '' U) = connectivity R U := by
  unfold connectivity
  rw [Matroid.mapEmbedding_ground_eq, ← image_sdiff f.injective,
    rank_image hE, rank_image hE, rank_image hE]

private theorem minor_rank_le [Fintype α] {N : Matroid α} (hN : N.IsMinor M) (hX : X ⊆ N.E) :
    rank N X ≤ rank M X := by
  obtain ⟨I, hi⟩ := N.exists_isBasis X hX
  calc
    rank N X = I.ncard := congrArg ENat.toNat hi.eRk_eq_encard
    _ = rank M I := (indep_iff_rank.mp (hi.indep.of_isMinor hN)).symm
    _ ≤ rank M X := rank_mono M hi.subset

private def MarkedCut (M : Matroid α) (f : Fin 12 ↪ α) (U V : Set (Fin 12))
    (X Y : Set α) : Prop :=
  rank M X + rank M Y ≤ rank M M.E + 2 ∧ f '' U ⊆ X ∧ f '' V ⊆ Y

private theorem MarkedCut.swap (h : MarkedCut M f U V X Y) : MarkedCut M f V U Y X :=
  ⟨(Nat.add_comm ..).trans_le h.1, h.2.2, h.2.1⟩

/-- Moving a marked label would create a cut of connectivity three in the minor. -/
private theorem stable_marked [Fintype α] (hR : IsR12 R) (hN : (R.mapEmbedding f).IsMinor M)
    (cover : ∀ j, j ∈ U ∨ j ∈ V) (hbar : ∀ c ∈ V, connectivity R (U ∪ {c}) = 3) :
    Stable M (MarkedCut M f U V) := by
  intro X Y hXY hp e he hRank
  obtain ⟨hsum, hU, hV⟩ := hp
  have hnew := hXY.move he
  have hle := rank_mono M (sdiff_subset : Y \ {e} ⊆ Y)
  have hsum' : rank M (insert e X) + rank M (Y \ {e}) ≤ rank M M.E + 2 := by omega
  refine ⟨hsum', hU.trans (subset_insert _ _), ?_⟩
  rintro _ ⟨c, hc, rfl⟩
  refine ⟨hV (mem_image_of_mem _ hc), ?_⟩
  intro hEq
  obtain rfl : f c = e := hEq
  have htrace : insert (f c) X ∩ (R.mapEmbedding f).E = f '' (U ∪ {c}) := by
    apply Subset.antisymm
    · rintro _ ⟨hz, j, hj, rfl⟩
      refine ⟨j, ?_, rfl⟩
      rcases hz with h | h
      · exact .inr (f.injective h)
      · rcases cover j with hjU | hjV
        · exact .inl hjU
        · have hy := hV (mem_image_of_mem _ hjV)
          rw [hXY.2] at hy
          exact (hy.2 h).elim
    · rintro _ ⟨j, hj, rfl⟩
      refine ⟨?_, ⟨j, hR.1.symm ▸ mem_univ j, rfl⟩⟩
      rcases hj with hj | hj
      · exact .inr (hU (mem_image_of_mem _ hj))
      · exact .inl (congrArg f (mem_singleton_iff.mp hj))
  have hm := (minorLaws M).2.2 _ hN _ hnew.1
  rw [htrace, connectivity_image hR.1, hbar c hc, connectivity, ← hnew.2] at hm
  omega

private theorem marked_bounds [Fintype α] (hR : IsR12 R) (hN : (R.mapEmbedding f).IsMinor M)
    (hU : f '' U ⊆ X) :
    U.ncard ≤ X.ncard ∧ rank R U ≤ rank M X := by
  have hsub : f '' U ⊆ (R.mapEmbedding f).E :=
    image_mono (hR.1.symm ▸ subset_univ U)
  exact ⟨(ncard_image_of_injective U f.injective).symm.le.trans (ncard_le_ncard hU),
    (rank_image hR.1 f U).symm.le.trans ((minor_rank_le hN hsub).trans (rank_mono M hU))⟩

private theorem unsplit_three [Fintype α] (hS : IsVirtualSeparatorFamily M S) (hR : IsR12 R)
    (hN : (R.mapEmbedding f).IsMinor M) (hX : IsExactSeparation 3 M X)
    (hext : ExtendsR12Partition M f X) :
    ∃ Z, Unsplit M S Z ∧ connectivity M Z ≤ 2 ∧ ExtendsR12Partition M f Z ∧
      6 ≤ Z.ncard ∧ 6 ≤ (M.E \ Z).ncard ∧ 4 ≤ rank M Z ∧ 4 ≤ rank M (M.E \ Z) := by
  have hAB : ∀ j, j ∈ a12 ∨ j ∈ b12 := fun j ↦ Classical.em (j ∈ a12)
  obtain ⟨hrA, hrB, _, _, hABar, hBBar⟩ := barrier R hR
  have hg := stable_marked hR hN hAB hABar
  have hg' := stable_marked hR hN (fun j ↦ (hAB j).symm) hBBar
  have hs : Stable M (fun X Y ↦ MarkedCut M f a12 b12 Y X) :=
    fun U V huv hp e he hr ↦ (hg' U V huv hp.swap e he hr).swap
  have hxy : Cut M X (M.E \ X) := ⟨hX.1.1, rfl⟩
  have h₀ := hX.2
  unfold connectivity at h₀
  have hp : MarkedCut M f a12 b12 X (M.E \ X) := ⟨by omega, hext⟩
  obtain ⟨Z, W, ⟨hz, rfl⟩, ⟨hsum, ha, hb⟩, hdone⟩ := settle _ hg hs hxy hp hS
  have hnA : a12.ncard = 6 := by norm_num [a12, Set.ncard_insert_of_notMem]
  have hnB : b12.ncard = 6 := by rw [b12, ncard_compl a12, hnA, Nat.card_fin]
  obtain ⟨hcA, hrA'⟩ := marked_bounds hR hN ha
  obtain ⟨hcB, hrB'⟩ := marked_bounds hR hN hb
  refine ⟨Z, ⟨hz, hdone⟩, ?_, ⟨ha, hb⟩, by omega, by omega, by omega, by omega⟩
  unfold connectivity
  omega

/-- The R12 barrier and the three disjoint triangle unsplitting assertions. -/
theorem main : Statement := by
  refine ⟨barrier, ?_⟩
  intro α _ M S _ hS
  exact ⟨fun _ ↦ unsplit_one hS, fun hK _ ↦ unsplit_two hS hK,
    fun _ _ hR hN _ ↦ unsplit_three hS hR hN⟩

end GroupOptimization.TriangleSums
