import GroupOptimization.DeltaModularIP.ApproximationThroughSignedGraphs.SpacesWithMuOne
import GroupOptimization.DeltaModularIP.ApproximationThroughSignedGraphs.SubstitutingTerminalCoordinatesHelpers
import GroupOptimization.DeltaModularIP.ApproximationThroughSignedGraphs.TreeWithTUBranchesHelpers

noncomputable section

namespace GroupOptimization.DeltaModularIP

open Matrix Module GroupSFM.Machine
open scoped Classical
open Approx

section Copies

open Shared

variable {X Y : Type} [Fintype Y] {B : Block X} {D : Block Y}
  {f : Y ↪ X} {c : Fin (portCount D.r) ↪ Fin (portCount B.r)}

private theorem componentPortCopies_aux_reduce {R : Type} [Fintype R] (T : Matrix R Y ℤ)
    (ht : TU T) : bin (row T) = row₂ T := by
  let e := (Fintype.equivFin R).symm
  have h := (Binary.tu_lift (ht.submatrix e id)).2
  change bin (row (T.submatrix e id)) = row₂ (T.submatrix e id) at h
  have span {K : Type} [Field K] (p : ℤ →+* K) :
      Submodule.span K (Set.range ((T.submatrix e id).map p).row) =
        Submodule.span K (Set.range (T.map p).row) := by
    change Submodule.span K (Set.range ((T.map p).row ∘ e)) = _
    rw [e.surjective.range_comp]
  have eq : row₂ (T.submatrix e id) = row₂ T := by
    change Submodule.span (ZMod 2) (Set.range ((T.map (Int.castRingHom (ZMod 2))).row ∘ e)) = _
    rw [e.surjective.range_comp]
    rfl
  rw [eq, show row (T.submatrix e id) = row T from span _] at h
  exact h

private theorem componentPortCopies_aux_chart (ht : TUChart D.T D.I) :
    bin (row D.T) = row₂ D.T := by
  have piv : (overQ D.T).submatrix id D.I = 1 := by
    change overQ (D.T.submatrix id D.I) = 1
    rw [ht.2]
    ext i j
    simp [overQ, Matrix.one_apply]
  have hc : Chart (row D.T) D.I (overQ D.T)ᵀ := by
    refine ⟨⟨?_, rfl⟩, ?_⟩
    · apply (GroupConstrainedIP.MinorBounds.independent_iff_square _).mpr
      exact ⟨D.I, by rw [← transpose_submatrix, det_transpose, piv, det_one]; exact one_ne_zero⟩
    · rw [← transpose_submatrix, piv, transpose_one]
  have h := spacesWithMuOne.1 (row D.T)
  have mu := h.1.mpr ⟨_, D.I, overQ D.T, hc, substitutingTerminalCoordinates_aux_cast ht.1⟩
  obtain ⟨M, eq, _, same⟩ := h.2.2.1 mu D.I _ hc
  have em : M = D.T := Matrix.ext fun i j ↦
    Int.cast_injective (α := ℚ) (congrArg (fun A ↦ A i j) eq)
  exact em ▸ same.symm

private theorem componentPortCopies_aux_terminal (h : Component B D f c) (hr : B.r ≤ 2) :
    D.r ≤ 2 ∧ ∃ g : Fin D.r → Fin B.r,
    (∀ a, (B.A.row (g a) ∘ f) = D.A.row a ∧ ((J B.r).row (g a) ∘ c) = (J D.r).row a) ∧
    ∀ i, ((B.A.row i ∘ f) = 0 ∧ ((J B.r).row i ∘ c) = 0) ∨
      ∃ a, (B.A.row i ∘ f) = D.A.row a ∧ ((J B.r).row i ∘ c) = (J D.r).row a := by
  obtain ⟨_, _, rk, one, two⟩ := h
  have le : D.r ≤ B.r := rk.le.trans (by
    simpa using Matrix.rank_le_card_height (overQ (B.A.submatrix id f)))
  refine ⟨le.trans hr, ?_⟩
  rcases (show D.r = 0 ∨ D.r = 1 ∨ D.r = 2 by omega) with z | u | d
  · have zero : row (B.A.submatrix id f) = ⊥ := by
      apply Submodule.finrank_eq_zero.mp
      rw [row, ← Matrix.rank_eq_finrank_span_row, ← rk, z]
    refine ⟨fun a ↦ (by have := a.isLt; omega : False).elim, fun a ↦ (by have := a.isLt; omega : False).elim, fun i ↦ .inl ⟨?_, ?_⟩⟩
    · have mem : (overQ (B.A.submatrix id f)).row i ∈ row (B.A.submatrix id f) :=
        Submodule.subset_span ⟨i, rfl⟩
      rw [zero, Submodule.mem_bot] at mem
      exact funext fun y ↦ Int.cast_eq_zero.mp (congrFun mem y)
    · funext t
      have ht := t.isLt
      simp [portCount, z] at ht
  · let a : Fin D.r := ⟨0, by omega⟩
    let t : Fin (portCount D.r) := ⟨0, by simp [portCount, u]⟩
    have tt (v : Fin (portCount D.r)) : v = t := by
      apply Fin.ext
      have hv := v.isLt
      simp [portCount, u] at hv
      exact Nat.eq_zero_of_le_zero (by omega)
    have jp (v : Fin D.r) (w : Fin (portCount D.r)) : J D.r v w = 1 := by
      rw [tt w]
      simp [Approx.J, t, show v.val = 0 by omega]
    have active (i : Fin B.r) (hi : J B.r i (c t) = 1) (v : Fin D.r) :
        (B.A.row i ∘ f) = D.A.row v ∧ ((J B.r).row i ∘ c) = (J D.r).row v := by
      constructor
      · funext y
        simpa [hi] using one u i v t y
      · funext w
        rw [tt w]
        exact hi.trans (jp v t).symm
    have exists_i : ∃ i, J B.r i (c t) = 1 := by
      have ht := (c t).isLt
      unfold portCount at ht
      have hl : (c t).val < B.r ∨ (c t).val = 2 := by split at ht <;> omega
      refine ⟨⟨if (c t).val = 2 then 0 else (c t).val, by split_ifs <;> omega⟩, ?_⟩
      simp only [Approx.J, of_apply]
      split_ifs <;> first | rfl | omega
    obtain ⟨i, hi⟩ := exists_i
    refine ⟨fun _ ↦ i, active i hi, fun j ↦ ?_⟩
    by_cases hj : J B.r j (c t) = 1
    · exact .inr ⟨a, active j hj a⟩
    have hj0 : J B.r j (c t) = 0 := by
      simp only [Approx.J, of_apply] at hj ⊢
      split_ifs with h
      · exact (hj (ite_eq_left h)).elim
      · rfl
    left
    constructor
    · funext y
      simpa [hj0] using one u j a t y
    · exact funext fun w ↦ by rw [tt w]; exact hj0
  obtain ⟨e, cp, eq⟩ := two d
  let g : Fin D.r → Fin B.r := fun a ↦ ⟨a.val, by omega⟩
  have active (i : Fin B.r) (a : Fin D.r) (hi : i.val = a.val) :
      (B.A.row i ∘ f) = D.A.row a ∧ ((J B.r).row i ∘ c) = (J D.r).row a := by
    exact ⟨funext (eq i a hi), funext fun w ↦ by simp [Approx.J, cp, hi]⟩
  exact ⟨g, fun a ↦ active _ a rfl, fun i ↦ .inr ⟨⟨i.val, by omega⟩, active i _ rfl⟩⟩

private theorem componentPortCopies_aux_support (h : Component B D f c) (ht : TUChart B.T B.I)
    (i : Fin B.b) (y : X) (hy : B.T i y ≠ 0) :
    B.I i ∈ Set.range f ↔ y ∈ Set.range f := by
  obtain ⟨x, hx⟩ := h.1
  rw [hx]
  by_cases he : y ∈ Set.range B.I
  · obtain ⟨j, rfl⟩ := he
    have hij : i = j := by
      change (B.T.submatrix id B.I) i j ≠ 0 at hy
      rw [ht.2, Matrix.one_apply] at hy
      simpa using hy
    rw [hij]
  have edge : (chartGraph B.T B.I).Adj (B.I i) y :=
    ⟨fun eq ↦ he ⟨i, eq⟩, .inl ⟨i, rfl, he, hy⟩⟩
  exact ⟨fun w ↦ w.trans edge.reachable, fun w ↦ w.trans edge.reachable.symm⟩

private theorem componentPortCopies_aux_map {R U : Type} (M : Matrix R X ℤ)
    (p : U → X) : (row₂ M).map (read _ p) = row₂ (M.submatrix id p) := by
  rw [row₂, Submodule.map_span, ← Set.range_comp]
  rfl

private theorem componentPortCopies_aux_rows {R S E : Type} (M : Matrix R E ℤ) (N : Matrix S E ℤ)
    (h : ∀ i, M.row i = 0 ∨ ∃ j, M.row i = N.row j) : row₂ M ≤ row₂ N := by
  apply Submodule.span_le.mpr
  rintro _ ⟨i, rfl⟩
  rcases h i with hz | ⟨j, he⟩
  · have zero : (M.map (Int.castRingHom (ZMod 2))).row i = 0 := by
      ext x
      have hx : M i x = 0 := congrFun hz x
      simp [hx]
    rw [zero]
    exact Submodule.zero_mem _
  · exact Submodule.subset_span ⟨j, funext fun x ↦
      congrArg (Int.castRingHom (ZMod 2)) (congrFun he.symm x)⟩

private theorem componentPortCopies_aux_restrict (h : Component B D f c) (ht : TUChart B.T B.I)
    (hr : B.r ≤ 2) (zero : ∀ a b, B.A a (B.I b) = 0) (aug : TU B.withPorts) :
    (row₂ B.withPorts).map (read _ (Sum.map f c)) = row₂ D.withPorts ∧
    TUChart D.T D.I ∧ TU D.stack ∧ D.r ≤ 2 ∧
    (∀ i j, D.A i (D.I j) = 0) ∧
    LinearIndependent (ZMod 2) (D.A.map (Int.castRingHom (ZMod 2))).row := by
  obtain ⟨hs, g, act, every⟩ := componentPortCopies_aux_terminal h hr
  obtain ⟨u, hu, piv, eq⟩ := h.2.1
  let q := Sum.map u g
  let p := Sum.map f c
  have sel : D.withPorts = B.withPorts.submatrix q p := by
    ext (i | i) (j | j)
    · exact congrArg (fun M ↦ M i j) eq
    · rfl
    · exact congrFun (act i).1.symm j
    · exact congrFun (act i).2.symm j
  refine ⟨?_, ⟨by rw [eq]; exact ht.1.submatrix _ _, ?_⟩, ?_, hs, ?_, ?_⟩
  · rw [componentPortCopies_aux_map]
    apply le_antisymm
    · apply componentPortCopies_aux_rows
      rintro (i | i)
      · by_cases hi : i ∈ Set.range u
        · obtain ⟨j, rfl⟩ := hi
          exact .inr ⟨.inl j, congrArg (fun M ↦ M.row (.inl j)) sel.symm⟩
        left
        funext y
        cases y with
        | inl y =>
          change B.T i (f y) = 0
          by_contra ne
          apply hi
          rw [hu]
          exact (componentPortCopies_aux_support h ht i (f y) ne).mpr ⟨y,rfl⟩
        | inr y => rfl
      · rcases every i with ⟨z, z'⟩ | ⟨a, ha, ha'⟩
        · left
          exact funext fun y ↦ Sum.rec (fun j ↦ congrFun z j) (fun j ↦ congrFun z' j) y
        · right
          exact ⟨.inr a, funext fun y ↦ Sum.rec (fun j ↦ congrFun ha j) (fun j ↦ congrFun ha' j) y⟩
    · rw [sel]
      exact componentPortCopies_aux_rows _ _ fun i ↦ .inr ⟨q i,rfl⟩
  · ext i j
    change D.T i (D.I j) = _
    rw [eq, submatrix_apply, piv]
    change (B.T.submatrix id B.I) (u i) (u j) = _
    rw [ht.2]
    simp [Matrix.one_apply]
  · have stack : D.stack = D.withPorts.submatrix id Sum.inl := by ext (i | i) j <;> rfl
    rw [stack, sel]
    exact (aug.submatrix _ _).submatrix _ _
  · intro i j
    exact (congrFun (act i).1.symm (D.I j)).trans (by simp [piv, zero])
  · let A := B.A.submatrix id f
    have sub : row₂ A ≤ row₂ D.A := by
      apply componentPortCopies_aux_rows
      intro i
      rcases every i with ⟨z, _⟩ | ⟨a, ha, _⟩
      · exact .inl z
      · exact .inr ⟨a,ha⟩
    have tu : TU A := aug.submatrix Sum.inr (Sum.inl ∘ f)
    rw [linearIndependent_iff_card_eq_finrank_span, Set.finrank, Fintype.card_fin]
    apply le_antisymm
    · apply le_trans _ (Submodule.finrank_mono sub)
      rw [← componentPortCopies_aux_reduce A tu]
      change D.r ≤ finrank (ZMod 2) (Saturation.modTwo (row A))
      rw [Saturation.finrank_modTwo, row, ← Matrix.rank_eq_finrank_span_row]
      exact h.2.2.1.le
    · simpa only [Set.finrank, Fintype.card_fin] using (finrank_range_le_card (R := ZMod 2) (D.A.map (Int.castRingHom (ZMod 2))).row)

omit [Fintype Y] in
private theorem componentPortCopies_aux_coeff (w : Y ⊕ Fin (portCount D.r) → ZMod 2)
    (hw : w ∈ row₂ D.withPorts) :
    ∃ (a : Fin D.b → ZMod 2) (b : Fin D.r → ZMod 2),
      (∀ j, w (.inl j) = (∑ i, a i * (D.T i j : ZMod 2)) + ∑ i, b i * (D.A i j : ZMod 2)) ∧
      ∀ t, w (.inr t) = ∑ i, b i * (J D.r i t : ZMod 2) := by
  rw [row₂, Submodule.mem_span_range_iff_exists_fun] at hw
  obtain ⟨a, rfl⟩ := hw
  refine ⟨a ∘ Sum.inl, a ∘ Sum.inr, ?_, ?_⟩ <;>
    simp [Finset.sum_apply, Fintype.sum_sum_type, Block.withPorts]

omit [Fintype Y] in
private theorem componentPortCopies_aux_zero (hr : D.r ≤ 2)
    (w : Y ⊕ Fin (portCount D.r) → ZMod 2) (hw : w ∈ row₂ D.withPorts)
    (hz : ∀ t, w (.inr t) = 0) : (w ∘ Sum.inl) ∈ row₂ D.T := by
  obtain ⟨a, b, left, right⟩ := componentPortCopies_aux_coeff w hw
  have zero (j : Fin D.r) : b j = 0 := by
    let t : Fin (portCount D.r) := ⟨j.val, by unfold portCount; split <;> omega⟩
    have eq : ∀ i, J D.r i t = if i = j then 1 else 0 := by
      intro i
      simp only [Approx.J, of_apply, t]
      split_ifs <;> first | rfl | omega
    have h := right t
    simpa [hz, eq] using h.symm
  rw [row₂, Submodule.mem_span_range_iff_exists_fun]
  refine ⟨a, funext fun j ↦ ?_⟩
  simp [Finset.sum_apply, left, zero]

omit [Fintype Y] in
private theorem componentPortCopies_aux_unique (ht : TUChart D.T D.I)
    (hA : ∀ i j, D.A i (D.I j) = 0)
    (li : LinearIndependent (ZMod 2) (D.A.map (Int.castRingHom (ZMod 2))).row)
    (w : Y ⊕ Fin (portCount D.r) → ZMod 2) (hw : w ∈ row₂ D.withPorts)
    (hz : ∀ y, w (.inl y) = 0) : ∀ t, w (.inr t) = 0 := by
  obtain ⟨a, b, left, right⟩ := componentPortCopies_aux_coeff w hw
  have zero (j : Fin D.b) : a j = 0 := by
    have eq (i) : D.T i (D.I j) = if i = j then 1 else 0 := by
      change (D.T.submatrix id D.I) i j = _
      rw [ht.2, Matrix.one_apply]
    simpa [hz, eq, hA] using (left (D.I j)).symm
  have zero' : ∀ i, b i = 0 := by
    apply Fintype.linearIndependent_iff.mp li b
    ext j
    simpa [Finset.sum_apply, hz, zero] using (left j).symm
  simp [right, zero']

variable {n k l : ℕ} {C : Charts n k} {Z : Charts n l} {E₀ : Set (Fin n)}
  {H₀ : Graph (C.ports E₀).Center} {V : BinarySpace (Fin n)} {L : RationalSpace (Fin n)}
  (h : C.BranchCharts E₀ L V H₀) (P : Components C Z E₀)

include h P in
private theorem componentPortCopies_aux_private (i : Fin l) :
    row₂ (Z.block i).T ≤ sect V (Z.X i) := by
  let j := P.parent i
  let F := P.incl i
  let B := C.block j
  let D := Z.block i
  have comp : Component B D F (P.copy i) := P.component i
  obtain ⟨u, _, piv, eq⟩ := comp.2.1
  have ht : TUChart B.T B.I := (h.2.2.2 j).1
  apply Submodule.span_le.mpr
  rintro _ ⟨a, rfl⟩
  let w := (B.withPorts.map (Int.castRingHom (ZMod 2))).row (.inl (u a))
  have hw : w ∈ row₂ B.withPorts := Submodule.subset_span ⟨.inl (u a), rfl⟩
  have mem : w ∘ Sum.inl ∈ sect V (C.X j) :=
    ((h.2.1 j).2 _).mpr ⟨w, hw, rfl, fun t ↦ by
      change ((0 : ℤ) : ZMod 2) = 0
      exact Int.cast_zero⟩
  obtain ⟨x, ⟨hx, hx0⟩, he⟩ := mem
  refine ⟨x, ⟨hx, LinearMap.mem_ker.mpr ?_⟩, ?_⟩
  · funext e
    change x e.val = 0
    by_cases hy : e.val ∈ C.X j
    · let y : ↥(C.X j) := ⟨_, hy⟩
      have zero : B.T (u a) y = 0 := by
        by_contra ne
        obtain ⟨b, hb⟩ := (componentPortCopies_aux_support comp ht _ y ne).mp ⟨D.I a, piv a⟩
        exact e.property ((show b.val = e.val from
          (P.labels i b).symm.trans (congrArg Subtype.val hb)) ▸ b.property)
      exact (congrFun he y).trans (by change (B.T (u a) y : ZMod 2) = 0; rw [zero, Int.cast_zero])
    exact congrFun (LinearMap.mem_ker.mp hx0) ⟨_, hy⟩
  · funext e
    change x e.val = (D.T a e : ZMod 2)
    rw [← P.labels i e, eq]
    exact congrFun he (F e)

include h in
private theorem componentPortCopies_aux_piece (i : Fin l) :
    (C.spaces (P.parent i)).map (read _ (Sum.map (P.incl i) (P.copy i))) = Z.spaces i ∧
    sect V (Z.X i) = row₂ (Z.block i).T ∧
    sect V (Z.X i) = bin (row (Z.block i).T) ∧
    proj V (Z.X i) = bin (row (Z.block i).stack) ∧
    (Z.ports E₀).Determined i (Z.spaces i) := by
  let j := P.parent i
  let D := Z.block i
  obtain ⟨ht, hr, zero, aug⟩ := h.2.2.2 j
  obtain ⟨restrict, chart, tu, le, van, ind⟩ :=
    componentPortCopies_aux_restrict (P.component i) ht hr zero aug
  have sec : sect V (Z.X i) = row₂ D.T := by
    refine le_antisymm ?_ (componentPortCopies_aux_private h P i)
    rintro _ ⟨x, ⟨hx, h0⟩, rfl⟩
    have parent : read _ (Subtype.val : ↥(C.X j) → Fin n) x ∈ sect V (C.X j) := by
      refine ⟨x, ⟨hx, LinearMap.mem_ker.mpr (funext fun e ↦ ?_)⟩, rfl⟩
      refine congrFun (LinearMap.mem_ker.mp h0) ⟨e.val, fun he ↦ e.property ?_⟩
      exact P.labels i ⟨_,he⟩ ▸ (P.incl i ⟨_,he⟩).property
    obtain ⟨w, hw, he, hz⟩ := ((h.2.1 j).2 _).mp parent
    have mem : w ∘ Sum.map (P.incl i) (P.copy i) ∈ row₂ D.withPorts := by
      rw [← restrict]
      exact ⟨w,hw,rfl⟩
    have eq : read _ (Subtype.val : ↥(Z.X i) → Fin n) x =
        (w ∘ Sum.map (P.incl i) (P.copy i)) ∘ Sum.inl := by
      funext e
      change x e.val = _
      rw [← P.labels i e]
      exact congrFun he (P.incl i e)
    rw [eq]
    exact componentPortCopies_aux_zero le _ mem fun t ↦ hz _
  refine ⟨restrict, sec, sec.trans (componentPortCopies_aux_chart chart).symm,
    ?_, componentPortCopies_aux_unique chart van ind⟩
  have projEq : proj V (Z.X i) = (proj V (C.X j)).map (read _ (P.incl i)) := by
    unfold proj
    rw [← Submodule.map_comp]
    congr 1
    exact LinearMap.ext fun x ↦ funext fun y ↦ congrArg x (P.labels i y).symm
  have pp : proj V (C.X j) = (C.spaces j).map (read _ Sum.inl) := (h.2.1 j).1
  rw [projEq, pp, componentPortCopies_aux_reduce _ tu]
  have e : ((C.spaces j).map (read _ Sum.inl)).map (read _ (P.incl i)) =
      (row₂ D.withPorts).map (read _ Sum.inl) := by
    rw [← restrict, ← Submodule.map_comp, ← Submodule.map_comp]
    rfl
  rw [e, componentPortCopies_aux_map]
  have st : D.withPorts.submatrix id Sum.inl = D.stack := by ext (a | a) b <;> rfl
  rw [st]

private theorem componentPortCopies_aux_sum {D : Ports n l} (part : D.Partition)
    (x : Fin n → ZMod 2) (hz : ∀ e : D.E₀, x e = 0)
    (hs : ∀ i, read _ (Subtype.val : ↥(D.X i) → Fin n) x ∈ sect V (D.X i)) :
    x ∈ V := by
  choose y hy he using fun i ↦ Submodule.mem_map.mp (hs i)
  have zero (i) (e : Fin n) (h : e ∉ D.X i) : y i e = 0 :=
    congrFun (LinearMap.mem_ker.mp (hy i).2) ⟨e, h⟩
  have eq : ∑ i, y i = x := by
    ext e
    rw [Finset.sum_apply]
    by_cases hx : e ∈ ⋃ i, D.X i
    · obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hx
      rw [Finset.sum_eq_single i]
      · exact congrFun (he i) ⟨_, hi⟩
      · exact fun j _ hn ↦ zero j e (Set.disjoint_right.mp (part.1 hn) hi)
      · simp
    · rw [Finset.sum_eq_zero (fun i _ ↦ zero i e (fun h ↦ hx (Set.mem_iUnion.mpr ⟨i,h⟩)))]
      exact (hz ⟨e, by rw [part.2]; exact hx⟩).symm
  rw [← eq]
  exact Submodule.sum_mem _ fun i _ ↦ (hy i).1

private theorem componentPortCopies_aux_cut (H : Graph (C.ports E₀).Center) :
    (P.graph H).cut = H.cut.map (read _ P.original) := by
  rw [Graph.cut, Graph.cut, componentPortCopies_aux_map]
  rfl

include h in
private theorem componentPortCopies_aux_forward
    (x : Fin n → ZMod 2) (z : (C.ports E₀).Center → ZMod 2)
    (w : ∀ j, (C.ports E₀).Side j → ZMod 2)
    (hw : (C.ports E₀).Tuple H₀.cut C.spaces z w)
    (hx : ∀ j (e : C.X j), x e = w j (.inl e)) :
    ∃ w', (Z.ports E₀).Tuple (P.graph H₀).cut Z.spaces (z ∘ P.original) w' ∧
      ∀ i (e : Z.X i), x e = w' i (.inl e) := by
  let w' := fun i ↦ w (P.parent i) ∘ Sum.map (P.incl i) (P.copy i)
  refine ⟨w', ⟨?_, fun i ↦ ⟨?_, fun a ↦ (hw.2 _).2 (P.copy i a)⟩⟩, ?_⟩
  · rw [componentPortCopies_aux_cut]
    exact ⟨_, hw.1, rfl⟩
  · rw [← (componentPortCopies_aux_piece h P i).1]
    exact ⟨_, (hw.2 _).1, rfl⟩
  · intro i e
    rw [← P.labels i e]
    exact hx _ (P.incl i e)

/-- Claim 10.B (Components), Step 3 of Theorem B. Assume the inexact pair,
regular comparison, graphic center with exact branches of order at most two
and normalized branch charts after Step 1. Split the charts
into components with their port copies as in Step 3. The new join is V, every
cut vector extends, and the component charts give the sections and projections.
The physical part determines each component vector. -/
theorem componentPortCopies {n k l : ℕ} (L : RationalSpace (Fin n)) (V : BinarySpace (Fin n))
    (E₀ : Set (Fin n)) (C : Charts n k) (H₀ : Graph (C.ports E₀).Center)
    (h : C.BranchCharts E₀ L V H₀) (Y : Charts n l) (P : Components C Y E₀) :
    let D := Y.ports E₀
    let H := P.graph H₀
    (D.Join V H.cut Y.spaces ∧ D.Extends H.cut Y.spaces) ∧
    ∀ i, sect V (Y.X i) = bin (row (Y.block i).T) ∧
      proj V (Y.X i) = bin (row (Y.block i).stack) ∧ D.Determined i (Y.spaces i) := by
  have join : (C.ports E₀).Join V H₀.cut C.spaces := h.1.2.2.2.2.2.2.2.2
  have lift (z : (Y.ports E₀).Center → ZMod 2) (hz : z ∈ (P.graph H₀).cut) :
      ∃ x ∈ V, ∃ w, (Y.ports E₀).Tuple (P.graph H₀).cut Y.spaces z w ∧
        (∀ e : E₀, x e = z (.inl e)) ∧ ∀ i (e : Y.X i), x e = w i (.inl e) := by
    rw [componentPortCopies_aux_cut] at hz
    obtain ⟨z₀, hz₀, rfl⟩ := hz
    obtain ⟨w, hw⟩ := h.2.2.1 z₀ hz₀
    obtain ⟨x, hx, hx'⟩ := absorbingCenterPorts_aux_glue h.1.2.2.1 z₀ w
    obtain ⟨v, hv, hxv⟩ := componentPortCopies_aux_forward h P x z₀ w hw hx'
    exact ⟨x, (join x).mpr ⟨_, _, hw, hx, hx'⟩, v, hv, hx, hxv⟩
  refine ⟨⟨?_, ?_⟩, fun i ↦ (componentPortCopies_aux_piece h P i).2.2⟩
  · intro x
    constructor
    · intro hx
      obtain ⟨z, w, hw, he, hy⟩ := (join x).mp hx
      obtain ⟨v, hv, hvx⟩ := componentPortCopies_aux_forward h P x z w hw hy
      exact ⟨_, v, hv, he, hvx⟩
    rintro ⟨z, w, hw, he, hy⟩
    obtain ⟨y, hyV, u, hu, he', hy'⟩ := lift z hw.1
    have sub : x - y ∈ V := by
      apply componentPortCopies_aux_sum P.parts
      · exact fun e ↦ sub_eq_zero.mpr ((he e).trans (he' e).symm)
      intro i
      have hr := (h.2.2.2 (P.parent i)).2.1
      have le := (componentPortCopies_aux_terminal (P.component i) hr).1
      have eq : read _ (Subtype.val : ↥(Y.X i) → Fin n) (x - y) = (w i - u i) ∘ Sum.inl :=
        funext fun e ↦ congrArg₂ (· - ·) (hy i e) (hy' i e)
      change read _ (Subtype.val : ↥(Y.X i) → Fin n) (x - y) ∈ sect V (Y.X i)
      rw [eq, (componentPortCopies_aux_piece h P i).2.1]
      exact componentPortCopies_aux_zero le _ ((Y.spaces i).sub_mem (hw.2 i).1 (hu.2 i).1)
        fun t ↦ sub_eq_zero.mpr (((hw.2 i).2 t).trans ((hu.2 i).2 t).symm)
    simpa using V.add_mem sub hyV
  · intro z hz
    obtain ⟨_, _, w, hw, _⟩ := lift z hz
    exact ⟨w, hw⟩

end Copies
end GroupOptimization.DeltaModularIP
end
