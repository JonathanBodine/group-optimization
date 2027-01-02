import GroupOptimization.DeltaModularIP.PreliminariesAndMainProofs.InterfaceHelpers
import GroupOptimization.DeltaModularIP.PreliminariesAndMainProofs.ProjectionsSectionsAndReduction

noncomputable section

namespace GroupOptimization.DeltaModularIP

open Matrix Module GroupSFM.Machine
open scoped Classical

variable {E K : Type} [Field K] [Fintype E] {n r s : ℕ}

open Shared

section

open Interface

variable {v : ℕ}

private def interface_aux_unit (x : ℤ) : ℤˣ := if x = 1 then 1 else -1

private def interface_aux_list (x : Fin v → ℤ) : TerminalList v where
  grounded := true
  sign k := if x k = 0 then none else
    some (if ∃ l < k, x l ≠ 0 then -interface_aux_unit (x k) else interface_aux_unit (x k))

private theorem interface_aux_order {x : Fin v → ℤ} (shape : TUBlocks.EdgeShape x) :
    x = 0 ∨ (∃ u ε, x = signedUnit u ε) ∨
      ∃ u w ε ε', u < w ∧ x = signedUnit u ε + signedUnit w ε' := by
  rcases shape with h | h | ⟨u,w,a,b,h,rfl⟩
  · exact .inl h
  · exact .inr (.inl h)
  rcases lt_or_gt_of_ne h with h|h
  · exact .inr (.inr ⟨u,w,a,b,h,rfl⟩)
  · exact .inr (.inr ⟨w,u,b,a,h,add_comm ..⟩)

private theorem interface_aux_value (a : ℤˣ) : interface_aux_unit a = a := by
  rcases Int.units_eq_one_or a with rfl|rfl <;> simp [interface_aux_unit]

private theorem interface_aux_ends {u w : Fin v} (a b : ℤˣ) (h : u < w) :
    let L := interface_aux_list (signedUnit u a + signedUnit w b)
    L.sign u = some a ∧ L.sign w = some (-b) := by
  let x := signedUnit u a + signedUnit w b
  have hu : x u = a := by simp [x,signedUnit,h.ne]
  have hw : x w = b := by simp [x,signedUnit,h.ne']
  have first : ¬ ∃ l < u, x l ≠ 0 := by
    rintro ⟨l,hl,e⟩
    exact e (by simp [x,signedUnit,hl.ne,(hl.trans h).ne])
  have second : ∃ l < w, x l ≠ 0 := ⟨_,h,hu.trans_ne a.ne_zero⟩
  change (interface_aux_list x).sign u = _ ∧ (interface_aux_list x).sign w = _
  simp only [interface_aux_list,hu,hw,first,second,ite_true,ite_false,interface_aux_value,a.ne_zero,b.ne_zero,true_and]

private theorem interface_aux_difference {x : Fin v → ℤ} (shape : TUBlocks.EdgeShape x) :
    ∃ y ∈ (interface_aux_list x).entries, ∃ z ∈ (interface_aux_list x).entries, x = y - z := by
  have zero (t : Fin v → ℤ) : 0 ∈ (interface_aux_list t).entries := Or.inl ⟨rfl,rfl⟩
  rcases interface_aux_order shape with rfl | ⟨u,a,rfl⟩ | ⟨u,w,a,b,h,rfl⟩
  · exact ⟨_,zero _,_,zero _,(sub_zero _).symm⟩
  · have e : (interface_aux_list (signedUnit u a)).sign u = some a := by
      have h : ¬ ∃ l < u, signedUnit u a l ≠ 0 := by
        rintro ⟨l,h,e⟩
        exact e (by simp [signedUnit,h.ne])
      simp only [interface_aux_list,h,ite_false]
      simp [signedUnit,interface_aux_value]
    exact ⟨_,Or.inr ⟨u,a,e,rfl⟩,_,zero _,(sub_zero _).symm⟩
  · obtain ⟨p,q⟩ := interface_aux_ends a b h
    refine ⟨_,Or.inr ⟨u,a,p,rfl⟩,_,Or.inr ⟨w,-b,q,rfl⟩,?_⟩
    ext i
    by_cases e : i = w <;> simp [signedUnit,e,sub_eq_add_neg]

private theorem interface_aux_two {x : Fin v → ℤ} (shape : TUBlocks.EdgeShape x)
    {u w : Fin v} {a b : ℤˣ} (lt : u < w)
    (hu : (interface_aux_list x).sign u = some a) (hw : (interface_aux_list x).sign w = some (-b)) :
    x = signedUnit u a + signedUnit w b := by
  have nu : x u ≠ 0 := by intro e; simp [interface_aux_list,e] at hu
  have nw : x w ≠ 0 := by intro e; simp [interface_aux_list,e] at hw
  rcases interface_aux_order shape with rfl | ⟨i,c,rfl⟩ | ⟨i,k,c,d,h,rfl⟩
  · exact (nu rfl).elim
  · simp [signedUnit] at nu nw
    grind
  · have eu : u = i ∨ u = k := by
      by_contra! ne
      simp [signedUnit,ne.1,ne.2] at nu
    have ew : w = i ∨ w = k := by
      by_contra! ne
      simp [signedUnit,ne.1,ne.2] at nw
    have ui : u = i := by omega
    have wk : w = k := by omega
    subst u w
    rw [(interface_aux_ends c d h).1] at hu
    rw [(interface_aux_ends c d h).2] at hw
    rw [Option.some.inj hu,neg_injective (Option.some.inj hw)]

private def interface_aux_edges (S : TUBlocks n) : Finset (Fin n) :=
  Finset.univ.filter S.EdgeColumn

private def interface_aux_edge (S : TUBlocks n) : Fin (interface_aux_edges S).card ↪ Fin n :=
  ((interface_aux_edges S).orderEmbOfFin rfl).toEmbedding

private theorem interface_aux_isEdge (S : TUBlocks n) (j) : S.EdgeColumn (interface_aux_edge S j) :=
  (Finset.mem_filter.mp ((interface_aux_edges S).orderEmbOfFin_mem rfl j)).2

private def interface_aux_seal (S : TUBlocks n) : TUBlocks n where
  m := S.m
  v := S.v
  t := S.t + (interface_aux_edges S).card
  M := S.M
  P := S.P
  part i := Sum.elim S.part (fun j ↦ {interface_aux_edge S j}) (finSumFinEquiv.symm i)
  Λ i := Sum.elim S.Λ (fun j ↦ interface_aux_list (S.P.col (interface_aux_edge S j))) (finSumFinEquiv.symm i)

private theorem interface_aux_sealPart (S : TUBlocks n) (i : Fin S.t ⊕ Fin (interface_aux_edges S).card) :
    (interface_aux_seal S).part (finSumFinEquiv i) = Sum.elim S.part (fun j ↦ {interface_aux_edge S j}) i := by
  simp [interface_aux_seal]

private theorem interface_aux_sealList (S : TUBlocks n) (i : Fin S.t ⊕ Fin (interface_aux_edges S).card) :
    (interface_aux_seal S).Λ (finSumFinEquiv i) =
      Sum.elim S.Λ (fun j ↦ interface_aux_list (S.P.col (interface_aux_edge S j))) i := by
  simp [interface_aux_seal]

private def interface_aux_cond {m v : ℕ} (M : Matrix (Fin m) (Fin n) ℤ)
    (P : Matrix (Fin v) (Fin n) ℤ) (A : Finset (Fin n)) (L : TerminalList v) :=
  ∀ z, Circuit (kernel (M.submatrix id (Subtype.val : A → Fin n))) z →
    let x := P.submatrix id (Subtype.val : A → Fin n) *ᵥ z
    x = 0 ∨ ∃ a ∈ L.entries, ∃ b ∈ L.entries, x = a - b

private theorem interface_aux_single {m : ℕ} (M : Matrix (Fin m) (Fin n) ℤ)
    (P : Matrix (Fin v) (Fin n) ℤ) (j : Fin n) (h : TUBlocks.EdgeShape (P.col j)) :
    interface_aux_cond M P {j} (interface_aux_list (P.col j)) := by
  intro z hz
  let a : ↥({j} : Finset (Fin n)) := ⟨j,by simp⟩
  have uni : Finset.univ = ({a} : Finset ↥({j} : Finset (Fin n))) := by
    ext k
    have e : k = a := Subtype.ext (Finset.mem_singleton.mp k.property)
    simp only [Finset.mem_univ,Finset.mem_singleton,e]
  have gd : Finset.univ.gcd (fun i ↦ (z i).natAbs) = 1 := hz.2.2.1
  rw [uni,Finset.gcd_singleton] at gd
  rw [normalize_eq] at gd
  have e : P.submatrix id (Subtype.val : ↥({j} : Finset (Fin n)) → Fin n) *ᵥ z =
      z a • P.col j := by
    ext i
    rw [mulVec,dotProduct,uni,Finset.sum_singleton,mul_comm]
    rfl
  obtain ⟨x,hx,y,hy,eq⟩ := interface_aux_difference h
  right
  rw [e]
  rcases (show z a = 1 ∨ z a = -1 by omega) with p|p
  · exact ⟨_,hx,_,hy,by rw [p,one_smul,eq]⟩
  · exact ⟨_,hy,_,hx,by rw [p,neg_smul,one_smul,eq,neg_sub]⟩

private theorem interface_aux_sealSystem (S : TUBlocks n) (h : S.EdgeForm) : (interface_aux_seal S).System := by
  obtain ⟨_,⟨blocks,disj,rows⟩,edge,ground,terms⟩ := h
  refine ⟨⟨?_,?_,?_⟩,?_,?_,?_⟩
  · intro i
    change ((interface_aux_seal S).part i).Nonempty ∧
      TU (S.M.submatrix id (Subtype.val : ↥((interface_aux_seal S).part i) → Fin n))
    obtain ⟨i|j,rfl⟩ := finSumFinEquiv.surjective i
    · rw [interface_aux_sealPart]; exact blocks i
    rw [interface_aux_sealPart,Sum.elim_inr]
    refine ⟨Finset.singleton_nonempty _,?_⟩
    intro k f g _ _
    cases k with
    | zero => exact ⟨1,by simp⟩
    | succ k =>
      refine ⟨0,?_⟩
      rw [SignType.coe_zero, eq_comm]
      apply det_eq_zero_of_row_eq_zero 0
      intro c
      obtain ⟨i,hi⟩ := rows (f 0)
      exact hi _ (by rw [Finset.mem_singleton.mp (g c).property]; exact interface_aux_isEdge S j i)
  · intro i j ne
    obtain ⟨i,rfl⟩ := finSumFinEquiv.surjective i
    obtain ⟨j,rfl⟩ := finSumFinEquiv.surjective j
    rw [interface_aux_sealPart,interface_aux_sealPart]
    have neq : i ≠ j := ne ∘ congrArg _
    cases i with
    | inl i =>
      cases j with
      | inl j => exact disj (fun p ↦ neq (congrArg Sum.inl p))
      | inr j => exact Finset.disjoint_singleton_right.mpr (interface_aux_isEdge S j i)
    | inr i =>
      cases j with
      | inl j => exact Finset.disjoint_singleton_left.mpr (interface_aux_isEdge S i j)
      | inr j => exact Finset.disjoint_singleton.mpr (fun e ↦ neq
          (congrArg Sum.inr ((interface_aux_edge S).injective e)))
  · intro r
    obtain ⟨i,hi⟩ := rows r
    exact ⟨finSumFinEquiv (.inl i), by rw [interface_aux_sealPart];exact hi⟩
  · intro j
    by_cases e : ∃ i, j ∈ S.part i
    · obtain ⟨i,hi⟩ := e
      exact ⟨finSumFinEquiv (.inl i), by rw [interface_aux_sealPart];exact hi⟩
    have mem : j ∈ Set.range (interface_aux_edge S) := by
      change j ∈ Set.range ((interface_aux_edges S).orderEmbOfFin rfl)
      rw [Finset.range_orderEmbOfFin]
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,not_exists.mp e⟩
    obtain ⟨k,rfl⟩ := mem
    exact ⟨finSumFinEquiv (.inr k),by rw [interface_aux_sealPart]; exact Finset.mem_singleton_self _⟩
  · intro i
    obtain ⟨i|j,rfl⟩ := finSumFinEquiv.surjective i
    · rw [interface_aux_sealList]; exact (ground i).1
    · rw [interface_aux_sealList]; rfl
  · intro i
    change interface_aux_cond S.M S.P ((interface_aux_seal S).part i) ((interface_aux_seal S).Λ i)
    obtain ⟨i|j,rfl⟩ := finSumFinEquiv.surjective i
    · rw [interface_aux_sealPart,interface_aux_sealList]; exact terms i
    · rw [interface_aux_sealPart,interface_aux_sealList]; exact interface_aux_single _ _ _ (edge _ (interface_aux_isEdge S j))

private def interface_aux_source (S : TUBlocks n) (i : Fin (interface_aux_seal S).t) : Fin S.t ⊕ Fin n :=
  Sum.map id (interface_aux_edge S) (finSumFinEquiv.symm i)

private theorem interface_aux_link (S : TUBlocks n) (h : S.EdgeForm)
    (i : Fin (interface_aux_seal S).t) (u w : Fin S.v) (a b : ℤˣ) (lt : u < w)
    (hu : ((interface_aux_seal S).Λ i).sign u = some a)
    (hw : ((interface_aux_seal S).Λ i).sign w = some (-b)) :
    S.IsLink ⟨interface_aux_source S i,u,w,a,b⟩ := by
  refine ⟨lt,?_⟩
  obtain ⟨i|j,rfl⟩ := finSumFinEquiv.surjective i
  · rw [interface_aux_sealList] at hu hw
    simp only [interface_aux_source,Equiv.symm_apply_apply,Sum.map_inl]
    exact ⟨hu,hw⟩
  · rw [interface_aux_sealList] at hu hw
    simp only [interface_aux_source,Equiv.symm_apply_apply,Sum.map_inr]
    exact ⟨interface_aux_isEdge S j,interface_aux_two (h.2.2.1 _ (interface_aux_isEdge S j)) lt hu hw⟩

private theorem interface_aux_sourceInj (S : TUBlocks n) : Function.Injective (interface_aux_source S) := by
  intro i k e
  apply finSumFinEquiv.symm.injective
  unfold interface_aux_source at e
  generalize finSumFinEquiv.symm i = a at *
  generalize finSumFinEquiv.symm k = b at *
  cases a <;> cases b <;> simp_all

variable {ι : Type} [Fintype ι] [LinearOrder ι]

/-- Numbering of a family of coordinate sets by consecutive intervals. -/
private def interface_aux_total (w : ι → ℕ) := ∑ i, w i

private def interface_aux_off (w : ι → ℕ) (i : ι) :=
  ∑ j ∈ Finset.univ.filter (· < i), w j

private theorem interface_aux_lt (w : ι → ℕ) {i k : ι} (h : i < k) :
    interface_aux_off w i + w i ≤ interface_aux_off w k := by
  let A := Finset.univ.filter (· < i)
  have hA : i ∉ A := by simp [A]
  have sub : insert i A ⊆ Finset.univ.filter (· < k) := by
    intro j hj
    rcases Finset.mem_insert.mp hj with rfl | e
    · simp [h]
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,lt_trans (Finset.mem_filter.mp e).2 h⟩
  rw [add_comm,show w i + interface_aux_off w i = ∑ j ∈ insert i A, w j from
    (Finset.sum_insert hA).symm]
  exact Finset.sum_le_sum_of_subset sub

private def interface_aux_slot (w : ι → ℕ) (i : ι) (j : Fin (w i)) :
    Fin (interface_aux_total w) := by
  let A := Finset.univ.filter (· < i)
  have le : interface_aux_off w i + w i ≤ interface_aux_total w := by
    rw [add_comm,show w i + interface_aux_off w i = ∑ k ∈ insert i A, w k from
      (Finset.sum_insert (by simp)).symm]
    exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)
  exact ⟨interface_aux_off w i + j.val,(Nat.add_lt_add_left j.isLt _).trans_le le⟩

private def interface_aux_flat (w : ι → ℕ) : (Σ i, Fin (w i)) ≃ Fin (interface_aux_total w) :=
  Equiv.ofBijective (fun a ↦ interface_aux_slot w a.1 a.2) (by
    apply (Fintype.bijective_iff_injective_and_card _).mpr
    refine ⟨?_,by rw [Fintype.card_fin,Fintype.card_sigma]; simp [interface_aux_total]⟩
    rintro ⟨i,j⟩ ⟨k,l⟩ e
    have eq : interface_aux_off w i + j.val = interface_aux_off w k + l.val := congrArg Fin.val e
    rcases lt_trichotomy i k with h|rfl|h
    · have := interface_aux_lt w h; omega
    · have : j = l := Fin.ext (Nat.add_left_cancel eq)
      rw [this]
    · have := interface_aux_lt w h; omega)

private def interface_aux_emb (w : ι → ℕ) (i : ι) : Fin (w i) ↪ Fin (interface_aux_total w) :=
  ⟨interface_aux_slot w i, fun _ _ e ↦ Fin.ext (Nat.add_left_cancel (congrArg Fin.val e))⟩

private theorem interface_aux_all (w : ι → ℕ) (x : Fin (interface_aux_total w)) :
    ∃ i j, x = interface_aux_emb w i j := by
  obtain ⟨⟨i,j⟩,rfl⟩ := (interface_aux_flat w).surjective x
  exact ⟨i,j,rfl⟩

private theorem interface_aux_diff (w : ι → ℕ) {i k : ι} {j : Fin (w i)} {l : Fin (w k)}
    (e : interface_aux_emb w i j = interface_aux_emb w k l) : i = k :=
  congrArg Sigma.fst ((interface_aux_flat w).injective (a₁:=⟨i,j⟩) (a₂:=⟨k,l⟩) e)

private def interface_aux_merge {w : ι → ℕ} {T : Type} (f : ∀ i, Fin (w i) → T)
    (j : Fin (interface_aux_total w)) : T := Sigma.uncurry f ((interface_aux_flat w).symm j)

private theorem interface_aux_at {w : ι → ℕ} {T : Type} (f : ∀ i, Fin (w i) → T)
    (i : ι) (j : Fin (w i)) : interface_aux_merge f (interface_aux_emb w i j) = f i j := by
  change Sigma.uncurry f ((interface_aux_flat w).symm (interface_aux_flat w ⟨i,j⟩)) = _
  rw [Equiv.symm_apply_apply]; rfl

variable {u w : ι → ℕ}

private def interface_aux_diag (M : ∀ i, Matrix (Fin (u i)) (Fin (w i)) ℤ) :
    Matrix (Fin (interface_aux_total u)) (Fin (interface_aux_total w)) ℤ :=
  Matrix.of (interface_aux_merge (w:=u) fun i j ↦ Function.extend (interface_aux_emb w i) ((M i).row j) 0)

private theorem interface_aux_entry (M : ∀ i, Matrix (Fin (u i)) (Fin (w i)) ℤ)
    (i : ι) (a : Fin (u i)) (b : Fin (w i)) :
    interface_aux_diag M (interface_aux_emb u i a) (interface_aux_emb w i b) = M i a b := by
  rw [interface_aux_diag,Matrix.of_apply,interface_aux_at,(interface_aux_emb w i).injective.extend_apply]
  rfl

private theorem interface_aux_zero (M : ∀ i, Matrix (Fin (u i)) (Fin (w i)) ℤ)
    {i k : ι} (ne : i ≠ k) (a : Fin (u i)) (b : Fin (w k)) :
    interface_aux_diag M (interface_aux_emb u i a) (interface_aux_emb w k b) = 0 := by
  rw [interface_aux_diag,Matrix.of_apply,interface_aux_at,Function.extend_apply' _ _ _ (by
    rintro ⟨c,hc⟩;exact ne (interface_aux_diff _ hc))]
  rfl

private theorem interface_aux_trans (M : ∀ i, Matrix (Fin (u i)) (Fin (w i)) ℤ) :
    (interface_aux_diag M)ᵀ = interface_aux_diag (fun i ↦ (M i)ᵀ) := by
  ext a b
  obtain ⟨i,a,rfl⟩ := interface_aux_all _ a
  obtain ⟨k,b,rfl⟩ := interface_aux_all _ b
  by_cases e : i = k
  · subst k; rw [transpose_apply,interface_aux_entry,interface_aux_entry,transpose_apply]
  · rw [transpose_apply,interface_aux_zero _ (Ne.symm e),interface_aux_zero _ e]

private theorem interface_aux_mul (M : ∀ i, Matrix (Fin (u i)) (Fin (w i)) ℤ)
    (x : Fin (interface_aux_total w) → ℚ) (i : ι) :
    (overQ (interface_aux_diag M) *ᵥ x) ∘ interface_aux_emb u i = overQ (M i) *ᵥ (x ∘ interface_aux_emb w i) := by
  ext a
  simp only [Function.comp_apply,mulVec,dotProduct,overQ,Matrix.map_apply,Int.coe_castRingHom]
  rw [← (interface_aux_flat w).sum_comp,Fintype.sum_sigma,Finset.sum_eq_single i]
  · exact Finset.sum_congr rfl fun j _ ↦ by
      change ((interface_aux_diag M (interface_aux_emb u i a) (interface_aux_emb w i j):ℤ):ℚ) * x (interface_aux_emb w i j) = _
      rw [interface_aux_entry]
  · intro k _ ne
    exact Finset.sum_eq_zero fun j _ ↦ by
      change ((interface_aux_diag M (interface_aux_emb u i a) (interface_aux_emb w k j):ℤ):ℚ) * x (interface_aux_emb w k j) = _
      rw [interface_aux_zero _ ne.symm,Int.cast_zero,zero_mul]
  · simp

private def interface_aux_pad (w : ι → ℕ) (i : ι) (L : TerminalList (w i)) : TerminalList (interface_aux_total w) :=
  ⟨L.grounded,Function.extend (interface_aux_emb w i) L.sign (fun _ ↦ none)⟩

private def interface_aux_sum (S : ∀ i, TUBlocks (w i)) : TUBlocks (interface_aux_total w) where
  m := interface_aux_total fun i ↦ (S i).m
  v := interface_aux_total fun i ↦ (S i).v
  t := interface_aux_total fun i ↦ (S i).t
  M := interface_aux_diag fun i ↦ (S i).M
  P := interface_aux_diag fun i ↦ (S i).P
  part := interface_aux_merge (w:=fun i ↦ (S i).t) fun i a ↦ ((S i).part a).map (interface_aux_emb w i)
  Λ := interface_aux_merge (w:=fun i ↦ (S i).t) fun i a ↦ interface_aux_pad (fun i ↦ (S i).v) i ((S i).Λ a)

private def interface_aux_rowIn (S : ∀ i, TUBlocks (w i)) (i : ι) :=
  Sum.map (interface_aux_emb (fun k ↦ (S k).m) i) (interface_aux_emb (fun k ↦ (S k).v) i)

private theorem interface_aux_back (S : ∀ i, TUBlocks (w i))
    (x : Fin (interface_aux_sum S).m ⊕ Fin (interface_aux_sum S).v → ℚ) (i : ι) :
    ((overQ ((interface_aux_sum S).M.fromRows (interface_aux_sum S).P))ᵀ *ᵥ x) ∘ interface_aux_emb w i =
      (overQ ((S i).M.fromRows (S i).P))ᵀ *ᵥ (x ∘ interface_aux_rowIn S i) := by
  have split {n : ℕ} (T : TUBlocks n) (z : Fin T.m ⊕ Fin T.v → ℚ) :
      (overQ (T.M.fromRows T.P))ᵀ *ᵥ z =
        overQ T.Mᵀ *ᵥ (z ∘ Sum.inl) + overQ T.Pᵀ *ᵥ (z ∘ Sum.inr) := by
    ext j
    simp [mulVec,dotProduct,Fintype.sum_sum_type,overQ]
  rw [split,split]
  have m : (interface_aux_sum S).Mᵀ = interface_aux_diag (fun i ↦ (S i).Mᵀ) := interface_aux_trans _
  have p : (interface_aux_sum S).Pᵀ = interface_aux_diag (fun i ↦ (S i).Pᵀ) := interface_aux_trans _
  rw [m,p,Pi.add_comp]
  exact congrArg₂ (· + ·) (interface_aux_mul (fun i ↦ (S i).Mᵀ) (x ∘ Sum.inl) i)
    (interface_aux_mul (fun i ↦ (S i).Pᵀ) (x ∘ Sum.inr) i)

private theorem interface_aux_ind (S : ∀ i, TUBlocks (w i)) (h : ∀ i, (S i).Independent) :
    (interface_aux_sum S).Independent := by
  change LinearIndependent ℚ (overQ ((interface_aux_sum S).M.fromRows (interface_aux_sum S).P))ᵀ.col
  rw [← Matrix.mulVec_injective_iff]
  intro x y eq
  have localEq (i) : x ∘ interface_aux_rowIn S i = y ∘ interface_aux_rowIn S i := by
    apply (Matrix.mulVec_injective_iff (M:=(overQ ((S i).M.fromRows (S i).P))ᵀ)).mpr (h i)
    rw [← interface_aux_back,← interface_aux_back,eq]
  funext a
  cases a with
  | inl a =>
    obtain ⟨i,j,rfl⟩ := interface_aux_all (fun i ↦ (S i).m) a
    exact congrFun (localEq i) (.inl j)
  | inr a =>
    obtain ⟨i,j,rfl⟩ := interface_aux_all (fun i ↦ (S i).v) a
    exact congrFun (localEq i) (.inr j)

private theorem interface_aux_space (S : ∀ i, TUBlocks (w i)) (b : Bool) (x : Fin (interface_aux_total w) → ℚ) :
    x ∈ (interface_aux_sum S).space b ↔ ∀ i, x ∘ interface_aux_emb w i ∈ (S i).space b := by
  cases b with
  | false =>
    have mem {n : ℕ} (T : TUBlocks n) (y) :
        y ∈ T.space false ↔ ∃ z, (overQ (T.M.fromRows T.P))ᵀ *ᵥ z = y := by
      change y ∈ Submodule.span ℚ (Set.range (overQ (T.M.fromRows T.P))ᵀ.col) ↔ _
      rw [← range_mulVecLin]; rfl
    simp only [mem]
    constructor
    · rintro ⟨z,rfl⟩ i
      exact ⟨_,(interface_aux_back S z i).symm⟩
    · intro h
      choose z hz using h
      let y : Fin (interface_aux_sum S).m ⊕ Fin (interface_aux_sum S).v → ℚ :=
        Sum.elim (interface_aux_merge (w:=fun i ↦ (S i).m) (fun i j ↦ z i (.inl j)))
          (interface_aux_merge (w:=fun i ↦ (S i).v) (fun i j ↦ z i (.inr j)))
      have e (i) : y ∘ interface_aux_rowIn S i = z i := by
        funext j
        cases j with
        | inl j => exact interface_aux_at (w:=fun i ↦ (S i).m) (fun i j ↦ z i (.inl j)) i j
        | inr j => exact interface_aux_at (w:=fun i ↦ (S i).v) (fun i j ↦ z i (.inr j)) i j
      refine ⟨y,?_⟩
      funext a
      obtain ⟨i,j,rfl⟩ := interface_aux_all _ a
      exact congrFun ((interface_aux_back S y i).trans (by rw [e,hz])) j
  | true =>
    have mem {n : ℕ} (T : TUBlocks n) (y) :
        y ∈ T.space true ↔ overQ T.M *ᵥ y = 0 ∧ overQ T.P *ᵥ y = 0 := by
      change overQ (T.M.fromRows T.P) *ᵥ y = 0 ↔ _
      exact ⟨fun h ↦ ⟨funext fun j ↦ congrFun h (.inl j),funext fun j ↦ congrFun h (.inr j)⟩,
        fun h ↦ funext (Sum.rec (fun j ↦ congrFun h.1 j) (fun j ↦ congrFun h.2 j))⟩
    have diag {u : ι → ℕ} (M : ∀ i, Matrix (Fin (u i)) (Fin (w i)) ℤ) :
        overQ (interface_aux_diag M) *ᵥ x = 0 ↔ ∀ i, overQ (M i) *ᵥ (x ∘ interface_aux_emb w i) = 0 := by
      simp only [← interface_aux_mul]
      exact ⟨fun e i ↦ by rw [e];rfl,fun h ↦ funext fun a ↦ by
        obtain ⟨i,j,rfl⟩ := interface_aux_all _ a; exact congrFun (h i) j⟩
    simp only [mem,forall_and]
    exact and_congr (diag (fun i ↦ (S i).M)) (diag (fun i ↦ (S i).P))

private theorem interface_aux_circuit {I J : Type} [Fintype I] [Fintype J]
    {L : RationalSpace I} {R : RationalSpace J}
    (e : I ≃ J) (hs : ∀ x, x ∈ R ↔ x ∘ e ∈ L)
    (z : J → ℤ) (hz : Circuit R z) : Circuit L (z ∘ e) := by
  have nonzero {K : Type} [Zero K] {f : J → K} (h : f ≠ 0) : f ∘ e ≠ 0 := by
    intro eq
    exact h (funext fun i ↦ by obtain ⟨k,rfl⟩ := e.surjective i;exact congrFun eq k)
  refine ⟨nonzero hz.1,(hs _).mp hz.2.1, Nat.eq_one_of_dvd_one ?_,?_⟩
  · rw [← hz.2.2.1]
    apply Finset.dvd_gcd
    intro i _
    obtain ⟨k,rfl⟩ := e.surjective i
    exact Finset.gcd_dvd (Finset.mem_univ k)
  · intro y hy hm h
    have mem : y ∘ e.symm ∈ R := (hs _).mpr (by simpa [Function.comp_assoc] using hm)
    have sub : Function.support (y ∘ e.symm) ⊆ Function.support z := by
      intro i
      obtain ⟨j,rfl⟩ := e.surjective i
      simpa [Function.mem_support] using (@h j)
    have eq := hz.2.2.2 _ (by
      intro h0
      apply hy
      funext i
      simpa using congrFun h0 (e i)) mem sub
    apply Set.Subset.antisymm h
    intro i hi
    have hit : e i ∈ Function.support z := hi
    rw [← eq] at hit
    simpa using hit

private theorem interface_aux_diagTU (M : ∀ i, Matrix (Fin (u i)) (Fin (w i)) ℤ)
    (i : ι) (A : Finset (Fin (w i)))
    (h : TU ((M i).submatrix id (Subtype.val : A → Fin (w i)))) :
    TU ((interface_aux_diag M).submatrix id (Subtype.val : ↥(A.map (interface_aux_emb w i)) → _)) := by
  intro k f g hf hg
  let e := Finset.equivMap (interface_aux_emb w i) A
  by_cases hit : ∀ a, ∃ j, f a = interface_aux_emb u i j
  · choose j hj using hit
    have eq : ((interface_aux_diag M).submatrix id (Subtype.val : ↥(A.map (interface_aux_emb w i)) → _)).submatrix f g =
        ((M i).submatrix id (Subtype.val : A → _)).submatrix j (e.symm ∘ g) := by
      ext a b
      simp only [submatrix_apply,id_eq,Function.comp_apply,hj]
      obtain ⟨d,hd⟩ := e.surjective (g b)
      rw [← hd,e.symm_apply_apply]
      exact interface_aux_entry M i _ d.val
    rw [eq]
    exact (Matrix.isTotallyUnimodular_iff _).mp h _ _ _
  push Not at hit
  obtain ⟨a,ha⟩ := hit
  refine ⟨0,?_⟩
  rw [SignType.coe_zero,eq_comm]
  apply det_eq_zero_of_row_eq_zero a
  intro b
  obtain ⟨l,j,hj⟩ := interface_aux_all _ (f a)
  obtain ⟨d,hd⟩ := e.surjective (g b)
  simp only [submatrix_apply,id_eq,hj,← hd]
  have ne : l ≠ i := by rintro rfl; exact ha j hj
  exact interface_aux_zero M ne j d.val

private theorem interface_aux_padCond {v : ι → ℕ} (M : ∀ i, Matrix (Fin (u i)) (Fin (w i)) ℤ)
    (P : ∀ i, Matrix (Fin (v i)) (Fin (w i)) ℤ)
    (i : ι) (A : Finset (Fin (w i))) (L : TerminalList (v i)) (h : interface_aux_cond (M i) (P i) A L) :
    interface_aux_cond (interface_aux_diag M) (interface_aux_diag P) (A.map (interface_aux_emb w i)) (interface_aux_pad v i L) := by
  let B := A.map (interface_aux_emb w i)
  let e : A ≃ B := Finset.equivMap _ _
  have kr (x : B → ℚ) :
      x ∈ kernel ((interface_aux_diag M).submatrix id (Subtype.val : B → _)) ↔
        x ∘ e ∈ kernel ((M i).submatrix id (Subtype.val : A → _)) := by
    have eq (a : Fin (u i)) :
        (overQ ((interface_aux_diag M).submatrix id (Subtype.val : B → _)) *ᵥ x) (interface_aux_emb u i a) =
        (overQ ((M i).submatrix id (Subtype.val : A → _)) *ᵥ (x ∘ e)) a := by
      rw [mulVec,mulVec,dotProduct,dotProduct,← e.sum_comp]
      exact Finset.sum_congr rfl fun k _ ↦ congrArg (fun z : ℤ ↦ (z : ℚ) * x (e k))
        (interface_aux_entry M i a k.val)
    constructor
    · intro hz
      exact funext fun a ↦ (eq a).symm.trans (congrFun hz (interface_aux_emb u i a))
    · intro hz
      funext a
      obtain ⟨l,j,rfl⟩ := interface_aux_all u a
      by_cases ne : l = i
      · subst l; exact (eq j).trans (congrFun hz j)
      change (overQ ((interface_aux_diag M).submatrix id (Subtype.val : B → _)) *ᵥ x) _ = 0
      rw [mulVec,dotProduct,← e.sum_comp]
      apply Finset.sum_eq_zero
      intro k _
      change (interface_aux_diag M (interface_aux_emb u l j) (interface_aux_emb w i k.val) : ℚ) * _ = 0
      rw [interface_aux_zero _ ne,Int.cast_zero,zero_mul]
  intro z hz
  let pad := fun x : Fin (v i) → ℤ ↦ Function.extend (interface_aux_emb v i) x 0
  have zero (x) (l : ι) (ne : l ≠ i) (a : Fin (v l)) : pad x (interface_aux_emb v l a) = 0 :=
    Function.extend_apply' _ _ _ (by rintro ⟨b,hb⟩; exact ne (interface_aux_diff _ hb).symm)
  have val (x j) : pad x (interface_aux_emb v i j) = x j := (interface_aux_emb v i).injective.extend_apply _ _ _
  have hit (x) (hx : x ∈ L.entries) : pad x ∈ (interface_aux_pad v i L).entries := by
    rcases hx with ⟨p,rfl⟩ | ⟨a,s,hs,rfl⟩
    · left; refine ⟨p,?_⟩
      ext j
      obtain ⟨l,k,rfl⟩ := interface_aux_all v j
      by_cases ne : l = i
      · subst l; exact val _ _
      · exact zero _ _ ne _
    · right
      refine ⟨interface_aux_emb v i a,s,((interface_aux_emb v i).injective.extend_apply _ (fun _ ↦ none) _).trans hs,?_⟩
      ext j
      obtain ⟨l,k,rfl⟩ := interface_aux_all v j
      by_cases ne : l = i
      · subst l; rw [val]; simp [signedUnit]
      rw [zero _ _ ne,signedUnit,ite_eq_right (fun h ↦ ne (interface_aux_diff _ h))]
  let t := (P i).submatrix id (Subtype.val : A → _) *ᵥ (z ∘ e)
  have eq : (interface_aux_diag P).submatrix id (Subtype.val : B → _) *ᵥ z = pad t := by
    ext j
    obtain ⟨l,k,rfl⟩ := interface_aux_all v j
    rw [mulVec,dotProduct,← e.sum_comp]
    by_cases ne : l = i
    · subst l; rw [val]
      exact Finset.sum_congr rfl fun a _ ↦ congrArg (· * z (e a)) (interface_aux_entry P i k a.val)
    rw [zero _ _ ne]
    exact Finset.sum_eq_zero fun a _ ↦ by
      change interface_aux_diag P (interface_aux_emb v l k) (interface_aux_emb w i a.val) * _ = _
      rw [interface_aux_zero _ ne,zero_mul]
  dsimp only
  rw [eq]
  rcases h _ (interface_aux_circuit e kr _ hz) with ht | ⟨x,hx,y,hy,ht⟩
  · left
    rw [show t = 0 from ht]
    ext j
    obtain ⟨l,k,rfl⟩ := interface_aux_all v j
    by_cases ne : l = i
    · subst l; exact val _ _
    · exact zero _ _ ne _
  · right
    refine ⟨_,hit _ hx,_,hit _ hy,?_⟩
    ext j
    obtain ⟨l,k,rfl⟩ := interface_aux_all v j
    rw [Pi.sub_apply]
    by_cases ne : l = i
    · subst l; rw [val,val,val];exact congrFun ht k
    rw [zero _ _ ne,zero _ _ ne,zero _ _ ne,sub_zero]

private theorem interface_aux_parts (S : ∀ i, TUBlocks (w i)) (i : ι) (a : Fin (S i).t) :
    (interface_aux_sum S).part (interface_aux_emb (fun k ↦ (S k).t) i a) = ((S i).part a).map (interface_aux_emb w i) :=
  interface_aux_at (w:=fun i ↦ (S i).t) (fun i j ↦ ((S i).part j).map (interface_aux_emb w i)) i a

private theorem interface_aux_lists (S : ∀ i, TUBlocks (w i)) (i : ι) (a : Fin (S i).t) :
    (interface_aux_sum S).Λ (interface_aux_emb (fun k ↦ (S k).t) i a) = interface_aux_pad (fun k ↦ (S k).v) i ((S i).Λ a) :=
  interface_aux_at (w:=fun i ↦ (S i).t) (fun i j ↦ interface_aux_pad (fun k ↦ (S k).v) i ((S i).Λ j)) i a

private theorem interface_aux_system (S : ∀ i, TUBlocks (w i)) (h : ∀ i, (S i).System) :
    (interface_aux_sum S).System := by
  let r := fun i ↦ (S i).m
  let t := fun i ↦ (S i).t
  refine ⟨⟨?_,?_,?_⟩,?_,?_,?_⟩
  · intro a
    obtain ⟨i,j,rfl⟩ := interface_aux_all t a
    obtain ⟨ne,tu⟩ := (h i).1.1 j
    unfold TUBlocks.block
    rw [interface_aux_parts]
    exact ⟨ne.map,interface_aux_diagTU (fun i ↦ (S i).M) i _ tu⟩
  · intro a b ne
    obtain ⟨i,j,rfl⟩ := interface_aux_all t a
    obtain ⟨k,l,rfl⟩ := interface_aux_all t b
    rw [interface_aux_parts,interface_aux_parts]
    apply Finset.disjoint_left.mpr
    intro c hc hd
    obtain ⟨x,hx,rfl⟩ := Finset.mem_map.mp hc
    obtain ⟨y,hy,e⟩ := Finset.mem_map.mp hd
    obtain rfl := interface_aux_diff w e
    obtain rfl := (interface_aux_emb w _).injective e
    exact Finset.disjoint_left.mp ((h _).1.2.1 (fun eq ↦ ne (congrArg _ eq))) hx hy
  · intro a
    obtain ⟨i,j,rfl⟩ := interface_aux_all r a
    obtain ⟨b,hb⟩ := (h i).1.2.2 j
    refine ⟨interface_aux_emb t i b,?_⟩
    rw [interface_aux_parts]
    intro c hc
    obtain ⟨k,d,rfl⟩ := interface_aux_all w c
    by_cases eq : i = k
    · subst k
      exact (interface_aux_entry (fun i ↦ (S i).M) i j d).trans
        (hb d (fun mem ↦ hc (Finset.mem_map.mpr ⟨_,mem,rfl⟩)))
    · exact interface_aux_zero (fun i ↦ (S i).M) eq _ _
  · intro c
    obtain ⟨i,j,rfl⟩ := interface_aux_all w c
    obtain ⟨a,ha⟩ := (h i).2.1 j
    exact ⟨interface_aux_emb t i a, by rw [interface_aux_parts]; exact Finset.mem_map.mpr ⟨_,ha,rfl⟩⟩
  · intro a
    obtain ⟨i,j,rfl⟩ := interface_aux_all t a
    rw [interface_aux_lists]; exact (h i).2.2.1 j
  · intro a
    obtain ⟨i,j,rfl⟩ := interface_aux_all t a
    change interface_aux_cond _ _ ((interface_aux_sum S).part _) ((interface_aux_sum S).Λ _)
    rw [interface_aux_parts,interface_aux_lists]
    exact interface_aux_padCond (fun i ↦ (S i).M) (fun i ↦ (S i).P) i _ _ ((h i).2.2.2 j)

private abbrev interface_aux_idx (F : EdgeSum n) (b : Bool) := {i // F.useKernel i = b}

private def interface_aux_cols (F : EdgeSum n) (b : Bool) (i : interface_aux_idx F b) := F.size i.val

private def interface_aux_family (F : EdgeSum n) (b : Bool) (i : interface_aux_idx F b) : TUBlocks (interface_aux_cols F b i) :=
  interface_aux_seal (F.system i.val)

private def interface_aux_join (F : EdgeSum n) (b : Bool) := interface_aux_sum (interface_aux_family F b)

private def interface_aux_coord (F : EdgeSum n) (b : Bool) : Fin (interface_aux_total (interface_aux_cols F b)) ↪ Fin n :=
  let e : (Σ i : interface_aux_idx F b, Fin (interface_aux_cols F b i)) ↪ (Σ i, Fin (F.size i)) :=
    ⟨fun v ↦ ⟨v.1.val,v.2⟩,by
      rintro ⟨⟨i,hi⟩,x⟩ ⟨⟨j,hj⟩,y⟩ eq
      obtain rfl : i = j := congrArg Sigma.fst eq
      have : x = y := eq_of_heq (Sigma.mk.inj eq).2
      rw [this]⟩
  ((interface_aux_flat _).symm.toEmbedding.trans e).trans F.coord.toEmbedding

private theorem interface_aux_coordinate (F : EdgeSum n) (b : Bool) (i : interface_aux_idx F b) (j : Fin (F.size i.val)) :
    interface_aux_coord F b (interface_aux_emb (interface_aux_cols F b) i j) = F.coord ⟨i.val,j⟩ := by
  change F.coord ⟨((interface_aux_flat (interface_aux_cols F b)).symm (interface_aux_flat _ ⟨i,j⟩)).1.val,
    ((interface_aux_flat (interface_aux_cols F b)).symm (interface_aux_flat _ ⟨i,j⟩)).2⟩ = _
  rw [Equiv.symm_apply_apply]

private theorem interface_aux_coords (F : EdgeSum n) (b : Bool) :
    Set.range (interface_aux_coord F b) = coordinates F b := by
  ext j
  constructor
  · rintro ⟨k,rfl⟩
    obtain ⟨i,l,rfl⟩ := interface_aux_all _ k
    rw [interface_aux_coordinate F b i l]
    exact (show F.useKernel (F.coord.symm (F.coord ⟨i.val,l⟩)).1 = b by
      rw [Equiv.symm_apply_apply]; exact i.property)
  · change F.useKernel (F.coord.symm j).1 = b → _
    obtain ⟨⟨i,l⟩,rfl⟩ := F.coord.surjective j
    rw [Equiv.symm_apply_apply]
    intro hi
    exact ⟨_,interface_aux_coordinate F b ⟨i,hi⟩ l⟩

private theorem interface_aux_split {F : EdgeSum n} {R : RationalSpace (Fin n)} (h : F.Presents R)
    (x : Fin n → ℚ) : x ∈ R ↔ ∀ b, x ∘ interface_aux_coord F b ∈ (interface_aux_join F b).space b := by
  rw [h.2]
  simp only [interface_aux_join,interface_aux_space]
  have e (b) (i : interface_aux_idx F b) : (x ∘ interface_aux_coord F b) ∘ interface_aux_emb (interface_aux_cols F b) i =
      fun j ↦ x (F.coord ⟨i.val,j⟩) := funext fun _ ↦ congrArg x (interface_aux_coordinate F b i _)
  constructor
  · intro hx b i
    rw [e]
    change _ ∈ (F.system i.val).space b
    have z := hx i.val
    rw [i.property] at z
    exact z
  · intro hx i
    have p := hx (F.useKernel i) ⟨i,rfl⟩
    rw [e] at p
    exact p

private theorem interface_aux_project {F : EdgeSum n} {R : RationalSpace (Fin n)} (h : F.Presents R) (b) :
    (interface_aux_join F b).space b = R.map (read ℚ (interface_aux_coord F b)) := by
  ext y
  constructor
  · intro hy
    let x := Function.extend (interface_aux_coord F b) y (0 : Fin n → ℚ)
    have e : x ∘ interface_aux_coord F b = y := funext fun j ↦ (interface_aux_coord F b).injective.extend_apply _ _ j
    refine ⟨x, (interface_aux_split h x).mpr ?_,e⟩
    intro a
    by_cases p : a = b
    · subst a; rwa [e]
    have zero : x ∘ interface_aux_coord F a = 0 := by
      funext j
      apply Function.extend_apply'
      rintro ⟨k,he⟩
      have mem : interface_aux_coord F a j ∈ coordinates F b := by rw [← interface_aux_coords];exact ⟨_,he⟩
      have mem' : interface_aux_coord F a j ∈ coordinates F a := by rw [← interface_aux_coords]; exact ⟨_,rfl⟩
      exact p (Eq.trans (Eq.symm mem') mem)
    rw [zero];exact Submodule.zero_mem _
  · rintro ⟨x,hx,rfl⟩; exact (interface_aux_split h x).mp hx b

private theorem interface_aux_mu {F : EdgeSum n} {R : RationalSpace (Fin n)} (h : F.Presents R) (b) :
    μ ((interface_aux_join F b).space b) ≤ μ R := by
  rw [interface_aux_project h b]
  apply (projectionsSectionsAndReduction.1 R ∅).2.2.1
  let f := interface_aux_coord F b
  let g : Fin (interface_aux_total (interface_aux_cols F b)) ↪ ↥((∅ : Set (Fin n))ᶜ) :=
    ⟨fun i ↦ ⟨f i,by simp⟩,fun _ _ e ↦ f.injective (congrArg Subtype.val e)⟩
  refine ⟨∅,g,?_⟩
  ext x
  constructor
  · rintro ⟨_,⟨y,⟨hy,_⟩,rfl⟩,rfl⟩
    exact ⟨_,hy,rfl⟩
  · rintro ⟨y,hy,rfl⟩
    refine ⟨_,⟨y,⟨hy,?_⟩,rfl⟩,rfl⟩
    exact funext fun j ↦ False.elim (j.property (by simp))

private abbrev interface_aux_vert (F : EdgeSum n) := Σ i, Fin (F.system i).v

private abbrev interface_aux_dom (F : EdgeSum n) := Σ b, Fin (interface_aux_join F b).v

private abbrev interface_aux_label (F : EdgeSum n) := Σ i, Fin (F.system i).t ⊕ Fin (F.size i)

private abbrev interface_aux_block (F : EdgeSum n) := Σ b, Fin (interface_aux_join F b).t

private def interface_aux_vertex (F : EdgeSum n) : interface_aux_dom F → interface_aux_vert F :=
  fun a ↦ interface_aux_merge (w:=fun i : interface_aux_idx F a.1 ↦ (F.system i.val).v)
    (fun i k ↦ (⟨i.val,k⟩ : interface_aux_vert F)) a.2

private def interface_aux_labelOf (F : EdgeSum n) : interface_aux_block F → interface_aux_label F :=
  fun a ↦ interface_aux_merge (w:=fun i : interface_aux_idx F a.1 ↦ (interface_aux_family F a.1 i).t)
    (fun i k ↦ (⟨i.val,interface_aux_source (F.system i.val) k⟩ : interface_aux_label F)) a.2

private theorem interface_aux_vertInj (F : EdgeSum n) : Function.Injective (interface_aux_vertex F) := by
  rintro ⟨b,u⟩ ⟨c,w⟩ he
  obtain ⟨⟨i,hi⟩,a,rfl⟩ := interface_aux_all (fun i : interface_aux_idx F b ↦ (F.system i.val).v) u
  obtain ⟨⟨j,hj⟩,d,rfl⟩ := interface_aux_all (fun i : interface_aux_idx F c ↦ (F.system i.val).v) w
  unfold interface_aux_vertex at he
  simp only [interface_aux_at] at he
  obtain rfl : i = j := congrArg Sigma.fst he
  obtain rfl : b = c := hi.symm.trans hj
  obtain rfl : a = d := eq_of_heq (Sigma.mk.inj he).2
  rfl

private theorem interface_aux_labelInj (F : EdgeSum n) : Function.Injective (interface_aux_labelOf F) := by
  rintro ⟨b,u⟩ ⟨c,w⟩ he
  obtain ⟨⟨i,hi⟩,a,rfl⟩ := interface_aux_all (fun i ↦ (interface_aux_family F b i).t) u
  obtain ⟨⟨j,hj⟩,d,rfl⟩ := interface_aux_all (fun i ↦ (interface_aux_family F c i).t) w
  unfold interface_aux_labelOf at he
  simp only [interface_aux_at] at he
  obtain rfl : i = j := congrArg Sigma.fst he
  obtain rfl : b = c := hi.symm.trans hj
  obtain rfl : a = d := interface_aux_sourceInj (F.system i) (eq_of_heq (Sigma.mk.inj he).2)
  rfl

private abbrev interface_aux_src (F : EdgeSum n) :=
  Σ b, {e : (interface_aux_join F b).Link // (interface_aux_join F b).IsLink e}

private abbrev interface_aux_dst (F : EdgeSum n) :=
  Σ i, {e : (F.system i).Link // (F.system i).IsLink e}

private def interface_aux_links (F : EdgeSum n) : SignedGraph (interface_aux_dom F) (interface_aux_src F) :=
  SignedGraph.disjointUnion fun b ↦ (interface_aux_join F b).linkGraph

private def interface_aux_tag (F : EdgeSum n) (e : interface_aux_src F) : Option (interface_aux_block F) :=
  match e.2.val.source with
  | .inl k => some ⟨e.1,k⟩
  | .inr _ => none

private theorem interface_aux_hit {w : ι → ℕ} (i : ι) (L : TerminalList (w i))
    {u : Fin (interface_aux_total w)} {a : ℤˣ} (e : (interface_aux_pad w i L).sign u = some a) :
    ∃ k, u = interface_aux_emb w i k ∧ L.sign k = some a := by
  obtain ⟨l,k,rfl⟩ := interface_aux_all w u
  by_cases p : l = i
  · subst l
    exact ⟨k,rfl, ((interface_aux_emb w i).injective.extend_apply L.sign (fun _ ↦ none) k).symm.trans e⟩
  have z : (interface_aux_pad w i L).sign (interface_aux_emb w l k) = none :=
    Function.extend_apply' (f:=interface_aux_emb w i) L.sign (fun _ ↦ none) (interface_aux_emb w l k)
      (by rintro ⟨j,hj⟩;exact p (interface_aux_diff _ hj).symm)
  rw [z] at e;cases e

private theorem interface_aux_liftLink {F : EdgeSum n} (h : ∀ i, (F.system i).EdgeForm) (e : interface_aux_src F) :
    ∃ d : interface_aux_dst F,
      F.links.left d = interface_aux_vertex F ((interface_aux_links F).left e) ∧
      F.links.right d = interface_aux_vertex F ((interface_aux_links F).right e) ∧
      F.links.ε d = (interface_aux_links F).ε e ∧ F.links.ε' d = (interface_aux_links F).ε' e ∧
      ∃ k, interface_aux_tag F e = some k ∧ (⟨d.1,d.2.val.source⟩ : interface_aux_label F) = interface_aux_labelOf F k := by
  rcases e with ⟨b,⟨⟨s,u,w,a,c⟩,lt,p⟩⟩
  cases s with
  | inr j =>
    have sys := interface_aux_system (interface_aux_family F b) fun i ↦ interface_aux_sealSystem _ (h i.val)
    obtain ⟨k,hk⟩ := sys.2.1 j
    exact False.elim (p.1 k hk)
  | inl k =>
    change ((interface_aux_join F b).Λ k).sign u = some a ∧
      ((interface_aux_join F b).Λ k).sign w = some (-c) at p
    obtain ⟨i,j,rfl⟩ := interface_aux_all (fun i ↦ (interface_aux_family F b i).t) k
    unfold interface_aux_join at p
    rw [interface_aux_lists] at p
    obtain ⟨u,rfl,hu⟩ := interface_aux_hit _ _ p.1
    obtain ⟨w,rfl,hw⟩ := interface_aux_hit _ _ p.2
    have le : u < w := Nat.lt_of_add_lt_add_left lt
    have link := interface_aux_link (F.system i.val) (h _) j u w a c le hu hw
    refine ⟨⟨i.val,⟨_,link⟩⟩,?_,?_,rfl,rfl,_,rfl,?_⟩
    · exact (interface_aux_at (w:=fun i : interface_aux_idx F b ↦ (F.system i.val).v)
        (fun i k ↦ (⟨i.val,k⟩ : interface_aux_vert F)) i u).symm
    · exact (interface_aux_at (w:=fun i : interface_aux_idx F b ↦ (F.system i.val).v)
        (fun i k ↦ (⟨i.val,k⟩ : interface_aux_vert F)) i w).symm
    · exact (interface_aux_at (w:=fun i ↦ (interface_aux_family F b i).t)
        (fun i k ↦ (⟨i.val,interface_aux_source (F.system i.val) k⟩ : interface_aux_label F)) i j).symm

private theorem interface_aux_packing {F : EdgeSum n} {K : ℕ} (h : ∀ i, (F.system i).EdgeForm)
    (pk : F.links.PackingAtMost K) : (interface_aux_links F).PackingAtMost K := by
  choose f hl hr ha hb g hg he using interface_aux_liftLink h
  have inj : Function.Injective f := by
    intro e d eq
    have el : (interface_aux_links F).left e = (interface_aux_links F).left d :=
      interface_aux_vertInj F (by rw [← hl,← hl,eq])
    have er : (interface_aux_links F).right e = (interface_aux_links F).right d :=
      interface_aux_vertInj F (by rw [← hr,← hr,eq])
    have ea : (interface_aux_links F).ε e = (interface_aux_links F).ε d := by rw [← ha,← ha,eq]
    have eb : (interface_aux_links F).ε' e = (interface_aux_links F).ε' d := by rw [← hb,← hb,eq]
    have tags : g e = g d := interface_aux_labelInj F (by rw [← he,← he,eq])
    have te := hg e
    have td := hg d
    rw [tags] at te
    rcases e with ⟨b,⟨⟨s,u,w,a,c⟩,p⟩⟩
    rcases d with ⟨b',⟨⟨s',u',w',a',c'⟩,q⟩⟩
    obtain rfl : b = b' := congrArg Sigma.fst el
    obtain rfl : u = u' := eq_of_heq (Sigma.mk.inj el).2
    obtain rfl : w = w' := eq_of_heq (Sigma.mk.inj er).2
    obtain rfl : a = a' := ea
    obtain rfl : c = c' := eb
    cases s <;> cases s' <;> simp only [interface_aux_tag,reduceCtorEq] at te td
    · have eqs := (Sigma.mk.inj (Option.some.inj (te.trans td.symm))).2
      cases eq_of_heq eqs
      rfl
  exact interface_aux_pack pk ⟨_,interface_aux_vertInj F⟩ ⟨f,inj⟩ hl hr
    (fun e ↦ by change F.links.σ (f e) = _; rw [SignedGraph.σ,ha,hb];rfl)

private theorem interface_aux_output {F : EdgeSum n} {R : RationalSpace (Fin n)} {K : ℕ}
    (h : F.Presents R) (bound : μ R ≤ 2^K) (pk : F.links.PackingAtMost K)
    (v : Bool → Value) (code : ∀ b, SystemOutput (interface_aux_join F b) (interface_aux_coord F b) (v b)) :
    Output F R K (.pair (v false) (v true)) := by
  refine ⟨_,interface_aux_coord F,interface_aux_join F,v,rfl,fun b ↦ ⟨interface_aux_coords F b,code b,?_,?_,
    interface_aux_project h b,(interface_aux_mu h b).trans bound⟩,interface_aux_split h,interface_aux_packing h.1 pk⟩
  · exact interface_aux_system (interface_aux_family F b) (fun i ↦ interface_aux_sealSystem _ (h.1 i.val))
  · exact interface_aux_ind (interface_aux_family F b) (fun i ↦ (h.1 i.val).1)

end

section

open Interface GroupSFM

variable {Ω Δ : Type} {G : interface_aux_env Ω} {W : interface_aux_env Δ}

variable {x y z : Ω → Value} {s t : Ω → ℕ}

variable {n m : Ω → ℕ} {v : ∀ i, Fin (n i) → Value} {f g : Ω → Bool}

private def interface_aux_one (x : Value) : Value := .pair (.idx 1) x

private def interface_aux_vec {n : ℕ} (v : Fin n → Value) : Value := .pair (.idx 3) (.vec n v)

private def interface_aux_if (b : Bool) (x : Value) := if b then interface_aux_one x else interface_aux_none

private theorem interface_aux_C.empty (h : interface_aux_C G (fun _ ↦ interface_aux_units)) :
    interface_aux_C G (fun _ ↦ interface_aux_none) := (h.nat 0).pair (h.bit false)

private theorem interface_aux_C.append (h : interface_aux_C G (fun _ ↦ interface_aux_units)) (a : interface_aux_C G x s) (b : interface_aux_C G y s) :
    interface_aux_C G (fun i ↦ interface_aux_both (x i) (y i)) s :=
  ((h.nat 2).free s).pair (a.pair b)

private theorem interface_aux_C.emit (h : interface_aux_C G (fun _ ↦ interface_aux_units)) (a : interface_aux_C G (fun i ↦ .bit (f i)) s)
    (b : interface_aux_C G x s) : interface_aux_C G (fun i ↦ interface_aux_if (f i) (x i)) s :=
  a.choose ((h.fst.free s).pair b) (h.empty.free s)

private theorem interface_aux_C.batch (h : interface_aux_C G (fun _ ↦ interface_aux_units)) {d : Steps n → ℕ}
    (length : interface_aux_C G (fun i ↦ .idx (n i)))
    (bound : ∀ i, ∑ j : Fin (n i), (d ⟨i,j⟩ + 1) ≤ s i + 1)
    (body : ∀ W : interface_aux_env (Steps n), interface_aux_lift W G Sigma.fst →
      interface_aux_C W (fun i ↦ .idx i.2.val) → interface_aux_C W (fun i ↦ v i.1 i.2) d) :
    interface_aux_C G (fun i ↦ interface_aux_vec (v i)) s :=
  ((h.nat 3).free s).pair (length.tab bound body)

private def interface_aux_pre {r : ℕ} (a : Fin r → ℕ) (k : ℕ) :=
  ∑ j ∈ Finset.univ.filter (fun j : Fin r ↦ j.val < k), a j

private theorem interface_aux_pzero {r : ℕ} (a : Fin r → ℕ) : interface_aux_pre a 0 = 0 := by simp [interface_aux_pre]

private theorem interface_aux_pfull {r : ℕ} (a : Fin r → ℕ) : interface_aux_pre a r = interface_aux_total a := by
  simp [interface_aux_pre,interface_aux_total]

private theorem interface_aux_ple {r : ℕ} (a : Fin r → ℕ) (k : ℕ) : interface_aux_pre a k ≤ interface_aux_total a :=
  Finset.sum_le_sum_of_subset (Finset.filter_subset ..)

private theorem interface_aux_psucc {r : ℕ} (a : Fin r → ℕ) (j : Fin r) :
    interface_aux_pre a (j.val+1) = interface_aux_pre a j.val + a j := by
  have e : Finset.univ.filter (fun l : Fin r ↦ l.val < j.val+1) =
      insert j (Finset.univ.filter fun l ↦ l.val < j.val) := by
    ext i
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_insert,Fin.ext_iff]
    omega
  rw [interface_aux_pre,e,Finset.sum_insert (by simp),add_comm];rfl

private theorem interface_aux_rollStep {r : ℕ} (a : Fin r → Value) (j : Fin r) :
    interface_aux_roll a (j.val+1) = interface_aux_both (interface_aux_roll a j.val) (a j) := by
  simp [interface_aux_roll]

private theorem interface_aux_rollSize {r : ℕ} (a : Fin r → Value) (k : ℕ) :
    (interface_aux_roll a k).words ≤ 3 + interface_aux_pre (fun j ↦ (a j).words + 5) k := by
  induction k with
  | zero => simp [interface_aux_roll,interface_aux_none,Value.words]
  | succ k ih =>
    by_cases h : k < r
    · rw [interface_aux_psucc _ (⟨k,h⟩ : Fin r),interface_aux_rollStep a ⟨k,h⟩]
      simp only [interface_aux_both,Value.words]
      omega
    · simp [interface_aux_roll,h,interface_aux_none,Value.words]

private theorem interface_aux_rollWidth {r B : ℕ} (a : Fin r → Value) (h : ∀ j, (a j).width ≤ B) (k : ℕ) :
    (interface_aux_roll a k).width ≤ B := by
  induction k with
  | zero => simp [interface_aux_roll,interface_aux_none,Value.width]
  | succ k ih =>
    by_cases hk : k < r
    · rw [interface_aux_rollStep a ⟨k,hk⟩]
      exact max_le (Nat.zero_le _) (max_le ih (h _))
    · simp [interface_aux_roll,hk,interface_aux_none,Value.width]

private theorem interface_aux_rollRec {r : ℕ} {a : Fin r → Value} {A : Fin r → Set Value}
    (h : ∀ j, Records (a j) (A j)) : Records (interface_aux_roll a r) {x | ∃ j, x ∈ A j} := by
  have aux (k : ℕ) (hk : k ≤ r) : Records (interface_aux_roll a k) {x | ∃ j, j.val < k ∧ x ∈ A j} := by
    induction k with
    | zero => simpa [interface_aux_roll,interface_aux_none] using Records.empty
    | succ k ih =>
      let i : Fin r := ⟨k,hk⟩
      rw [interface_aux_rollStep a i]
      convert (ih (by omega)).append (h i) using 1 <;> try rfl
      ext x
      simp only [Set.mem_union,Set.mem_ofPred_eq]
      constructor
      · rintro ⟨j,hj,p⟩
        by_cases z : j.val < k
        · exact Or.inl ⟨j,z,p⟩
        have : j = i := Fin.ext (by dsimp [i];omega)
        exact Or.inr (this ▸ p)
      · rintro (⟨j,p,q⟩ | p)
        · exact ⟨j,by omega,q⟩
        · exact ⟨i,Nat.lt_succ_self _,p⟩
  simpa using aux r le_rfl

private theorem interface_aux_vecRec {r : ℕ} {a : Fin r → Value} {A : Fin r → Set Value}
    (h : ∀ j, Records (a j) (A j)) : Records (interface_aux_vec a) {x | ∃ j, x ∈ A j} := by
  convert Records.vector h using 1 <;> try rfl
  ext; simp

private def interface_aux_packVal (a b : ℕ) (x : Value) := Value.pair (.idx a) (.pair (.idx b) x)

private def interface_aux_scan {r : ℕ} (a b : Fin r → ℕ) (x : Fin r → Value) :=
  interface_aux_packVal (interface_aux_total a) (interface_aux_total b) (interface_aux_roll x r)

private theorem interface_aux_C.scan {d : Steps n → ℕ} {a b : ∀ i, Fin (n i) → ℕ}
    (u : interface_aux_C G (fun _ ↦ interface_aux_units)) (h : interface_aux_C G (fun i ↦ .idx (n i)))
    (ta : Time G.N (fun i ↦ interface_aux_total (a i))) (tb : Time G.N (fun i ↦ interface_aux_total (b i)))
    (bound : ∀ i, ∑ j : Fin (n i), (d ⟨i,j⟩ + 1) ≤ s i + 1)
    (body : ∀ W : interface_aux_env (Steps n), interface_aux_lift W G Sigma.fst →
      interface_aux_C W (fun i ↦ .idx i.2.val) →
      interface_aux_C W (fun i ↦ .idx (interface_aux_pre (a i.1) i.2.val)) →
      interface_aux_C W (fun i ↦ .idx (interface_aux_pre (b i.1) i.2.val)) →
      interface_aux_C W (fun i ↦ interface_aux_packVal (a i.1 i.2) (b i.1 i.2) (v i.1 i.2)) d) :
    interface_aux_C G (fun i ↦ interface_aux_scan (a i) (b i) (v i)) s := by
  have hn := h.count
  have pa : Time (fun i : Steps n ↦ G.N i.1) (fun i ↦ interface_aux_pre (a i.1) i.2.val + 1) :=
    ((ta.pull Sigma.fst).mono fun i : Steps n ↦ interface_aux_ple (a i.1) i.2.val).add (.const 1)
  have pb : Time (fun i : Steps n ↦ G.N i.1) (fun i ↦ interface_aux_pre (b i.1) i.2.val + 1) :=
    ((tb.pull Sigma.fst).mono fun i : Steps n ↦ interface_aux_ple (b i.1) i.2.val).add (.const 1)
  obtain ⟨W,l,data,en,eb,_⟩ := interface_aux_extend G (@Sigma.fst Ω (fun i ↦ Fin (n i)))
    (fun i ↦ .pair (.idx i.2.val) (.pair (.idx (interface_aux_pre (a i.1) i.2.val))
      (.idx (interface_aux_pre (b i.1) i.2.val))))
    ((((hn.pull Sigma.fst).mono (x:=fun i : Steps n ↦ i.2.val+1) fun i ↦ i.2.isLt).add
      ((pa.add pb).add (.const 1))).add (.const 1)) (fun _ ↦ Nat.zero_le _)
  obtain ⟨vw,vb⟩ := (body W l data.fst data.snd.fst data.snd.snd).snd.snd.size
  rw [en] at vw
  simp only [eb] at vb
  have wt := Small.sum (f:=fun i j ↦ (v i j).words + 5) (vw.add (.const 5)) hn
  have st : Time (fun i : Steps n ↦ G.N i.1)
      (fun i ↦ (interface_aux_roll (v i.1) i.2.val).words) :=
    ((Small.const 3).add (wt.pull Sigma.fst)).mono fun i ↦
      (interface_aux_rollSize _ _).trans (Nat.add_le_add_left (interface_aux_ple _ _) _)
  let acc i k := interface_aux_packVal (interface_aux_pre (a i) k) (interface_aux_pre (b i) k) (interface_aux_roll (v i) k)
  have init : interface_aux_C G (fun i ↦ acc i 0) := by
    simp only [acc,interface_aux_pzero,interface_aux_roll]
    exact (u.nat 0).pair ((u.nat 0).pair u.empty)
  have out : interface_aux_C G (fun i ↦ acc i (n i)) s := by
    refine h.loop (a:=acc) init ((pa.add ((pb.add st).add (.const 1))).add (.const 1))
      (fun i ↦ max_le (Nat.zero_le _) (max_le (Nat.zero_le _)
        (interface_aux_rollWidth _ (fun j ↦ vb ⟨i.1,j⟩) _))) bound ?_
    intro V k j prev
    have z := body V k j prev.fst prev.snd.fst
    have r := ((prev.fst.free d).add z.fst).pair
      (((prev.snd.fst.free d).add z.snd.fst).pair
        ((u.pull k).append (prev.snd.snd.free d) z.snd.snd))
    exact r.congr fun i ↦ by simp only [acc,interface_aux_packVal,interface_aux_psucc,interface_aux_rollStep]
  simpa only [acc,interface_aux_scan,interface_aux_pfull] using out

private theorem interface_aux_C.each (h : interface_aux_C G (fun _ ↦ interface_aux_units))
    (length : interface_aux_C G (fun i ↦ .idx (n i)))
    (body : ∀ W : interface_aux_env (Steps n), interface_aux_lift W G Sigma.fst →
      interface_aux_C W (fun i ↦ .idx i.2.val) → interface_aux_C W (fun i ↦ v i.1 i.2)) :
    interface_aux_C G (fun i ↦ interface_aux_vec (v i)) n :=
  h.batch (d:=fun _ ↦ 0) length (fun i ↦ by simp) body

private theorem interface_aux_recEq {v : Value} {A B : Set Value} (h : Records v A)
    (e : ∀ x, x ∈ A ↔ x ∈ B) : Records v B := Set.ext e ▸ h

private theorem interface_aux_recIf (b : Bool) (v : Value) :
    Records (interface_aux_if b v) {x | b ∧ x = v} := by
  cases b
  · exact interface_aux_recEq .empty fun x ↦ by simp
  · exact interface_aux_recEq (.single v) fun x ↦ by simp

private def interface_aux_pair (a b : ℕ) := Value.pair (.idx a) (.idx b)

private def interface_aux_signed (a b : ℕ) (z : ℤ) := Value.pair (interface_aux_pair a b) (.rat z)

private def interface_aux_term (a b : ℕ) (z : Option ℤˣ) :=
  interface_aux_if z.isSome (interface_aux_signed a b (if z = some (-1) then -1 else 1))

private theorem interface_aux_recTerm (a b : ℕ) (z : Option ℤˣ) :
    Records (interface_aux_term a b z) {x | ∃ ε, z = some ε ∧ x = interface_aux_signed a b ε} := by
  refine interface_aux_recEq (interface_aux_recIf _ _) ?_
  intro x
  cases z with
  | none => simp
  | some ε => rcases Int.units_eq_one_or ε with rfl|rfl <;> simp

private theorem interface_aux_C.nz {a : Ω → ℤ} (h : interface_aux_C G (fun i ↦ .rat (a i)))
    (u : interface_aux_C G (fun _ ↦ interface_aux_units)) : interface_aux_C G (fun i ↦ .bit (decide (a i ≠ 0))) :=
  ((h.leQ u.zero).and (u.zero.leQ h)).not.congr fun i ↦ by
    apply congrArg Value.bit
    apply Bool.eq_iff_iff.mpr
    rw [Bool.not_eq_true',Bool.eq_false_iff,ne_eq,Bool.and_eq_true]
    simp only [decide_eq_true_eq,← le_antisymm_iff,Int.cast_eq_zero]

private theorem interface_aux_C.term {a b : Ω → ℕ} {z : Ω → Option ℤˣ}
    (u : interface_aux_C G (fun _ ↦ interface_aux_units))
    (ha : interface_aux_C G (fun i ↦ .idx (a i))) (hb : interface_aux_C G (fun i ↦ .idx (b i)))
    (p : interface_aux_C G (fun i ↦ .bit (z i).isSome))
    (q : interface_aux_C G (fun i ↦ .bit (decide (z i = some (-1))))) :
    interface_aux_C G (fun i ↦ interface_aux_term (a i) (b i) (z i)) := by
  refine (u.emit p ((ha.pair hb).pair (q.choose u.minus u.snd))).congr ?_
  intro i
  by_cases e : z i = some (-1) <;> simp [interface_aux_term,interface_aux_signed,interface_aux_pair,e]

private def interface_aux_mat {p q : ℕ} (M : Matrix (Fin p) (Fin q) ℤ) (a b : ℕ) :=
  interface_aux_vec fun j ↦ interface_aux_vec fun k ↦
    interface_aux_if (decide (M j k ≠ 0)) (interface_aux_signed (a+j.val) (b+k.val) (M j k))

private def interface_aux_members {p : ℕ} (S : TUBlocks p) (a b : ℕ) :=
  interface_aux_vec fun j ↦ interface_aux_vec fun k ↦
    interface_aux_if (decide (k ∈ S.part j)) (interface_aux_pair (a+j.val) (b+k.val))

private def interface_aux_signs {p : ℕ} (S : TUBlocks p) (a b : ℕ) :=
  interface_aux_vec fun j ↦ interface_aux_vec fun k ↦ interface_aux_term (a+j.val) (b+k.val) ((S.Λ j).sign k)

private theorem interface_aux_C.grid {z : ∀ i, Fin (m i) → Fin (n i) → Value}
    (h : interface_aux_C G (fun _ ↦ interface_aux_units))
    (rows : interface_aux_C G (fun i ↦ .idx (m i))) (cols : interface_aux_C G (fun i ↦ .idx (n i)))
    (body : ∀ {Δ : Type} (W : interface_aux_env Δ) (π : Δ → Ω), interface_aux_lift W G π →
      ∀ (j : ∀ i, Fin (m (π i))) (k : ∀ i, Fin (n (π i))),
      interface_aux_C W (fun i ↦ .idx (j i).val) → interface_aux_C W (fun i ↦ .idx (k i).val) →
      interface_aux_C W (fun i ↦ z (π i) (j i) (k i))) :
    interface_aux_C G (fun i ↦ interface_aux_vec fun j ↦ interface_aux_vec (z i j)) (fun i ↦ m i * (n i + 1)) := by
  refine h.batch (d:=fun i ↦ n i.1) rows (fun i ↦ by simp) ?_
  intro W l j
  refine (h.pull l).each (cols.pull l) ?_
  intro V r k
  exact body V _ (r.trans l) (fun i ↦ i.1.2) (fun i ↦ i.2) (j.pull r) k

private theorem interface_aux_C.mat {M : ∀ i, Matrix (Fin (m i)) (Fin (n i)) ℤ} {a b : Ω → ℕ}
    (u : interface_aux_C G (fun _ ↦ interface_aux_units)) (h : interface_aux_C G (fun i ↦ .integerMatrix (M i)))
    (c : interface_aux_C G (fun i ↦ .idx (n i)))
    (ha : interface_aux_C G (fun i ↦ .idx (a i))) (hb : interface_aux_C G (fun i ↦ .idx (b i))) :
    interface_aux_C G (fun i ↦ interface_aux_mat (M i) (a i) (b i)) (fun i ↦ m i * (n i + 1)) := by
  unfold interface_aux_mat
  refine u.grid h.len c ?_
  intro Δ W π l j k hj hk
  have x := ((h.pull l).get (j:=j) hj).get (j:=k) hk
  exact (u.pull l).emit (x.nz (u.pull l))
    ((((ha.pull l).add hj).pair ((hb.pull l).add hk)).pair x)

private def interface_aux_flag {p : ℕ} (P : Fin p → Prop) (j : Fin p) : ℕ := by
  classical
  exact if P j then 1 else 0

private theorem interface_aux_flags {p : ℕ} (P : Fin p → Prop) : interface_aux_total (interface_aux_flag P) ≤ p := by
  classical
  simp only [interface_aux_total,interface_aux_flag,Finset.sum_boole]
  exact (Finset.card_filter_le ..).trans (by simp)

private theorem interface_aux_C.flag {P : ∀ i, Fin (n i) → Prop} {j : ∀ i, Fin (n i)}
    (u : interface_aux_C G (fun _ ↦ interface_aux_units)) (p : interface_aux_C G (fun i ↦ .bit (f i)) s)
    (e : ∀ i, f i = true ↔ P i (j i)) :
    interface_aux_C G (fun i ↦ .idx (interface_aux_flag (P i) (j i))) s := by
  classical
  exact (p.choose (u.fst.free s) ((u.nat 0).free s)).congr fun i ↦ by
    by_cases l : P i (j i) <;> simp [interface_aux_flag,e,l]

private def interface_aux_nz {p : ℕ} (x : Fin p → ℤ) := interface_aux_flag fun j ↦ x j ≠ 0

private theorem interface_aux_first {p : ℕ} (x : Fin p → ℤ) (j : Fin p) :
    0 < interface_aux_pre (interface_aux_nz x) j.val ↔ ∃ k < j, x k ≠ 0 := by
  have aux (P : Fin p → Prop) : 0 < interface_aux_pre (interface_aux_flag P) j.val ↔ ∃ k < j, P k := by
    classical
    simp only [interface_aux_pre,interface_aux_flag,Finset.sum_boole,Nat.cast_id,Finset.card_pos,Finset.Nonempty,Finset.mem_filter,
      Finset.mem_univ,true_and,Fin.lt_def]
  exact aux _

private def interface_aux_column {p : ℕ} (x : Fin p → ℤ) (a b : ℕ) :=
  interface_aux_roll (fun j ↦ interface_aux_term a (b+j.val) ((interface_aux_list x).sign j)) p

private theorem interface_aux_C.chooseBit {e : Ω → Bool}
    (h : interface_aux_C G (fun i ↦ .bit (f i))) (k : interface_aux_C G (fun i ↦ .bit (g i)))
    (l : interface_aux_C G (fun i ↦ .bit (e i))) :
    interface_aux_C G (fun i ↦ .bit (if f i then g i else e i)) :=
  (h.choose k l).congr fun i ↦ by split <;> rfl

private theorem interface_aux_C.column {X : ∀ i, Fin (n i) → ℤ} {a b : Ω → ℕ}
    (u : interface_aux_C G (fun _ ↦ interface_aux_units)) (c : interface_aux_C G (fun i ↦ .idx (n i)))
    (read : ∀ W : interface_aux_env (Steps n), interface_aux_lift W G Sigma.fst →
      interface_aux_C W (fun i ↦ .idx i.2.val) → interface_aux_C W (fun i ↦ .rat (X i.1 i.2)))
    (ha : interface_aux_C G (fun i ↦ .idx (a i))) (hb : interface_aux_C G (fun i ↦ .idx (b i))) :
    interface_aux_C G (fun i ↦ interface_aux_column (X i) (a i) (b i)) n := by
  have scan : interface_aux_C G (fun i ↦ interface_aux_scan (interface_aux_nz (X i)) (fun _ ↦ 0)
      (fun j ↦ interface_aux_term (a i) (b i+j.val) ((interface_aux_list (X i)).sign j))) n := by
    refine u.scan (d:=fun _ ↦ 0) c (c.count.mono fun i ↦ interface_aux_flags _)
      (by simp [interface_aux_total];exact .const _) (by simp) ?_
    intro W l hj p _
    have z := read W l hj
    have w := u.pull l
    have h := z.nz w
    refine (w.flag (P:=fun i : Steps n ↦ fun j ↦ X i.1 j ≠ 0) (j:=fun i : Steps n ↦ i.2) h
      (fun i ↦ by simp)).pair ((w.nat 0).pair ?_)
    have pos := (w.nat 0).lt p
    have one := (z.leQ w.snd).and (w.snd.leQ z)
    have neg := pos.chooseBit one one.not
    refine w.term (ha.pull l) ((hb.pull l).add hj) (h.congr ?_) ?_
    · intro i
      by_cases e : X i.1 i.2 = 0 <;> simp [interface_aux_list,e]
    · refine (h.and neg).congr ?_
      intro i
      have e : ((decide ((X i.1 i.2 : ℚ) ≤ 1)) && decide (1 ≤ (X i.1 i.2 : ℚ))) =
          decide (X i.1 i.2 = 1) := by
        apply Bool.eq_iff_iff.mpr
        simp only [Bool.and_eq_true,decide_eq_true_eq,← le_antisymm_iff,Int.cast_eq_one]
      rw [e]
      by_cases hz : X i.1 i.2 = 0
      · simp [hz,interface_aux_list]
      by_cases ho : X i.1 i.2 = 1 <;>
        by_cases hp : ∃ k < i.2, X i.1 k ≠ 0 <;> simp [interface_aux_first,interface_aux_list,hz,interface_aux_unit,ho,hp]
  exact scan.snd.snd

variable {S : ∀ i, TUBlocks (n i)}

private def interface_aux_allFree {p : ℕ} (T : TUBlocks p) (j : Fin p) (k : ℕ) : Bool :=
  decide (∀ l : Fin T.t, l.val < k → j ∉ T.part l)

private theorem interface_aux_freeStep {p : ℕ} (T : TUBlocks p) (j : Fin p) (k : Fin T.t) :
    (interface_aux_allFree T j k.val && !(decide (j ∈ T.part k))) = interface_aux_allFree T j (k.val+1) := by
  apply Bool.eq_iff_iff.mpr
  simp only [interface_aux_allFree,Bool.and_eq_true,Bool.not_eq_true',decide_eq_false_iff_not,decide_eq_true_eq]
  constructor
  · rintro ⟨h,e⟩ l hl
    by_cases z : l = k
    · exact z.symm ▸ e
    exact h l (by omega)
  · exact fun h ↦ ⟨fun l e ↦ h l (by omega),h k (by omega)⟩

private theorem interface_aux_C.isEdge {j : ∀ i, Fin (n i)}
    (u : interface_aux_C G (fun _ ↦ interface_aux_units)) (h : interface_aux_C G (fun i ↦ (S i).input))
    (hj : interface_aux_C G (fun i ↦ .idx (j i).val)) :
    interface_aux_C G (fun i ↦ .bit (interface_aux_allFree (S i) (j i) (S i).t)) (fun i ↦ (S i).t) := by
  have t := h.snd.snd.snd
  refine t.len.loop (a:=fun i k ↦ .bit (interface_aux_allFree (S i) (j i) k)) (d:=fun _ ↦ 0)
    ((u.bit true).congr (fun i ↦ by simp [interface_aux_allFree])) (.const 1) (fun _ ↦ Nat.zero_le _)
    (by simp) ?_
  intro W l k old
  have part := ((t.pull l).get (j:=fun i : Steps (fun i ↦ (S i).t) ↦ i.2) k).fst
  exact (old.and (part.get (j:=fun i : Steps (fun i ↦ (S i).t) ↦ j i.1) (hj.pull l)).not).congr fun i ↦
    congrArg Value.bit (interface_aux_freeStep _ _ i.2)

private def interface_aux_work {p : ℕ} (T : TUBlocks p) :=
  p * (1 + T.m + T.v) + T.t * (1 + p + T.v)

private def interface_aux_extra {p : ℕ} (T : TUBlocks p) (a b : ℕ) (term : Bool) :=
  interface_aux_scan (interface_aux_flag T.EdgeColumn) (fun _ ↦ 0) (fun j ↦
    let i := a + (T.t + interface_aux_pre (interface_aux_flag T.EdgeColumn) j.val)
    if T.EdgeColumn j then
      if term then interface_aux_column (T.P.col j) i b else interface_aux_one (interface_aux_pair i (b+j.val))
    else interface_aux_none)

private theorem interface_aux_C.extra {a b : Ω → ℕ} (u : interface_aux_C G (fun _ ↦ interface_aux_units))
    (h : interface_aux_C G (fun i ↦ (S i).input))
    (ha : interface_aux_C G (fun i ↦ .idx (a i))) (hb : interface_aux_C G (fun i ↦ .idx (b i))) (term : Bool) :
    interface_aux_C G (fun i ↦ interface_aux_extra (S i) (a i) (b i) term) (fun i ↦ interface_aux_work (S i)) := by
  have c := h.fst
  have t := h.snd.snd.snd.len
  have P := h.snd.snd.fst
  unfold interface_aux_extra
  refine u.scan (d:=fun i ↦ (S i.1).t + (S i.1).v) c (c.count.mono fun i ↦ interface_aux_flags _)
    (by simp [interface_aux_total]; exact .const _) ?_ ?_
  · intro i
    simp [interface_aux_work]
    nlinarith
  intro W l j prev _
  let d := fun i : Steps n ↦ (S i.1).t + (S i.1).v
  have w := u.pull l
  have mask := (w.isEdge (S:=fun i : Steps n ↦ S i.1) (j:=fun i : Steps n ↦ i.2) (h.pull l) j).cost
    (t:=d) fun i ↦ Nat.le_add_right _ _
  have eq (i : Steps n) : interface_aux_allFree (S i.1) i.2 (S i.1).t = true ↔ (S i.1).EdgeColumn i.2 := by
    simp [interface_aux_allFree,TUBlocks.EdgeColumn]
  refine (w.flag (P:=fun i : Steps n ↦ (S i.1).EdgeColumn) (j:=fun i : Steps n ↦ i.2) mask eq).pair
    (((w.nat 0).free d).pair ?_)
  have idx := (ha.pull l).add ((t.pull l).add prev)
  have col := hb.pull l
  cases term
  · have first := w.fst.pair (idx.pair (col.add j))
    exact (mask.choose (first.free d) (w.empty.free d)).congr fun i ↦ by
      simp only [eq,ite_false,Bool.false_eq_true,interface_aux_one,interface_aux_pair]
  · have second := w.column (X:=fun i : Steps n ↦ (S i.1).P.col i.2) (P.len.pull l)
      (fun _ k hj ↦ (((P.pull l).pull k).get (j:=fun i : Steps (fun i : Steps n ↦ (S i.1).v) ↦ i.2) hj).get
        (j:=fun i : Steps (fun i : Steps n ↦ (S i.1).v) ↦ i.1.2) (j.pull k)) idx col
    exact (mask.choose (second.cost fun i ↦ Nat.le_add_left _ _) (w.empty.free d)).congr
      fun i ↦ by simp only [eq,ite_true]

private def interface_aux_blocks {p : ℕ} (T : TUBlocks p) (a b : ℕ) (term : Bool) :=
  interface_aux_both (if term then interface_aux_signs T a b else interface_aux_members T a b)
    (interface_aux_roll (fun j : Fin p ↦
      let i := a + (T.t + interface_aux_pre (interface_aux_flag T.EdgeColumn) j.val)
      if T.EdgeColumn j then
        if term then interface_aux_column (T.P.col j) i b else interface_aux_one (interface_aux_pair i (b+j.val))
      else interface_aux_none) p)

private theorem interface_aux_C.blocks {a b : Ω → ℕ} (u : interface_aux_C G (fun _ ↦ interface_aux_units))
    (h : interface_aux_C G (fun i ↦ (S i).input))
    (ha : interface_aux_C G (fun i ↦ .idx (a i))) (hb : interface_aux_C G (fun i ↦ .idx (b i))) (term : Bool) :
    interface_aux_C G (fun i ↦ interface_aux_blocks (S i) (a i) (b i) term) (fun i ↦ interface_aux_work (S i)) := by
  have t := h.snd.snd.snd
  have extra := (u.extra h ha hb term).snd.snd
  refine u.append ?_ extra
  cases term
  · simp only [Bool.false_eq_true,ite_false,interface_aux_members]
    refine interface_aux_C.cost (s:=fun i ↦ (S i).t * (n i + 1)) (u.grid t.len h.fst ?_)
      (fun i ↦ by unfold interface_aux_work; nlinarith)
    intro Δ W π l j k hj hk
    have row := ((t.pull l).get (j:=j) hj).fst
    exact (u.pull l).emit (row.get (j:=k) hk) (((ha.pull l).add hj).pair ((hb.pull l).add hk))
  · simp only [ite_true,interface_aux_signs]
    refine interface_aux_C.cost (s:=fun i ↦ (S i).t * ((S i).v + 1)) (u.grid t.len h.snd.snd.fst.len ?_)
      (fun i ↦ by unfold interface_aux_work; nlinarith)
    intro Δ W π l j k hj hk
    have row := ((t.pull l).get (j:=j) hj).snd.snd
    have p := row.get (j:=k) hk
    exact (u.pull l).term ((ha.pull l).add hj) ((hb.pull l).add hk) p.fst p.snd

private theorem interface_aux_flagCard {p : ℕ} (T : TUBlocks p) :
    interface_aux_total (interface_aux_flag T.EdgeColumn) = (interface_aux_edges T).card := by
  simp [interface_aux_total,interface_aux_flag,Finset.sum_boole,interface_aux_edges]

private theorem interface_aux_C.blocksCount (u : interface_aux_C G (fun _ ↦ interface_aux_units))
    (h : interface_aux_C G (fun i ↦ (S i).input)) :
    interface_aux_C G (fun i ↦ .idx (interface_aux_seal (S i)).t) (fun i ↦ interface_aux_work (S i)) := by
  have count := (u.extra h (u.nat 0) (u.nat 0) false).fst
  exact ((h.snd.snd.snd.len.free _).add count).congr fun i ↦ by rw [interface_aux_flagCard]; rfl

private theorem interface_aux_edgeOnto {p : ℕ} {T : TUBlocks p} {j : Fin p} (h : T.EdgeColumn j) :
    ∃ k, interface_aux_edge T k = j := by
  change j ∈ Set.range ((interface_aux_edges T).orderEmbOfFin rfl)
  rw [Finset.range_orderEmbOfFin]
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩

private theorem interface_aux_rank {p : ℕ} (T : TUBlocks p) (j : Fin (interface_aux_edges T).card) :
    interface_aux_pre (interface_aux_flag T.EdgeColumn) (interface_aux_edge T j).val = j.val := by
  let f := (interface_aux_edges T).orderEmbOfFin rfl
  have aug (P : Fin p → Prop) (i : Fin p) :
      interface_aux_pre (interface_aux_flag P) i.val = ((Finset.univ.filter P).filter (· < i)).card := by
    classical
    simp only [interface_aux_pre,interface_aux_flag,Finset.sum_boole,Nat.cast_id]
    congr 1
    ext l
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,Fin.lt_def,and_comm]
  rw [aug]
  change ((interface_aux_edges T).filter (· < f j)).card = _
  have eq : (interface_aux_edges T).filter (· < f j) = (Finset.Iio j).map f.toEmbedding := by
    ext k
    rw [Finset.mem_filter,Finset.mem_map]
    constructor
    · rintro ⟨hk,hj⟩
      obtain ⟨l,rfl⟩ := interface_aux_edgeOnto (T:=T) (Finset.mem_filter.mp hk).2
      exact ⟨l,Finset.mem_Iio.mpr (f.lt_iff_lt.mp hj),rfl⟩
    · rintro ⟨l,hl,rfl⟩
      exact ⟨(interface_aux_edges T).orderEmbOfFin_mem _ _,f.lt_iff_lt.mpr (Finset.mem_Iio.mp hl)⟩
  rw [eq,Finset.card_map,Fin.card_Iio]

private theorem interface_aux_recExtra {p : ℕ} (T : TUBlocks p)
    (v : Fin p → ℕ → Value) (A : Fin p → ℕ → Set Value)
    (h : ∀ j k, Records (v j k) (A j k)) :
    Records (interface_aux_roll (fun j ↦ if T.EdgeColumn j then
        v j (interface_aux_pre (interface_aux_flag T.EdgeColumn) j.val) else interface_aux_none) p)
      {x | ∃ j, x ∈ A (interface_aux_edge T j) j.val} := by
  have aux (j : Fin p) : Records (if T.EdgeColumn j then
        v j (interface_aux_pre (interface_aux_flag T.EdgeColumn) j.val) else interface_aux_none)
      {x | T.EdgeColumn j ∧ x ∈ A j (interface_aux_pre (interface_aux_flag T.EdgeColumn) j.val)} := by
    by_cases e : T.EdgeColumn j
    · simp only [e,ite_true,true_and]
      exact h _ _
    · simpa [e,interface_aux_none] using Records.empty
  refine interface_aux_recEq (interface_aux_rollRec aux) ?_
  intro x
  constructor
  · rintro ⟨k,e,hk⟩
    obtain ⟨j,rfl⟩ := interface_aux_edgeOnto e
    rw [interface_aux_rank] at hk
    exact ⟨j,hk⟩
  · rintro ⟨j,hj⟩
    exact ⟨_,interface_aux_isEdge T j,by rw [interface_aux_rank];exact hj⟩

private def interface_aux_partSet {p : ℕ} (T : TUBlocks p) (a b : ℕ) : Set Value :=
  {x | ∃ i j, j ∈ T.part i ∧ x = interface_aux_pair (a+i.val) (b+j.val)}

private def interface_aux_termSet {p : ℕ} (T : TUBlocks p) (a b : ℕ) : Set Value :=
  {x | ∃ i j ε, (T.Λ i).sign j = some ε ∧ x = interface_aux_signed (a+i.val) (b+j.val) ε}

private theorem interface_aux_recParts {p : ℕ} (T : TUBlocks p) (a b : ℕ) :
    Records (interface_aux_blocks T a b false) (interface_aux_partSet (interface_aux_seal T) a b) := by
  have ex := interface_aux_recExtra T
    (fun j k ↦ interface_aux_one (interface_aux_pair (a+(T.t+k)) (b+j.val)))
    (fun j k ↦ {interface_aux_pair (a+(T.t+k)) (b+j.val)}) (fun _ _ ↦ .single _)
  have old : Records (interface_aux_members T a b) (interface_aux_partSet T a b) := by
    refine interface_aux_recEq (interface_aux_vecRec fun i : Fin T.t ↦ interface_aux_vecRec fun j : Fin p ↦
      interface_aux_recIf (decide (j ∈ T.part i)) (interface_aux_pair (a+i.val) (b+j.val))) ?_
    intro x
    simp [interface_aux_partSet]
  refine interface_aux_recEq (old.append ex) ?_
  intro x
  constructor
  · rintro (⟨i,j,h,e⟩ | ⟨i,e⟩)
    · exact ⟨finSumFinEquiv (.inl i),j,by rw [interface_aux_sealPart];exact h,e⟩
    · exact ⟨finSumFinEquiv (.inr i),interface_aux_edge T i,by rw [interface_aux_sealPart];exact Finset.mem_singleton_self _,e⟩
  · rintro ⟨i,j,h,e⟩
    obtain ⟨i,rfl⟩ := finSumFinEquiv.surjective i
    rw [interface_aux_sealPart] at h
    cases i with
    | inl i => exact .inl ⟨i,j,h,e⟩
    | inr i =>
      obtain rfl : j = interface_aux_edge T i := Finset.mem_singleton.mp h
      exact .inr ⟨i,e⟩

private theorem interface_aux_recTerms {p : ℕ} (T : TUBlocks p) (a b : ℕ) :
    Records (interface_aux_blocks T a b true) (interface_aux_termSet (interface_aux_seal T) a b) := by
  have ex := interface_aux_recExtra T
    (fun j k ↦ interface_aux_column (T.P.col j) (a+(T.t+k)) b)
    (fun j k ↦ {x | ∃ l ε, (interface_aux_list (T.P.col j)).sign l = some ε ∧
      x = interface_aux_signed (a+(T.t+k)) (b+l.val) ε})
    (fun j k ↦ interface_aux_rollRec fun l ↦ interface_aux_recTerm _ _ _)
  have old : Records (interface_aux_signs T a b) (interface_aux_termSet T a b) :=
    interface_aux_vecRec fun i ↦ interface_aux_vecRec fun j ↦ interface_aux_recTerm _ _ _
  refine interface_aux_recEq (old.append ex) ?_
  intro x
  constructor
  · rintro (⟨i,j,z,h,e⟩ | ⟨i,j,z,h,e⟩)
    · exact ⟨finSumFinEquiv (.inl i),j,z,by rw [interface_aux_sealList];exact h,e⟩
    · exact ⟨finSumFinEquiv (.inr i),j,z,by rw [interface_aux_sealList];exact h,e⟩
  · rintro ⟨i,j,z,h,e⟩
    obtain ⟨i,rfl⟩ := finSumFinEquiv.surjective i
    rw [interface_aux_sealList] at h
    cases i with
    | inl i => exact .inl ⟨i,j,z,h,e⟩
    | inr i => exact .inr ⟨i,j,z,h,e⟩

private def interface_aux_matSet {p q : ℕ} (M : Matrix (Fin p) (Fin q) ℤ) (a b : ℕ) : Set Value :=
  {x | ∃ j k, M j k ≠ 0 ∧ x = interface_aux_signed (a+j.val) (b+k.val) (M j k)}

private theorem interface_aux_recMat {p q : ℕ} (M : Matrix (Fin p) (Fin q) ℤ) (a b : ℕ) :
    Records (interface_aux_mat M a b) (interface_aux_matSet M a b) := by
  refine interface_aux_recEq (interface_aux_vecRec fun i : Fin p ↦ interface_aux_vecRec fun j : Fin q ↦
    interface_aux_recIf (decide (M i j ≠ 0)) (interface_aux_signed (a+i.val) (b+j.val) (M i j))) ?_
  intro x
  simp [interface_aux_matSet]

private def interface_aux_mapCols {p : ℕ} (f : Fin p → ℕ) (a : ℕ) :=
  interface_aux_vec (fun j ↦ interface_aux_one (interface_aux_pair (a+j.val) (f j)))

private theorem interface_aux_recCols {p : ℕ} (f : Fin p → ℕ) (a : ℕ) :
    Records (interface_aux_mapCols f a) {x | ∃ j, x = interface_aux_pair (a+j.val) (f j)} :=
  interface_aux_vecRec fun _ ↦ Records.single _

private def interface_aux_sel {p : ℕ} (F : EdgeSum p) (r : Bool) (a : Fin F.count → ℕ) (i : Fin F.count) :=
  if F.useKernel i = r then a i else 0

private def interface_aux_outer {p : ℕ} (F : EdgeSum p) (r : Bool) (a b : Fin F.count → ℕ)
    (z : Fin F.count → ℕ → ℕ → Value) :=
  interface_aux_scan (interface_aux_sel F r a) (interface_aux_sel F r b) (fun i ↦ if F.useKernel i = r then
    z i (interface_aux_pre (interface_aux_sel F r a) i.val) (interface_aux_pre (interface_aux_sel F r b) i.val) else interface_aux_none)

private def interface_aux_batch {p : ℕ} (F : EdgeSum p) (r : Bool) (a b : Fin F.count → ℕ)
    (z : Fin F.count → ℕ → ℕ → Value) :=
  interface_aux_roll (fun i : Fin F.count ↦ if F.useKernel i = r then
    z i (interface_aux_pre (interface_aux_sel F r a) i.val) (interface_aux_pre (interface_aux_sel F r b) i.val) else interface_aux_none) F.count

private def interface_aux_restrict {p : ℕ} (F : EdgeSum p) (r : Bool) (a : Fin F.count → ℕ)
    (i : interface_aux_idx F r) := a i.val

private theorem interface_aux_selSum {p : ℕ} (F : EdgeSum p) (r : Bool) (a : Fin F.count → ℕ) :
    interface_aux_total (interface_aux_sel F r a) = interface_aux_total (interface_aux_restrict F r a) := by
  unfold interface_aux_total interface_aux_sel interface_aux_restrict
  rw [← Finset.sum_filter]
  exact Finset.sum_subtype _ (fun i ↦ by simp) a

private theorem interface_aux_selPre {p : ℕ} (F : EdgeSum p) (r : Bool) (a : Fin F.count → ℕ)
    (i : interface_aux_idx F r) : interface_aux_pre (interface_aux_sel F r a) i.val.val = interface_aux_off (interface_aux_restrict F r a) i := by
  have h := interface_aux_selSum F r (fun j ↦ if j < i.val then a j else 0)
  simp only [interface_aux_total,interface_aux_restrict,interface_aux_sel] at h
  rw [interface_aux_pre,interface_aux_off,Finset.sum_filter,Finset.sum_filter]
  refine Eq.trans ?_ h
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases e : F.useKernel j = r <;> simp [interface_aux_sel,e]

private theorem interface_aux_recBatch {p : ℕ} (F : EdgeSum p) (r : Bool) (a b : Fin F.count → ℕ)
    (z : Fin F.count → ℕ → ℕ → Value) (A : Fin F.count → ℕ → ℕ → Set Value)
    (h : ∀ j u w, Records (z j u w) (A j u w)) :
    Records (interface_aux_batch F r a b z) {x | ∃ i : interface_aux_idx F r,
      x ∈ A i.val (interface_aux_off (interface_aux_restrict F r a) i) (interface_aux_off (interface_aux_restrict F r b) i)} := by
  let u := fun i : Fin F.count ↦ interface_aux_pre (interface_aux_sel F r a) i.val
  let w := fun i : Fin F.count ↦ interface_aux_pre (interface_aux_sel F r b) i.val
  have aux (j : Fin F.count) : Records (if F.useKernel j = r then z j (u j) (w j) else interface_aux_none)
      {x | F.useKernel j = r ∧ x ∈ A j (u j) (w j)} := by
    by_cases e : F.useKernel j = r
    · simp only [e,ite_true,true_and]
      exact h _ _ _
    · simpa [e,interface_aux_none] using Records.empty
  refine interface_aux_recEq (interface_aux_rollRec aux) ?_
  intro x
  constructor
  · rintro ⟨j,e,k⟩
    refine ⟨⟨j,e⟩,?_⟩
    rw [← interface_aux_selPre,← interface_aux_selPre]
    exact k
  · rintro ⟨j,k⟩
    rw [← interface_aux_selPre,← interface_aux_selPre] at k
    exact ⟨_,j.property,k⟩

private theorem interface_aux_recDiag {p : ℕ} (F : EdgeSum p) (r : Bool) (m : Fin F.count → ℕ)
    (M : ∀ i, Matrix (Fin (m i)) (Fin (F.size i)) ℤ) :
    Records (interface_aux_batch F r m F.size (fun i ↦ interface_aux_mat (M i)))
      (matrixRecords (interface_aux_diag (u:=interface_aux_restrict F r m) (w:=interface_aux_cols F r) (fun i ↦ M i.val))) := by
  let u := interface_aux_restrict F r m
  let w := interface_aux_cols F r
  let D : ∀ i, Matrix (Fin (u i)) (Fin (w i)) ℤ := fun i ↦ M i.val
  refine interface_aux_recEq (interface_aux_recBatch F r m F.size _ _ (fun i ↦ interface_aux_recMat (M i))) ?_
  intro x
  constructor
  · rintro ⟨i,j,k,h,e⟩
    refine ⟨interface_aux_emb u i j,interface_aux_emb w i k,?_,?_⟩
    · erw [interface_aux_entry D i j k];exact h
    · erw [interface_aux_entry D i j k];exact e
  · rintro ⟨j,k,h,e⟩
    obtain ⟨i,j,rfl⟩ := interface_aux_all u j
    obtain ⟨l,k,rfl⟩ := interface_aux_all w k
    obtain rfl : i = l := by
      by_contra ne
      exact h (interface_aux_zero D ne j k)
    erw [interface_aux_entry D i j k] at h e
    exact ⟨i,j,k,h,e⟩

private def interface_aux_rows {p : ℕ} (F : EdgeSum p) (i : Fin F.count) := (F.system i).m

private def interface_aux_vertices {p : ℕ} (F : EdgeSum p) (i : Fin F.count) := (F.system i).v

private def interface_aux_num {p : ℕ} (F : EdgeSum p) (i : Fin F.count) := (interface_aux_seal (F.system i)).t

private def interface_aux_out {p : ℕ} (F : EdgeSum p) (r : Bool) :=
  let S := interface_aux_join F r
  let c := interface_aux_batch F r F.size F.size
    (fun i a _ ↦ interface_aux_mapCols (fun j ↦ (F.coord ⟨i,j⟩).val) a)
  let m := interface_aux_batch F r (interface_aux_rows F) F.size (fun i ↦ interface_aux_mat (F.system i).M)
  let v := interface_aux_batch F r (interface_aux_vertices F) F.size (fun i ↦ interface_aux_mat (F.system i).P)
  let t := interface_aux_batch F r (interface_aux_num F) F.size (fun i a b ↦ interface_aux_blocks (F.system i) a b false)
  let l := interface_aux_batch F r (interface_aux_num F) (interface_aux_vertices F) (fun i a b ↦ interface_aux_blocks (F.system i) a b true)
  Value.pair (.pair (.idx (interface_aux_total (interface_aux_cols F r))) (.pair (.idx S.m) (.pair (.idx S.v) (.idx S.t))))
    (.pair c (.pair m (.pair v (.pair t l))))

private theorem interface_aux_correct {p : ℕ} (F : EdgeSum p) (r : Bool) :
    SystemOutput (interface_aux_join F r) (interface_aux_coord F r) (interface_aux_out F r) := by
  let w := interface_aux_cols F r
  let S := interface_aux_family F r
  let t := fun i ↦ (S i).t
  let v := fun i ↦ (S i).v
  refine ⟨_,_,_,_,_,rfl,?_,interface_aux_recDiag F r (interface_aux_rows F) (fun i ↦ (F.system i).M),
    interface_aux_recDiag F r (interface_aux_vertices F) (fun i ↦ (F.system i).P),?_,?_⟩
  · refine interface_aux_recEq (interface_aux_recBatch F r F.size F.size _ _
      (fun i a _ ↦ interface_aux_recCols (fun j ↦ (F.coord ⟨i,j⟩).val) a)) ?_
    intro x
    constructor
    · rintro ⟨i,j,e⟩
      exact ⟨interface_aux_emb w i j,by dsimp only; erw [interface_aux_coordinate F r i j];exact e.symm⟩
    · rintro ⟨k,rfl⟩
      obtain ⟨i,j,rfl⟩ := interface_aux_all w k
      refine ⟨i,j,?_⟩
      dsimp only
      erw [interface_aux_coordinate F r i j];rfl
  · refine interface_aux_recEq (interface_aux_recBatch F r (interface_aux_num F) F.size _ _
      (fun i ↦ interface_aux_recParts (F.system i))) ?_
    intro x
    unfold interface_aux_join
    constructor
    · rintro ⟨i,j,k,h,e⟩
      exact ⟨interface_aux_emb t i j,interface_aux_emb w i k,by erw [interface_aux_parts S i j]; exact Finset.mem_map.mpr ⟨_,h,rfl⟩,e⟩
    · rintro ⟨j,k,h,e⟩
      obtain ⟨i,j,rfl⟩ := interface_aux_all t j
      rw [interface_aux_parts] at h
      obtain ⟨l,hl,rfl⟩ := Finset.mem_map.mp h
      exact ⟨i,j,l,hl,e⟩
  · refine interface_aux_recEq (interface_aux_recBatch F r (interface_aux_num F) (interface_aux_vertices F) _ _
      (fun i ↦ interface_aux_recTerms (F.system i))) ?_
    intro x
    unfold interface_aux_join
    constructor
    · rintro ⟨i,j,k,z,h,e⟩
      refine ⟨interface_aux_emb t i j,interface_aux_emb v i k,z,?_,e⟩
      erw [interface_aux_lists S i j]
      exact ((interface_aux_emb v i).injective.extend_apply ((S i).Λ j).sign (fun _ ↦ none) k).trans h
    · rintro ⟨j,k,z,h,e⟩
      obtain ⟨i,j,rfl⟩ := interface_aux_all t j
      rw [interface_aux_lists] at h
      obtain ⟨l,rfl,hl⟩ := interface_aux_hit _ _ h
      exact ⟨i,j,l,z,hl,e⟩

private theorem interface_aux_limits {p : ℕ} (F : EdgeSum p) (i : Fin F.count) :
    let k := interface_aux_work (F.system i)
    F.size i ≤ k ∧ interface_aux_rows F i ≤ k ∧ interface_aux_vertices F i ≤ k ∧ interface_aux_num F i ≤ k ∧
      (F.system i).t ≤ k ∧ 1 ≤ k := by
  have e := F.nonempty i
  have h := interface_aux_flags (F.system i).EdgeColumn
  rw [interface_aux_flagCard] at h
  dsimp only [interface_aux_num,interface_aux_seal,interface_aux_rows,interface_aux_vertices,interface_aux_work]
  refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> nlinarith

private theorem interface_aux_count {p : ℕ} (F : EdgeSum p) : F.count ≤ inputSize F := by
  simpa [inputSize,interface_aux_work] using Finset.sum_le_sum (s:=Finset.univ)
    (fun i _ ↦ (interface_aux_limits F i).2.2.2.2.2)

private theorem interface_aux_selBound {p : ℕ} {F : EdgeSum p} {a : Fin F.count → ℕ} (r : Bool)
    (h : ∀ i, a i ≤ interface_aux_work (F.system i)) : interface_aux_total (interface_aux_sel F r a) ≤ inputSize F := by
  refine Finset.sum_le_sum fun i _ ↦ ?_
  unfold interface_aux_sel
  split
  · exact h i
  · exact Nat.zero_le _

private abbrev interface_aux_inst := Σ p, EdgeSum p

private abbrev interface_aux_factors := Steps (fun i : interface_aux_inst ↦ i.2.count)

private abbrev interface_aux_systemAt (i : interface_aux_factors) := i.1.2.system i.2

private abbrev interface_aux_places (i : interface_aux_factors) :=
  Value.vec (i.1.2.size i.2) (fun j ↦ .idx (i.1.2.coord ⟨i.2,j⟩).val)

private abbrev interface_aux_size (i : interface_aux_inst) := inputSize i.2

private abbrev interface_aux_cost (i : interface_aux_factors) := interface_aux_work (interface_aux_systemAt i)

private theorem interface_aux_C.outer {G : interface_aux_env interface_aux_inst}
    (u : interface_aux_C G (fun _ ↦ interface_aux_units)) (h : interface_aux_C G (fun i ↦ i.2.output))
    (time : Time G.N interface_aux_size) (r : Bool)
    (a b : ∀ i : interface_aux_inst, Fin i.2.count → ℕ)
    (z : ∀ i : interface_aux_inst, Fin i.2.count → ℕ → ℕ → Value)
    (ha : ∀ i j, a i j ≤ interface_aux_work (i.2.system j))
    (hb : ∀ i j, b i j ≤ interface_aux_work (i.2.system j))
    (body : ∀ (W : interface_aux_env interface_aux_factors) (x y : interface_aux_factors → ℕ),
      interface_aux_C W (fun _ ↦ interface_aux_units) → interface_aux_C W (fun i ↦ (interface_aux_systemAt i).input) →
      interface_aux_C W interface_aux_places → interface_aux_C W (fun i ↦ .idx (x i)) → interface_aux_C W (fun i ↦ .idx (y i)) →
      interface_aux_C W (fun i ↦ interface_aux_packVal (a i.1 i.2) (b i.1 i.2) (z i.1 i.2 (x i) (y i))) interface_aux_cost) :
    interface_aux_C G (fun i ↦ interface_aux_packVal (interface_aux_total (interface_aux_restrict i.2 r (a i)))
      (interface_aux_total (interface_aux_restrict i.2 r (b i))) (interface_aux_batch i.2 r (a i) (b i) (z i))) interface_aux_size := by
  have out : interface_aux_C G (fun i ↦ interface_aux_outer i.2 r (a i) (b i) (z i)) (fun i ↦ 2 * interface_aux_size i) := by
    unfold interface_aux_outer
    refine u.scan (d:=interface_aux_cost) h.len (time.mono fun i ↦ interface_aux_selBound r (ha i))
      (time.mono fun i ↦ interface_aux_selBound r (hb i)) ?_ ?_
    · intro i
      rw [Finset.sum_add_distrib]
      have eq : ∑ j : Fin i.2.count, interface_aux_cost ⟨i,j⟩ = interface_aux_size i := rfl
      rw [eq]
      have : i.2.count ≤ interface_aux_size i := interface_aux_count _
      simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul,mul_one]
      omega
    intro W l j x y
    have row := (h.pull l).get (j:=fun i : interface_aux_factors ↦ i.2) j
    have w := u.pull l
    have res := body W _ _ w row.snd.snd row.fst x y
    have empty := (w.nat 0).pair ((w.nat 0).pair w.empty)
    have test : interface_aux_C W (fun i ↦ .bit (decide (i.1.2.useKernel i.2 = r))) := by
      cases r
      · exact row.snd.fst.not.congr fun i ↦ by cases e : i.1.2.useKernel i.2 <;> rfl
      · exact row.snd.fst.congr fun i ↦ by cases e : i.1.2.useKernel i.2 <;> rfl
    refine ((test.free interface_aux_cost).choose res (empty.free interface_aux_cost)).congr ?_
    intro i
    by_cases e : i.1.2.useKernel i.2 = r <;> simp [interface_aux_sel,e,interface_aux_packVal]
  refine (out.major 2 (fun i ↦ by omega)).congr ?_
  intro i
  rw [interface_aux_outer,interface_aux_scan,interface_aux_selSum,interface_aux_selSum]
  rfl

private theorem interface_aux_C.out {G : interface_aux_env interface_aux_inst}
    (u : interface_aux_C G (fun _ ↦ interface_aux_units)) (h : interface_aux_C G (fun i ↦ i.2.output))
    (time : Time G.N interface_aux_size) (r : Bool) :
    interface_aux_C G (fun i ↦ interface_aux_out i.2 r) interface_aux_size := by
  let n := fun i : interface_aux_inst ↦ i.2.size
  let m := fun i : interface_aux_inst ↦ interface_aux_rows i.2
  let v := fun i : interface_aux_inst ↦ interface_aux_vertices i.2
  let t := fun i : interface_aux_inst ↦ interface_aux_num i.2
  have cn : ∀ i j, n i j ≤ interface_aux_work (i.2.system j) := fun i j ↦ (interface_aux_limits i.2 j).1
  have cm : ∀ i j, m i j ≤ interface_aux_work (i.2.system j) := fun i j ↦ (interface_aux_limits i.2 j).2.1
  have cv : ∀ i j, v i j ≤ interface_aux_work (i.2.system j) := fun i j ↦ (interface_aux_limits i.2 j).2.2.1
  have ct : ∀ i j, t i j ≤ interface_aux_work (i.2.system j) := fun i j ↦ (interface_aux_limits i.2 j).2.2.2.1
  have cols := u.outer h time r n n (fun i j a _ ↦
    interface_aux_mapCols (fun k ↦ (i.2.coord ⟨j,k⟩).val) a) cn cn (by
      intro W a b w S c x y
      refine (S.fst.free interface_aux_cost).pair ((S.fst.free interface_aux_cost).pair ?_)
      unfold interface_aux_mapCols
      refine interface_aux_C.cost (s:=fun i ↦ i.1.2.size i.2) (w.each S.fst ?_) (fun i ↦ cn i.1 i.2)
      intro V l k
      exact (w.pull l).fst.pair (((x.pull l).add k).pair
        ((c.pull l).get (j:=fun i : Steps (fun i : interface_aux_factors ↦ i.1.2.size i.2) ↦ i.2) k)))
  have rows := u.outer h time r m n (fun i j ↦ interface_aux_mat (i.2.system j).M) cm cn (by
    intro W a b w S c x y
    have M := S.snd.fst
    refine (M.len.free interface_aux_cost).pair ((S.fst.free interface_aux_cost).pair ?_)
    refine (w.mat M S.fst x y).major 2 ?_
    intro i
    have pos := i.1.2.nonempty i.2
    dsimp only [interface_aux_cost,interface_aux_work,interface_aux_systemAt]
    nlinarith)
  have vertices := u.outer h time r v n (fun i j ↦ interface_aux_mat (i.2.system j).P) cv cn (by
    intro W a b w S c x y
    have P := S.snd.snd.fst
    refine (P.len.free interface_aux_cost).pair ((S.fst.free interface_aux_cost).pair ?_)
    refine (w.mat P S.fst x y).major 2 ?_
    intro i
    have pos := i.1.2.nonempty i.2
    dsimp only [interface_aux_cost,interface_aux_work,interface_aux_systemAt]
    nlinarith)
  have parts := u.outer h time r t n (fun i j a b ↦ interface_aux_blocks (i.2.system j) a b false) ct cn (by
    intro W a b w S c x y
    exact (w.blocksCount S).pair ((S.fst.free interface_aux_cost).pair (w.blocks S x y false)))
  have terms := u.outer h time r t v (fun i j a b ↦ interface_aux_blocks (i.2.system j) a b true) ct cv (by
    intro W a b w S c x y
    exact (w.blocksCount S).pair ((S.snd.snd.fst.len.free interface_aux_cost).pair (w.blocks S x y true)))
  exact (cols.fst.pair (rows.fst.pair (vertices.fst.pair parts.fst))).pair
    (cols.snd.snd.pair (rows.snd.snd.pair (vertices.snd.snd.pair
      (parts.snd.snd.pair terms.snd.snd))))

private theorem interface_aux_inputWords : Time interface_aux_size
    (fun i ↦ (start i.2.output).words) := by
  have n : Time interface_aux_size (fun i ↦ i.1) := by
    refine Small.base.mono fun i ↦ ?_
    have e := Fintype.card_congr i.2.coord
    simp only [Fintype.card_sigma,Fintype.card_fin] at e
    rw [← e]
    exact Finset.sum_le_sum fun j _ ↦ (interface_aux_limits i.2 j).1
  have count : Time interface_aux_size (fun i ↦ i.2.count) :=
    Small.base.mono fun i ↦ interface_aux_count _
  have cost : Time (fun i : interface_aux_factors ↦ interface_aux_size i.1) interface_aux_cost :=
    ((show Time interface_aux_size interface_aux_size from Small.base).pull (fun i : interface_aux_factors ↦ i.1)).mono fun i ↦
      Finset.single_le_sum (f:=fun j ↦ interface_aux_work (i.1.2.system j))
        (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i.2)
  have cols := cost.mono (x:=fun i ↦ i.1.2.size i.2) (fun i ↦ (interface_aux_limits i.1.2 i.2).1)
  have m := cost.mono (x:=fun i ↦ (interface_aux_systemAt i).m) (fun i ↦ (interface_aux_limits i.1.2 i.2).2.1)
  have v := cost.mono (x:=fun i ↦ (interface_aux_systemAt i).v) (fun i ↦ (interface_aux_limits i.1.2 i.2).2.2.1)
  have t := cost.mono (x:=fun i ↦ (interface_aux_systemAt i).t) (fun i ↦ (interface_aux_limits i.1.2 i.2).2.2.2.2.1)
  have words : Time (fun i : interface_aux_factors ↦ interface_aux_size i.1) (fun i ↦ (interface_aux_systemAt i).input.words) := by
    refine WordCost.pair (cols.add (.const 1))
      (WordCost.pair (WordCost.vec m (WordCost.vec (cols.pull Sigma.fst) (.const 1)))
        (WordCost.pair (WordCost.vec v (WordCost.vec (cols.pull Sigma.fst) (.const 1)))
          (WordCost.vec t (WordCost.pair (WordCost.vec (cols.pull Sigma.fst) (.const 1))
            (WordCost.pair (.const 1) (WordCost.vec (v.pull Sigma.fst) (.const 3)))))))
  refine WordCost.pair (.const 4)
    (WordCost.vec count (WordCost.pair (WordCost.vec cols ?_) (WordCost.pair (.const 1) words)))
  exact WordCost.index ((n.pull Sigma.fst).pull Sigma.fst)

private def interface_aux_base : interface_aux_env interface_aux_inst :=
  ⟨interface_aux_size,fun i ↦ max 3 (start i.2.output).width,fun i ↦ start i.2.output,
    fun _ ↦ le_max_left _ _,interface_aux_inputWords,fun _ ↦ le_max_right _ _,fun _ ↦ ⟨_,_,rfl⟩⟩

private theorem interface_aux_program : interface_aux_C interface_aux_base
    (fun i ↦ .pair (interface_aux_out i.2 false) (interface_aux_out i.2 true)) interface_aux_size := by
  have inp : interface_aux_C interface_aux_base (fun i ↦ .pair interface_aux_units i.2.output) := interface_aux_arg interface_aux_base
  exact (inp.fst.out inp.snd Small.base false).pair
    (inp.fst.out inp.snd Small.base true)

end

/-- Lemma 3.3 (Interface). Convert an edge-form presentation to independent systems for the
row and kernel parts in strongly polynomial time. The proof uses just the ratio and packing
bounds of Theorem B. The two systems together admit at most K disjoint unbalanced cycles,
and each space has μ at most 2^K. With sparse output records the proof also gives a linear
bound on elementary operations. Word charges and register widths are polynomially bounded. -/
theorem interface :
    ∃ (program : Program) (c d e : ℕ), ∀ {n : ℕ} (R : RationalSpace (Fin n))
      (F : EdgeSum n) (K : ℕ), μ R ≤ 2^K → F.Presents R → F.links.PackingAtMost K →
      StrongRun program d e (Interface.inputSize F) F.output fun out ↦
        (∃ t, Interface.Operations program (start F.output) t out ∧
          t ≤ c * (Interface.inputSize F + 1)) ∧ Interface.Output F R K out := by
  obtain ⟨p,a,c,ht,hp⟩ := interface_aux_program
  obtain ⟨d,hd⟩ := ht.bound
  refine ⟨p,c,d,2,?_⟩
  intro n R F K bound present pack
  let i : interface_aux_inst := ⟨n,F⟩
  obtain ⟨exec,calls,bits,k,ops,le⟩ := hp i
  refine ⟨a i,_,exec,calls,hd i,bits.trans ?_,⟨k,ops,le⟩,
    interface_aux_output present bound pack (interface_aux_out F) (interface_aux_correct F)⟩
  change max 3 (start F.output).width ≤ _
  apply max_le
  · exact le_trans (show 3 ≤ 2 ^ 2 by decide) (Nat.pow_le_pow_left (by omega) _)
  · rw [sq]
    exact le_trans (by omega) (Nat.le_mul_of_pos_right _ (by omega))

end GroupOptimization.DeltaModularIP
end
