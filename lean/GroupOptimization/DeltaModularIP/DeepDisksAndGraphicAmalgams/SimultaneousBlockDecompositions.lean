import GroupOptimization.DeltaModularIP.DeepDisksAndGraphicAmalgams.Definitions

noncomputable section

namespace GroupOptimization.DeltaModularIP.Disk

open Module Function Filter GroupSFM.Machine
open scoped Classical

variable {K U E F I J O R C : Type} [Field K] {n r h : ℕ}

variable {G : Graph U E}

open PlaneWall (Sphere)

section

variable {V : Type} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    {m k : ℕ} {L R A B : Submodule K V}

-- The minimum cut for two lists of demands is expressed directly in
-- terms of the two spans. This also allows intersections of tight cuts.
private def simultaneousBlockDecompositions_aux_lower (f : F → V) (P : Set F) (L R : Submodule K V) (m : ℕ) :=
  ∀ A B : Submodule K V, L ≤ A → R ≤ B → (∀ i ∈ P, f i ∈ A ∨ f i ∈ B) →
    finrank K V + m ≤ finrank K A + finrank K B

private theorem simultaneousBlockDecompositions_aux_add (A : Submodule K V) (v : V) :
    finrank K (A ⊔ Submodule.span K {v} : Submodule K V) ≤ finrank K A + 1 := by
  apply (Submodule.finrank_add_le_finrank_add_finrank _ _).trans
  exact Nat.add_le_add_left ((finrank_span_le_ncard _ (Set.finite_singleton v)).trans
    (by simp)) _

-- Delete a position if the lower bound survives. Otherwise the two
-- uncrossed cuts show that this position can be used in both bases.
private theorem simultaneousBlockDecompositions_aux_expose [Fintype F] (f : F → V) (P : Set F)
    (left : finrank K L ≤ m) (right : finrank K R ≤ m)
    (bound : simultaneousBlockDecompositions_aux_lower f P L R m) :
    ∃ Y ⊆ P, Y.ncard + m = finrank K V ∧
      L ⊔ Submodule.span K (f '' Y) = ⊤ ∧ R ⊔ Submodule.span K (f '' Y) = ⊤ := by
  induction P, P.toFinite using Set.Finite.induction_on generalizing L R m with
  | empty =>
    have pair := bound L R le_rfl le_rfl (by simp)
    have := L.finrank_le
    have := R.finrank_le
    have l : L = ⊤ := Submodule.eq_top_of_finrank_eq (by omega)
    have r : R = ⊤ := Submodule.eq_top_of_finrank_eq (by omega)
    exact ⟨∅,Set.Subset.rfl,by simp; omega,by simp [l],by simp [r]⟩
  | @insert i P fresh _ ih =>
    by_cases can : simultaneousBlockDecompositions_aux_lower f P L R m
    · obtain ⟨Y,sub,h⟩ := ih left right can
      exact ⟨Y,sub.trans (Set.subset_insert _ _),h⟩
    unfold simultaneousBlockDecompositions_aux_lower at can
    push Not at can
    obtain ⟨A,B,la,rb,cover,lt⟩ := can
    let T := Submodule.span K {f i}
    have next : simultaneousBlockDecompositions_aux_lower f P (L ⊔ T) (R ⊔ T) (m+1) := by
      intro C D lc rd both
      have h1 := bound (A ⊓ C) (B ⊔ D) (le_inf la (le_sup_left.trans lc))
        (rb.trans le_sup_left) (by
          rintro j (rfl|hj)
          · exact .inr (Submodule.mem_sup_right
              (rd (Submodule.mem_sup_right (Submodule.mem_span_singleton_self _))))
          rcases cover j hj with h|h
          · rcases both j hj with g|g
            · exact .inl ⟨h,g⟩
            · exact .inr (Submodule.mem_sup_right g)
          · exact .inr (Submodule.mem_sup_left h))
      have h2 := bound (A ⊔ C) (B ⊓ D) (la.trans le_sup_left)
        (le_inf rb (le_sup_left.trans rd)) (by
          rintro j (rfl|hj)
          · exact .inl (Submodule.mem_sup_right
              (lc (Submodule.mem_sup_right (Submodule.mem_span_singleton_self _))))
          rcases cover j hj with h|h
          · exact .inl (Submodule.mem_sup_left h)
          · rcases both j hj with g|g
            · exact .inl (Submodule.mem_sup_right g)
            · exact .inr ⟨h,g⟩)
      have := Submodule.finrank_sup_add_finrank_inf_eq A C
      have := Submodule.finrank_sup_add_finrank_inf_eq B D
      omega
    obtain ⟨Y,sub,sz,hl,hr⟩ := ih
      ((simultaneousBlockDecompositions_aux_add L (f i)).trans (Nat.succ_le_succ left))
      ((simultaneousBlockDecompositions_aux_add R (f i)).trans (Nat.succ_le_succ right)) next
    refine ⟨insert i Y,Set.insert_subset_insert sub,?_,?_,?_⟩
    · rw [Set.ncard_insert_of_notMem (fun h ↦ fresh (sub h))]
      omega
    · rw [Set.image_insert_eq,← Set.singleton_union,Submodule.span_union,← sup_assoc]
      exact hl
    · rw [Set.image_insert_eq,← Set.singleton_union,Submodule.span_union,← sup_assoc]
      exact hr

private theorem simultaneousBlockDecompositions_aux_missing [Fintype F] (f : F → V) (Y : Set F) (A : Submodule K V)
    (sub : L ≤ A) (full : L ⊔ Submodule.span K (f '' Y) = ⊤) :
    finrank K V ≤ finrank K A + (Y \ {i | f i ∈ A}).ncard := by
  let D := Y \ {i | f i ∈ A}
  have cover : L ⊔ Submodule.span K (f '' Y) ≤ A ⊔ Submodule.span K (f '' D) := by
    refine sup_le (sub.trans le_sup_left) (Submodule.span_le.mpr ?_)
    rintro _ ⟨i,hi,rfl⟩
    by_cases h : f i ∈ A
    · exact Submodule.mem_sup_left h
    exact Submodule.mem_sup_right (Submodule.subset_span ⟨i,⟨hi,h⟩,rfl⟩)
  rw [full] at cover
  rw [← finrank_top (R := K) (M := V)]
  refine (Submodule.finrank_mono cover).trans
    ((Submodule.finrank_add_le_finrank_add_finrank _ _).trans (Nat.add_le_add_left ?_ _))
  exact (finrank_span_le_ncard _ (D.toFinite.image f)).trans (Set.ncard_image_le D.toFinite)

private theorem simultaneousBlockDecompositions_aux_converse [Fintype F] (f : F → V) (Y : Set F)
    (sz : Y.ncard + m = finrank K V)
    (hl : L ⊔ Submodule.span K (f '' Y) = ⊤) (hr : R ⊔ Submodule.span K (f '' Y) = ⊤) :
    simultaneousBlockDecompositions_aux_lower f Set.univ L R m := by
  intro A B la rb cover
  have x := simultaneousBlockDecompositions_aux_missing f Y A la hl
  have y := simultaneousBlockDecompositions_aux_missing f Y B rb hr
  have sub : Y \ {i | f i ∈ B} ⊆ Y ∩ {i | f i ∈ A} :=
    fun i hi ↦ ⟨hi.1,(cover i trivial).resolve_right hi.2⟩
  have := Set.ncard_le_ncard sub
  have := Set.ncard_inter_add_ncard_sdiff_eq_ncard Y {i | f i ∈ A}
  omega

private def simultaneousBlockDecompositions_aux_tight (f : F → V) (L R : Submodule K V) (m : ℕ)
    (A B : Submodule K V) :=
  L ≤ A ∧ R ≤ B ∧ (∀ i, f i ∈ A ∨ f i ∈ B) ∧
    finrank K A + finrank K B ≤ finrank K V + m

private theorem simultaneousBlockDecompositions_aux_lattice {f : F → V} {C D : Submodule K V}
    (lo : simultaneousBlockDecompositions_aux_lower f Set.univ L R m)
    (h : simultaneousBlockDecompositions_aux_tight f L R m A B) (g : simultaneousBlockDecompositions_aux_tight f L R m C D) :
    simultaneousBlockDecompositions_aux_tight f L R m (A ⊔ C) (B ⊓ D) ∧ simultaneousBlockDecompositions_aux_tight f L R m (A ⊓ C) (B ⊔ D) := by
  have u := h.1.trans (le_sup_left : A ≤ A ⊔ C)
  have v := le_inf h.2.1 g.2.1
  have x := le_inf h.1 g.1
  have y := h.2.1.trans (le_sup_left : B ≤ B ⊔ D)
  have one (i) : f i ∈ A ⊔ C ∨ f i ∈ B ⊓ D := by
    rcases h.2.2.1 i with l|r
    · exact .inl (Submodule.mem_sup_left l)
    rcases g.2.2.1 i with a|b
    · exact .inl (Submodule.mem_sup_right a)
    exact .inr ⟨r,b⟩
  have two (i) : f i ∈ A ⊓ C ∨ f i ∈ B ⊔ D := by
    rcases h.2.2.1 i with l|r
    · rcases g.2.2.1 i with a|b
      · exact .inl ⟨l,a⟩
      exact .inr (Submodule.mem_sup_right b)
    exact .inr (Submodule.mem_sup_left r)
  have := lo _ _ u v (fun i _ ↦ one i)
  have := lo _ _ x y (fun i _ ↦ two i)
  have := Submodule.finrank_sup_add_finrank_inf_eq A C
  have := Submodule.finrank_sup_add_finrank_inf_eq B D
  have := h.2.2.2
  have := g.2.2.2
  exact ⟨⟨u,v,one,by omega⟩,⟨x,y,two,by omega⟩⟩

end

section

variable [Fintype I] [Fintype F] {m k : ℕ}

private def simultaneousBlockDecompositions_aux_list (A : Matrix I (F ⊕ O) K) (z : Fin m → O) :=
  Submodule.span K (Set.range fun i ↦ A.col (.inr (z i)))

private theorem simultaneousBlockDecompositions_aux_cols (A : Matrix I (F ⊕ O) K) (z : Fin m → O) (Y : Set F) :
    (let cols : Set (F ⊕ O) := Sum.inl '' Y ∪ Sum.inr '' Set.range z
     (A.submatrix id (Subtype.val : cols → F ⊕ O)).rank = Fintype.card I) ↔
    simultaneousBlockDecompositions_aux_list A z ⊔ Submodule.span K ((A.col ∘ Sum.inl) '' Y) = ⊤ := by
  let cols : Set (F ⊕ O) := Sum.inl '' Y ∪ Sum.inr '' Set.range z
  have eq : Set.range (A.submatrix id (Subtype.val : cols → F ⊕ O)).col =
      Set.range (fun i ↦ A.col (.inr (z i))) ∪ ((A.col ∘ Sum.inl) '' Y) := by
    ext x
    constructor
    · rintro ⟨⟨_,⟨i,h,rfl⟩|⟨_,⟨i,rfl⟩,rfl⟩⟩,rfl⟩
      · exact .inr ⟨i,h,rfl⟩
      · exact .inl ⟨i,rfl⟩
    · rintro (⟨i,rfl⟩|⟨i,h,rfl⟩)
      · exact ⟨⟨_,.inr ⟨_,⟨i,rfl⟩,rfl⟩⟩,rfl⟩
      · exact ⟨⟨_,.inl ⟨_,h,rfl⟩⟩,rfl⟩
  dsimp only
  rw [Matrix.rank_eq_finrank_span_cols,eq,Submodule.span_union,← finrank_pi K]
  exact ⟨Submodule.eq_top_of_finrank_eq,fun h ↦
    (congrArg (fun W : Submodule K (I → K) ↦ finrank K W) h).trans (finrank_top _ _)⟩

omit [Fintype I] [Fintype F] in
private theorem simultaneousBlockDecompositions_aux_unit (A : Matrix I (F ⊕ O) K) (ι : I ↪ F)
    (hid : A.submatrix id (Sum.inl ∘ ι) = 1) (i : I) :
    A.col (.inl (ι i)) = Pi.single i 1 := by
  funext j
  have eq := congrArg (fun B : Matrix I I K ↦ B j i) hid
  simpa [Matrix.submatrix_apply,Matrix.one_apply,Pi.single_apply,Matrix.col] using eq

private theorem simultaneousBlockDecompositions_aux_units (W : Submodule K (I → K)) (x : I → K)
    (h : ∀ i, x i ≠ 0 → Pi.single i 1 ∈ W) : x ∈ W := by
  have eq : x = ∑ i, x i • (Pi.single i 1 : I → K) := by
    ext j
    simp [Finset.sum_apply,Pi.single_apply]
  rw [eq]
  apply W.sum_mem
  intro i _
  by_cases hi : x i = 0
  · simp [hi]
  exact W.smul_mem _ (h i hi)

private theorem simultaneousBlockDecompositions_aux_initial [Fintype O] (A : Matrix I (F ⊕ O) K) (ι : I ↪ F)
    (hid : A.submatrix id (Sum.inl ∘ ι) = 1) (D : Batching O) : D.witness A 0 := by
  refine ⟨Set.range ι,fun _ ↦ Fin.elim0,⟨fun p ↦ Fin.elim0 p.2,
    fun p ↦ Fin.elim0 p.2⟩,?_,fun _ i ↦ Fin.elim0 i,fun i ↦ Fin.elim0 i,?_⟩
  · rw [Set.ncard_range_of_injective ι.injective,Nat.card_eq_fintype_card,add_zero]
  intro b
  apply (simultaneousBlockDecompositions_aux_cols _ _ _).mpr
  apply top_unique
  intro x _
  apply simultaneousBlockDecompositions_aux_units
  intro i _
  rw [← simultaneousBlockDecompositions_aux_unit A ι hid i]
  exact Submodule.mem_sup_right (Submodule.subset_span ⟨_,Set.mem_range_self i,rfl⟩)

private theorem simultaneousBlockDecompositions_aux_grow [Fintype O] {A : Matrix I (F ⊕ O) K} {D : Batching O}
    (z : Bool → Fin m → O) (B : Bool × Fin m ↪ Set O)
    (valid : ∀ b i, B (b,i) ∈ D.batches ∧ z b i ∈ B (b,i))
    (flex : ∀ i, B (false,i) ∈ D.flexible)
    (Z : Bool → Set O) (x : Bool → O) (hz : ∀ b, Z b ∈ D.batches \ Set.range B)
    (hx : ∀ b, x b ∈ Z b) (hf : Z false ∈ D.flexible) (inj : Injective Z)
    (bound : simultaneousBlockDecompositions_aux_lower (A.col ∘ Sum.inl) Set.univ
      (simultaneousBlockDecompositions_aux_list A (z false) ⊔ Submodule.span K {A.col (.inr (x false))})
      (simultaneousBlockDecompositions_aux_list A (z true) ⊔ Submodule.span K {A.col (.inr (x true))}) (m+1)) :
    D.witness A (m+1) := by
  let f : Bool → Fin (m+1) → O := fun b ↦ Fin.cons (x b) (z b)
  let g := fun p : Bool × Fin (m+1) ↦
    Fin.cons (α := fun _ : Fin (m+1) ↦ Set O) (Z p.1) (fun i ↦ B (p.1,i)) p.2
  have fresh (b c : Bool) (j : Fin m) : Z b ≠ B (c,j) :=
    fun h ↦ (hz b).2 ⟨_,h.symm⟩
  have gi : Injective g := by
    rintro ⟨b,i⟩ ⟨c,j⟩ eq
    cases i using Fin.cases <;> cases j using Fin.cases <;>
      simp [g,fresh,Ne.symm (fresh _ _ _)] at eq ⊢
    · exact inj eq
    · exact eq
  have add (b) : simultaneousBlockDecompositions_aux_list A (f b) = simultaneousBlockDecompositions_aux_list A (z b) ⊔
      Submodule.span K {A.col (.inr (x b))} := by
    have eq : (fun i ↦ A.col (.inr (f b i))) =
        Fin.cons (α := fun _ : Fin (m+1) ↦ I → K) (A.col (.inr (x b)))
          (fun i ↦ A.col (.inr (z b i))) := by
      funext i
      cases i using Fin.cases <;> simp [f]
    unfold simultaneousBlockDecompositions_aux_list
    rw [eq,Fin.range_cons,← Set.singleton_union,Submodule.span_union,sup_comm]
  have dim (b) : finrank K (simultaneousBlockDecompositions_aux_list A (z b)) ≤ m := by
    exact (finrank_range_le_card _).trans_eq (Fintype.card_fin m)
  obtain ⟨Y,_,sz,left,right⟩ := simultaneousBlockDecompositions_aux_expose _ _
    ((simultaneousBlockDecompositions_aux_add _ _).trans (Nat.succ_le_succ (dim false)))
    ((simultaneousBlockDecompositions_aux_add _ _).trans (Nat.succ_le_succ (dim true))) bound
  rw [finrank_pi] at sz
  refine ⟨Y,f,⟨g,gi⟩,sz,?_,?_,?_⟩
  · intro b i
    cases i using Fin.cases
    · exact ⟨(hz b).1,hx b⟩
    · exact valid b _
  · intro i
    cases i using Fin.cases
    · exact hf
    · exact flex _
  · intro b
    apply (simultaneousBlockDecompositions_aux_cols _ _ _).mpr
    rw [add]
    cases b
    · exact left
    · exact right

end

section

variable {V : Type} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    {L R : Submodule K V} {m k : ℕ} {f : F → V}

private theorem simultaneousBlockDecompositions_aux_separate [Fintype O]
    (lo : simultaneousBlockDecompositions_aux_lower f Set.univ L R m) (left : finrank K L ≤ m) (right : finrank K R ≤ m)
    (g : O → V) (M N : Set O)
    (pair : ∀ x ∈ M, ∀ y ∈ N, ∃ A B, simultaneousBlockDecompositions_aux_tight f L R m A B ∧ g x ∈ A ∧ g y ∈ B) :
    ∃ A B, simultaneousBlockDecompositions_aux_tight f L R m A B ∧ (∀ x ∈ M, g x ∈ A) ∧ (∀ y ∈ N, g y ∈ B) := by
  have one (x) (hx : x ∈ M) :
      ∃ A B, simultaneousBlockDecompositions_aux_tight f L R m A B ∧ g x ∈ A ∧ ∀ y ∈ N, g y ∈ B := by
    induction N, N.toFinite using Set.Finite.induction_on with
    | empty =>
      refine ⟨⊤,R,⟨le_top,le_rfl,fun i ↦ .inl trivial,?_⟩,trivial,by simp⟩
      rw [finrank_top]
      omega
    | @insert y N _ _ ih =>
      obtain ⟨A,B,h,xa,yn⟩ := ih fun u hu v hv ↦ pair u hu v (.inr hv)
      obtain ⟨C,D,t,xc,yd⟩ := pair _ hx y (.inl rfl)
      refine ⟨_,_,(simultaneousBlockDecompositions_aux_lattice lo h t).2,⟨xa,xc⟩,?_⟩
      rintro z (rfl|hz)
      · exact Submodule.mem_sup_right yd
      · exact Submodule.mem_sup_left (yn z hz)
  clear pair
  induction M, M.toFinite using Set.Finite.induction_on with
  | empty =>
    refine ⟨L,⊤,⟨le_rfl,le_top,fun i ↦ .inr trivial,?_⟩,by simp,fun _ _ ↦ trivial⟩
    rw [finrank_top]
    omega
  | @insert x M _ _ ih =>
    obtain ⟨A,B,h,ma,nb⟩ := ih fun u hu ↦ one u (.inr hu)
    obtain ⟨C,D,t,xc,nd⟩ := one x (.inl rfl)
    refine ⟨_,_,(simultaneousBlockDecompositions_aux_lattice lo h t).1,?_,fun y hy ↦ ⟨nb _ hy,nd _ hy⟩⟩
    rintro z (rfl|hz)
    · exact Submodule.mem_sup_right xc
    · exact Submodule.mem_sup_left (ma z hz)

private def simultaneousBlockDecompositions_aux_closed (f : F → V) (L R : Submodule K V) (m : ℕ)
    (g : J → V) (P X : Set J) :=
  ∃ A B, simultaneousBlockDecompositions_aux_tight f L R m A B ∧
    ∀ j ∈ P, (j ∈ X → g j ∈ A) ∧ (j ∉ X → g j ∈ B)

private theorem simultaneousBlockDecompositions_aux_combine (lo : simultaneousBlockDecompositions_aux_lower f Set.univ L R m)
    {g : J → V} {P X Y : Set J}
    (a : simultaneousBlockDecompositions_aux_closed f L R m g P X) (b : simultaneousBlockDecompositions_aux_closed f L R m g P Y) :
    simultaneousBlockDecompositions_aux_closed f L R m g P (X ∪ Y) ∧ simultaneousBlockDecompositions_aux_closed f L R m g P (X ∩ Y) := by
  obtain ⟨A,B,h,hx⟩ := a
  obtain ⟨C,D,t,hy⟩ := b
  obtain ⟨u,i⟩ := simultaneousBlockDecompositions_aux_lattice lo h t
  refine ⟨⟨_,_,u,?_⟩,⟨_,_,i,?_⟩⟩
  · intro j hj
    refine ⟨?_,fun hn ↦ ⟨(hx j hj).2 (fun a ↦ hn (.inl a)),(hy j hj).2 (fun a ↦ hn (.inr a))⟩⟩
    rintro (a|b)
    · exact Submodule.mem_sup_left ((hx j hj).1 a)
    · exact Submodule.mem_sup_right ((hy j hj).1 b)
  · intro j hj
    refine ⟨fun h ↦ ⟨(hx j hj).1 h.1,(hy j hj).1 h.2⟩,?_⟩
    intro hn
    by_cases h : j ∈ X
    · exact Submodule.mem_sup_right ((hy j hj).2 fun k ↦ hn ⟨h,k⟩)
    exact Submodule.mem_sup_left ((hx j hj).2 h)

private theorem simultaneousBlockDecompositions_aux_iunion [Finite J] {Q : Set J → Prop}
    (empty : Q ∅) (un : ∀ X Y, Q X → Q Y → Q (X ∪ Y))
    (D : Set (Set J)) (all : ∀ X ∈ D, Q X) : Q (⋃₀ D) := by
  induction D, D.toFinite using Set.Finite.induction_on with
  | empty => simpa
  | @insert X D _ _ ih =>
    rw [Set.sUnion_insert]
    exact un _ _ (all X (.inl rfl)) (ih fun Y h ↦ all Y (.inr h))

-- Distinct flexible batches receive distinct labels. Positions reached
-- from several batches belong to the residual block.
private theorem simultaneousBlockDecompositions_aux_labels [Finite J] {Q : Set J → Prop} (empty : Q ∅)
    (join : ∀ X Y, Q X → Q Y → Q (X ∪ Y) ∧ Q (X ∩ Y))
    (D : Set O) (T : O → Set J) (good : ∀ i ∈ D, Q (T i)) :
    ∃ tag : J → Option O,
      (∀ j i, tag j = some i → i ∈ D) ∧
      (∀ j i, i ∈ D → j ∈ T i → (∀ k ∈ D, j ∈ T k → k = i) → tag j = some i) ∧
      (∀ j, (∀ i ∈ D, j ∉ T i) → tag j = none) ∧
      ∀ S : Set (Option O), none ∉ S → ∃ X Y, Q X ∧ Q Y ∧ tag ⁻¹' S = X \ Y := by
  let H := fun j i ↦ i ∈ D ∧ j ∈ T i
  let tag := fun j ↦ if h : ∃! i, H j i then some h.choose else none
  have spec (j i) : tag j = some i ↔ H j i ∧ ∀ k, H j k → k = i := by
    dsimp [tag]
    split
    next h =>
      simp only [Option.some.injEq]
      constructor
      · rintro rfl
        exact h.choose_spec
      · intro hi
        exact hi.2 _ h.choose_spec.1
    next h => exact iff_of_false (by simp) (fun hi ↦ h ⟨i,hi⟩)
  refine ⟨tag,fun j i h ↦ ((spec j i).mp h).1.1,
    fun j i hi hj uniq ↦ (spec _ _).mpr ⟨⟨hi,hj⟩,fun k hk ↦ uniq k hk.1 hk.2⟩,?_,?_⟩
  · intro j no
    cases h : tag j with
    | none => rfl
    | some i => exact (no _ ((spec _ _).mp h).1.1 ((spec _ _).mp h).1.2).elim
  intro S hn
  let A := {X | ∃ i ∈ D, some i ∈ S ∧ X = T i}
  let B := {X | ∃ i ∈ D, ∃ k ∈ D, k ≠ i ∧ X = T i ∩ T k}
  have union := simultaneousBlockDecompositions_aux_iunion empty (fun X Y a b ↦ (join X Y a b).1)
  refine ⟨⋃₀ A,⋃₀ B,union _ ?_,union _ ?_,?_⟩
  · rintro _ ⟨i,hi,_,rfl⟩
    exact good _ hi
  · rintro _ ⟨i,hi,k,hk,_,rfl⟩
    exact (join _ _ (good _ hi) (good _ hk)).2
  ext j
  constructor
  · intro hj
    change tag j ∈ S at hj
    cases h : tag j with
    | none => exact (hn (h ▸ hj)).elim
    | some i =>
      obtain ⟨⟨di,ti⟩,unique⟩ := (spec _ _).mp h
      refine ⟨⟨_,⟨i,di,h ▸ hj,rfl⟩,ti⟩,?_⟩
      rintro ⟨_,⟨u,du,v,dv,ne,rfl⟩,hu,hv⟩
      exact ne ((unique v ⟨dv,hv⟩).trans (unique u ⟨du,hu⟩).symm)
  · rintro ⟨⟨_,⟨i,hi,hs,rfl⟩,ti⟩,no⟩
    have eq : tag j = some i := by
      refine (spec _ _).mpr ⟨⟨hi,ti⟩,?_⟩
      rintro k ⟨hk,tk⟩
      exact by_contra fun ne ↦ no ⟨_,⟨i,hi,k,hk,ne,rfl⟩,ti,tk⟩
    exact Set.mem_preimage.mpr (eq.symm ▸ hs)

end

section

variable {m q k : ℕ}

private def simultaneousBlockDecompositions_aux_mask (a : I → R) (S : Set R) : (I → K) →ₗ[K] (I → K) where
  toFun x i := if a i ∈ S then x i else 0
  map_add' x y := by funext i; by_cases h : a i ∈ S <;> simp [h]
  map_smul' c x := by funext i; by_cases h : a i ∈ S <;> simp [h]

private theorem simultaneousBlockDecompositions_aux_entry (a : I → R) (S : Set R) (x : I → K) (i : I) :
    simultaneousBlockDecompositions_aux_mask a S x i = if a i ∈ S then x i else 0 := rfl

private def simultaneousBlockDecompositions_aux_cost (P : Set J) (M : J → I → K) (q : ℕ) :=
  ∃ W : Submodule K (I → K), finrank K W ≤ q ∧ ∀ j ∈ P, M j ∈ W

private def simultaneousBlockDecompositions_aux_low (P : Set J) (M : J → I → K) (a : I → R) (b : J → R) (q : ℕ) :=
  ∀ S : Set R, simultaneousBlockDecompositions_aux_cost {j ∈ P | b j ∉ S} (fun j ↦ simultaneousBlockDecompositions_aux_mask a S (M j)) q

variable [Fintype I] {M : J → I → K} {P : Set J} {p : I → J}

private theorem simultaneousBlockDecompositions_aux_full (units : ∀ i, M (p i) = Pi.single i 1) (act : ∀ i, p i ∈ P)
    (U V : Submodule K (I → K)) (cover : ∀ j ∈ P, M j ∈ U ∨ M j ∈ V) :
    U ⊔ V = ⊤ := by
  apply top_unique
  intro x _
  apply simultaneousBlockDecompositions_aux_units
  intro i _
  rw [← units]
  exact (cover _ (act i)).elim Submodule.mem_sup_left Submodule.mem_sup_right

-- A difference of two tight sets costs at most twice their connectivity.
private theorem simultaneousBlockDecompositions_aux_diff (units : ∀ i, M (p i) = Pi.single i 1) (act : ∀ i, p i ∈ P)
    {f : F → I → K} {L R : Submodule K (I → K)} {X Y : Set J}
    (x : simultaneousBlockDecompositions_aux_closed f L R m M P X) (y : simultaneousBlockDecompositions_aux_closed f L R m M P Y) :
    ∃ U V : Submodule K (I → K), finrank K U + finrank K V ≤ finrank K (I → K) + 2*m ∧
      ∀ j ∈ P, (j ∈ X \ Y → M j ∈ U) ∧ (j ∉ X \ Y → M j ∈ V) := by
  obtain ⟨A,B,h,hx⟩ := x
  obtain ⟨C,D,g,hy⟩ := y
  refine ⟨A ⊓ D,B ⊔ C,?_,?_⟩
  · have full := simultaneousBlockDecompositions_aux_full units act (A ⊔ D) (B ⊓ C) (by
      intro j hj
      by_cases tx : j ∈ X
      · exact .inl (Submodule.mem_sup_left ((hx _ hj).1 tx))
      by_cases ty : j ∈ Y
      · exact .inr ⟨(hx _ hj).2 tx,(hy _ hj).1 ty⟩
      exact .inl (Submodule.mem_sup_right ((hy _ hj).2 ty)))
    have bound := Submodule.finrank_add_le_finrank_add_finrank (A ⊔ D) (B ⊓ C)
    rw [full,finrank_top] at bound
    have := Submodule.finrank_sup_add_finrank_inf_eq A D
    have := Submodule.finrank_sup_add_finrank_inf_eq B C
    have := h.2.2.2
    have := g.2.2.2
    omega
  intro j hj
  refine ⟨fun a ↦ ⟨(hx _ hj).1 a.1,(hy _ hj).2 a.2⟩,?_⟩
  intro hn
  by_cases tx : j ∈ X
  · exact Submodule.mem_sup_right ((hy _ hj).1 (by_contra fun t ↦ hn ⟨tx,t⟩))
  exact Submodule.mem_sup_left ((hx _ hj).2 tx)

private theorem simultaneousBlockDecompositions_aux_off (units : ∀ i, M (p i) = Pi.single i 1) (act : ∀ i, p i ∈ P)
    {f : F → I → K} {L R : Submodule K (I → K)} {tag : J → Option O}
    (cut : ∀ S : Set (Option O), none ∉ S → ∃ X Y,
      simultaneousBlockDecompositions_aux_closed f L R m M P X ∧ simultaneousBlockDecompositions_aux_closed f L R m M P Y ∧ tag ⁻¹' S = X \ Y) :
    simultaneousBlockDecompositions_aux_low P M (tag ∘ p) tag (2*m) := by
  intro S
  obtain ⟨U,V,bound,cover⟩ : ∃ U V : Submodule K (I → K),
      finrank K U + finrank K V ≤ finrank K (I → K) + 2*m ∧
      ∀ j ∈ P, (tag j ∈ S → M j ∈ U) ∧ (tag j ∉ S → M j ∈ V) := by
    by_cases hn : none ∈ S
    · obtain ⟨X,Y,x,y,e⟩ := cut Sᶜ (by simpa)
      obtain ⟨U,V,h,g⟩ := simultaneousBlockDecompositions_aux_diff units act x y
      rw [← e] at g
      exact ⟨V,U,by omega,fun j hj ↦ ⟨fun t ↦ (g _ hj).2 (not_not.mpr t),(g _ hj).1⟩⟩
    obtain ⟨X,Y,x,y,e⟩ := cut S hn
    obtain ⟨U,V,h,g⟩ := simultaneousBlockDecompositions_aux_diff units act x y
    rw [← e] at g
    exact ⟨U,V,h,g⟩
  refine ⟨U ⊓ V,?_,?_⟩
  · have full := simultaneousBlockDecompositions_aux_full units act U V (fun j hj ↦
      (em (tag j ∈ S)).imp (cover _ hj).1 (cover _ hj).2)
    have dims := Submodule.finrank_sup_add_finrank_inf_eq U V
    rw [full,finrank_top] at dims
    omega
  rintro j ⟨hj,hout⟩
  constructor
  · apply simultaneousBlockDecompositions_aux_units
    intro i hi
    rw [← units]
    apply (cover _ (act i)).1
    by_contra h
    exact hi (ite_eq_right (show (tag ∘ p) i ∉ S from h))
  · have rest : M j - simultaneousBlockDecompositions_aux_mask (tag ∘ p) S (M j) ∈ V := by
      apply simultaneousBlockDecompositions_aux_units
      intro i hi
      rw [← units]
      apply (cover _ (act i)).2
      intro h
      exact hi (by simp [simultaneousBlockDecompositions_aux_entry,h])
    simpa using V.sub_mem ((cover _ hj).2 hout) rest

end

-- Maximality prevents an unused flexible batch and a different unused
-- batch from extending the two lists, so a tight cut separates them.
private theorem simultaneousBlockDecompositions_aux_batch [Fintype I] [Fintype F] [Fintype O]
    (A : Matrix I (F ⊕ O) K) (ι : I ↪ F) (hid : A.submatrix id (Sum.inl ∘ ι) = 1)
    (D : Batching O) (k : ℕ) (hw : ∀ m, D.witness A m → m ≤ k) :
    ∃ (P : Set (F ⊕ O)) (tag : F ⊕ O → Option (Set O)),
      simultaneousBlockDecompositions_aux_low P A.col (tag ∘ (Sum.inl ∘ ι)) tag (2*k) ∧
      (∀ f, Sum.inl f ∈ P) ∧
      ∃ X ⊆ D.batches, X.ncard ≤ 2*k ∧
        (∀ j W, tag j = some W → W ∈ D.flexible \ X) ∧
        ∀ W ∈ D.batches \ X, ∀ u ∈ W, Sum.inr u ∈ P ∧
          tag (.inr u) = if W ∈ D.flexible then some W else none := by
  obtain ⟨m,hm,maximal⟩ := Set.exists_max_image {m | D.witness A m} id
    ((Set.finite_Iic k).subset fun n hn ↦ hw n hn) ⟨0,simultaneousBlockDecompositions_aux_initial A ι hid D⟩
  have mk := hw m hm
  obtain ⟨Y,z,B,sz,valid,flex,bases⟩ := hm
  let f := A.col ∘ Sum.inl
  let g := A.col ∘ Sum.inr
  let L := simultaneousBlockDecompositions_aux_list A (z false)
  let R := simultaneousBlockDecompositions_aux_list A (z true)
  have dim (b) : finrank K (simultaneousBlockDecompositions_aux_list A (z b)) ≤ m :=
    (finrank_range_le_card _).trans_eq (Fintype.card_fin m)
  have lo : simultaneousBlockDecompositions_aux_lower f Set.univ L R m :=
    simultaneousBlockDecompositions_aux_converse f Y (by rw [finrank_pi]; exact sz)
      ((simultaneousBlockDecompositions_aux_cols _ _ _).mp (bases false)) ((simultaneousBlockDecompositions_aux_cols _ _ _).mp (bases true))
  let X := Set.range B
  let P : Set (F ⊕ O) := Set.range Sum.inl ∪
    {j | ∃ W ∈ D.batches \ X, ∃ u ∈ W, j = Sum.inr u}
  have pos (i) : Sum.inl i ∈ P := .inl ⟨i,rfl⟩
  let Q := simultaneousBlockDecompositions_aux_closed f L R m A.col P
  have empty : Q ∅ := by
    refine ⟨L,⊤,⟨le_rfl,le_top,fun _ ↦ .inr trivial,?_⟩,fun _ _ ↦ ⟨by simp,fun _ ↦ trivial⟩⟩
    rw [finrank_top,add_comm]
    exact Nat.add_le_add_left (dim false) _
  have one (W) (hW : W ∈ D.flexible \ X) : ∃ T, Q T ∧
      ∀ W' ∈ D.batches \ X, ∀ u ∈ W', Sum.inr u ∈ T ↔ W' = W := by
    let N := {y | ∃ W' ∈ D.batches \ X, W' ≠ W ∧ y ∈ W'}
    have pair (x) (hx : x ∈ W) (y) (hy : y ∈ N) :
        ∃ U V, simultaneousBlockDecompositions_aux_tight f L R m U V ∧ g x ∈ U ∧ g y ∈ V := by
      obtain ⟨W',hw',ne,hy⟩ := hy
      have fail : ¬ simultaneousBlockDecompositions_aux_lower f Set.univ (L ⊔ Submodule.span K {g x})
          (R ⊔ Submodule.span K {g y}) (m+1) := by
        intro bound
        apply Nat.not_succ_le_self m
        apply maximal (m+1)
        apply simultaneousBlockDecompositions_aux_grow z B valid flex (fun b ↦ if b then W' else W)
          (fun b ↦ if b then y else x) _ _ hW.1 _ bound
        · rintro (_|_)
          · exact ⟨D.sub hW.1,hW.2⟩
          · exact hw'
        · rintro (_|_)
          · exact hx
          · exact hy
        · rintro (_|_) (_|_) <;> simp [ne,Ne.symm ne]
      unfold simultaneousBlockDecompositions_aux_lower at fail
      push Not at fail
      obtain ⟨U,V,lu,rv,cover,lt⟩ := fail
      exact ⟨U,V,⟨le_sup_left.trans lu,le_sup_left.trans rv,fun i ↦ cover i trivial,by omega⟩,
        lu (Submodule.mem_sup_right (Submodule.mem_span_singleton_self _)),
        rv (Submodule.mem_sup_right (Submodule.mem_span_singleton_self _))⟩
    obtain ⟨U,V,t,left,right⟩ := simultaneousBlockDecompositions_aux_separate lo (dim false) (dim true) g W N pair
    let T : Set (F ⊕ O) := {j | Sum.elim (fun i ↦ f i ∈ U) (· ∈ W) j}
    have spec (W') (h : W' ∈ D.batches \ X) (u) (hu : u ∈ W') :
        Sum.inr u ∈ T ↔ W' = W := by
      change u ∈ W ↔ W' = W
      exact ⟨fun hu' ↦ by_contra fun ne ↦
        Set.disjoint_left.mp (D.disjoint h.1 (D.sub hW.1) ne) hu hu',fun e ↦ e ▸ hu⟩
    refine ⟨T,⟨_,_,t,?_⟩,spec⟩
    rintro _ (⟨i,rfl⟩|⟨W',h,u,hu,rfl⟩)
    · exact ⟨id,fun hn ↦ (t.2.2.1 i).resolve_left hn⟩
    exact ⟨left u,fun hn ↦ right u ⟨W',h,mt (spec _ h _ hu).mpr hn,hu⟩⟩
  choose! T good spec using one
  obtain ⟨tag,allowed,unique,rest,cut⟩ :=
    simultaneousBlockDecompositions_aux_labels empty (fun _ _ ↦ simultaneousBlockDecompositions_aux_combine lo) (D.flexible \ X) T good
  refine ⟨P,tag,?_,pos,X,?_,?_,allowed,?_⟩
  · intro S
    obtain ⟨W,h,g⟩ := simultaneousBlockDecompositions_aux_off (p := Sum.inl ∘ ι) (simultaneousBlockDecompositions_aux_unit A ι hid)
      (fun i ↦ pos _) cut S
    exact ⟨W,h.trans (Nat.mul_le_mul_left 2 mk),g⟩
  · rintro _ ⟨⟨b,i⟩,rfl⟩
    exact (valid b i).1
  · unfold X
    rw [Set.ncard_range_of_injective B.injective,Nat.card_eq_fintype_card,
      Fintype.card_prod,Fintype.card_bool,Fintype.card_fin]
    exact Nat.mul_le_mul_left 2 mk
  intro W hw u hu
  refine ⟨.inr ⟨_,hw,u,hu,rfl⟩,?_⟩
  split
  next h =>
    exact unique _ W ⟨h,hw.2⟩ ((spec _ ⟨h,hw.2⟩ W hw u hu).mpr rfl)
      fun Z hz ht ↦ ((spec _ hz W hw u hu).mp ht).symm
  next h => exact rest _ fun Z hz ht ↦ h (((spec _ hz W hw u hu).mp ht).symm ▸ hz.1)

section

variable {P : Set J} {M : J → I → K} {a : I → R} {b : J → R} {q : ℕ}

private def simultaneousBlockDecompositions_aux_pivot (M : J → I → K) (a : I → R) (b : J → R) (i : I) (j : J) :=
  fun l k ↦ if b l = a i ∨ a k = b j then 0 else M l k - M l i / M j i * M j k

variable [Fintype I]

-- The pivot label on the row side can be added to any cut, and the
-- column label removed. Elimination then lowers the cut rank by one.
private theorem simultaneousBlockDecompositions_aux_drop (low : simultaneousBlockDecompositions_aux_low P M a b q) (i : I) (j : J) (hj : j ∈ P)
    (ne : a i ≠ b j) (nz : M j i ≠ 0) :
    0 < q ∧ simultaneousBlockDecompositions_aux_low P (simultaneousBlockDecompositions_aux_pivot M a b i j) a b (q-1) := by
  have step (S : Set R) : 0 < q ∧
      simultaneousBlockDecompositions_aux_cost {l ∈ P | b l ∉ S} (fun l ↦ simultaneousBlockDecompositions_aux_mask a S (simultaneousBlockDecompositions_aux_pivot M a b i j l)) (q-1) := by
    let T := insert (a i) (S \ {b j})
    obtain ⟨W,dim,cols⟩ := low T
    have pi : a i ∈ T := Set.mem_insert _ _
    have pj : b j ∉ T := by simp [T,Ne.symm ne]
    have r := cols j ⟨hj,pj⟩
    let V := W ⊓ LinearMap.ker (LinearMap.proj i : (I → K) →ₗ[K] K)
    have lt : V < W := by
      refine ⟨inf_le_left,fun h ↦ nz ?_⟩
      have bad : simultaneousBlockDecompositions_aux_mask a T (M j) i = 0 := (h r).2
      simpa [simultaneousBlockDecompositions_aux_entry,pi] using bad
    have := Submodule.finrank_lt_finrank_of_lt lt
    refine ⟨by omega,V.map (simultaneousBlockDecompositions_aux_mask a S),(Submodule.finrank_map_le _ _).trans (by omega),?_⟩
    rintro l ⟨hl,ho⟩
    by_cases e : b l = a i
    · have zero : simultaneousBlockDecompositions_aux_pivot M a b i j l = 0 := by funext k; simp [simultaneousBlockDecompositions_aux_pivot,e]
      simp [zero]
    have outside : b l ∉ T := by simp [T,e,ho]
    let z := simultaneousBlockDecompositions_aux_mask a T (M l) - (M l i / M j i) • simultaneousBlockDecompositions_aux_mask a T (M j)
    have hz : z ∈ V := by
      refine ⟨W.sub_mem (cols _ ⟨hl,outside⟩) (W.smul_mem _ r),?_⟩
      change z i = 0
      simp [z,simultaneousBlockDecompositions_aux_entry,pi,div_mul_cancel₀ _ nz]
    refine ⟨z,hz,?_⟩
    funext k
    by_cases hk : a k ∈ S
    · by_cases ck : a k = b j
      · simp [simultaneousBlockDecompositions_aux_entry,z,simultaneousBlockDecompositions_aux_pivot,e,ck,pj]
      have kt : a k ∈ T := .inr ⟨hk,ck⟩
      simp [simultaneousBlockDecompositions_aux_entry,hk,z,kt,simultaneousBlockDecompositions_aux_pivot,e,ck]
    simp [simultaneousBlockDecompositions_aux_entry,hk]
  exact ⟨(step ∅).1,fun S ↦ (step S).2⟩

private theorem simultaneousBlockDecompositions_aux_cost_add {M N : J → I → K} {r : ℕ}
    (x : simultaneousBlockDecompositions_aux_cost P M q) (y : simultaneousBlockDecompositions_aux_cost P N r) :
    simultaneousBlockDecompositions_aux_cost P (fun j ↦ M j + N j) (q+r) := by
  obtain ⟨U,h,u⟩ := x
  obtain ⟨V,g,v⟩ := y
  exact ⟨U ⊔ V,(Submodule.finrank_add_le_finrank_add_finrank _ _).trans (Nat.add_le_add h g),
    fun j hj ↦ Submodule.add_mem_sup (u _ hj) (v _ hj)⟩

private theorem simultaneousBlockDecompositions_aux_extend {Q : Set J} {N : J → I → K}
    (c : simultaneousBlockDecompositions_aux_cost Q M q) (L : (I → K) →ₗ[K] (I → K))
    (eq : ∀ j ∈ P, N j = 0 ∨ j ∈ Q ∧ N j = L (M j)) : simultaneousBlockDecompositions_aux_cost P N q := by
  obtain ⟨U,h,u⟩ := c
  refine ⟨U.map L,(Submodule.finrank_map_le _ _).trans h,?_⟩
  intro j hj
  rcases eq j hj with e|⟨t,e⟩
  · simp [e]
  exact ⟨_,u j t,e.symm⟩

end

-- Erase two strips and perform the rank-one elimination on what remains.
-- Each step preserves any pattern already satisfied by the matrix.
private theorem simultaneousBlockDecompositions_aux_pattern [Fintype I] {P : Set J} {M : J → I → K}
    {a : I → R} {b : J → R} {q : ℕ} (low : simultaneousBlockDecompositions_aux_low P M a b q)
    (u : I → C) (v : J → C) (old : ∀ l ∈ P, ∀ k, u k ≠ v l → M l k = 0) :
    ∃ D : J → I → K, simultaneousBlockDecompositions_aux_cost P D (q^2+2*q) ∧
      (∀ l ∈ P, ∀ k, u k ≠ v l → D l k = 0) ∧
      ∀ l ∈ P, ∀ k, a k ≠ b l → D l k = M l k := by
  induction q using Nat.strong_induction_on generalizing M with
  | ind q ih =>
    by_cases pivot : ∃ j ∈ P, ∃ i, a i ≠ b j ∧ M j i ≠ 0
    case neg =>
      push Not at pivot
      exact ⟨0,⟨⊥,by simp,fun _ _ ↦ Submodule.zero_mem _⟩,fun _ _ _ _ ↦ rfl,
        fun l hl k h ↦ (pivot l hl k h).symm⟩
    obtain ⟨j,hj,i,ne,nz⟩ := pivot
    have uv : u i = v j := by_contra fun n ↦ nz (old j hj i n)
    have vanish (l) (hl : l ∈ P) (k) (n : u k ≠ v l) :
        M l i / M j i * M j k = 0 := by
      by_cases h : u i = v l
      · rw [old j hj k (fun e ↦ n (e.trans (uv.symm.trans h))),mul_zero]
      rw [old l hl i h,zero_div,zero_mul]
    obtain ⟨pos,drop⟩ := simultaneousBlockDecompositions_aux_drop low i j hj ne nz
    obtain ⟨D,cost,prior,off⟩ := ih (q-1) (by omega) drop (by
      intro l hl k n
      simp [simultaneousBlockDecompositions_aux_pivot,old l hl k n,vanish l hl k n])
    let X := fun l ↦ if b l = a i then simultaneousBlockDecompositions_aux_mask a {a i}ᶜ (M l) else 0
    let Y := fun l ↦ if b l = a i ∨ b l = b j then 0 else simultaneousBlockDecompositions_aux_mask a {b j} (M l)
    let z := simultaneousBlockDecompositions_aux_mask a {b j}ᶜ (M j)
    let Z := fun l ↦ if b l = a i then 0 else (M l i / M j i) • z
    let T := fun l ↦ if b l = a i then 0 else simultaneousBlockDecompositions_aux_mask a {b j}ᶜ (D l)
    have cx : simultaneousBlockDecompositions_aux_cost P X q := by
      apply simultaneousBlockDecompositions_aux_extend (low {a i}ᶜ) LinearMap.id
      intro l hl
      by_cases e : b l = a i
      · exact .inr ⟨⟨hl,by simp [e]⟩,by simp [X,e]⟩
      exact .inl (by simp [X,e])
    have cy : simultaneousBlockDecompositions_aux_cost P Y q := by
      apply simultaneousBlockDecompositions_aux_extend (low {b j}) LinearMap.id
      intro l hl
      by_cases e : b l = a i ∨ b l = b j
      · exact .inl (ite_eq_left e)
      exact .inr ⟨⟨hl,fun h ↦ e (.inr h)⟩,ite_eq_right e⟩
    have cz : simultaneousBlockDecompositions_aux_cost P Z 1 := by
      refine ⟨Submodule.span K {z},(finrank_span_le_ncard _ (Set.finite_singleton z)).trans
        (by simp),?_⟩
      intro l _
      unfold Z
      split
      · exact Submodule.zero_mem _
      exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
    have ct : simultaneousBlockDecompositions_aux_cost P T ((q-1)^2+2*(q-1)) := by
      apply simultaneousBlockDecompositions_aux_extend cost (simultaneousBlockDecompositions_aux_mask a {b j}ᶜ)
      intro l hl
      by_cases e : b l = a i
      · exact .inl (ite_eq_left e)
      exact .inr ⟨hl,ite_eq_right e⟩
    have total := simultaneousBlockDecompositions_aux_cost_add (simultaneousBlockDecompositions_aux_cost_add (simultaneousBlockDecompositions_aux_cost_add cx cy) cz) ct
    have eq : q + q + 1 + ((q-1)^2 + 2*(q-1)) = q^2+2*q := by
      cases q
      · omega
      simp only [Nat.add_sub_cancel]
      ring
    rw [eq] at total
    refine ⟨_,total,?_,?_⟩
    · intro l hl k n
      by_cases e : b l = a i
      · simp [X,Y,Z,T,e,simultaneousBlockDecompositions_aux_entry,old l hl k n]
      by_cases r : a k = b j
      · simp [X,Y,Z,T,z,e,simultaneousBlockDecompositions_aux_entry,r,old l hl k n,ite_apply]
      simp [X,Y,Z,T,z,e,simultaneousBlockDecompositions_aux_entry,r,vanish l hl k n,prior l hl k n,ite_apply]
    intro l hl k n
    by_cases e : b l = a i
    · simp [X,Y,Z,T,e,simultaneousBlockDecompositions_aux_entry,show a k ≠ a i from e ▸ n]
    by_cases r : a k = b j
    · have ne' : b l ≠ b j := fun h ↦ n (r.trans h.symm)
      simp [X,Y,Z,T,z,e,simultaneousBlockDecompositions_aux_entry,r,ne']
    simp [X,Y,Z,T,z,e,simultaneousBlockDecompositions_aux_entry,r,ite_apply,off l hl k n,simultaneousBlockDecompositions_aux_pivot]

private theorem simultaneousBlockDecompositions_aux_reduce [Fintype I] {P : Set J} {M D : J → I → K}
    {a : I → R} {b : J → R} {q r : ℕ}
    (low : simultaneousBlockDecompositions_aux_low P M a b q) (cost : simultaneousBlockDecompositions_aux_cost P D r) :
    simultaneousBlockDecompositions_aux_low P (fun j ↦ M j - D j) a b (q+r) := by
  intro S
  obtain ⟨U,h,u⟩ := low S
  obtain ⟨V,g,v⟩ := cost
  refine ⟨U ⊔ V.map (simultaneousBlockDecompositions_aux_mask a S),
    (Submodule.finrank_add_le_finrank_add_finrank _ _).trans
      (Nat.add_le_add h ((Submodule.finrank_map_le _ _).trans g)),?_⟩
  intro j hj
  dsimp only
  rw [map_sub]
  exact Submodule.sub_mem _ (Submodule.mem_sup_left (u _ hj))
    (Submodule.mem_sup_right ⟨_,v _ hj.1,rfl⟩)

private theorem simultaneousBlockDecompositions_aux_group [Fintype I] {t k : ℕ} (P : Set J) (M : J → I → K)
    (a : Fin t → I → R) (b : Fin t → J → R) (S : Set (Fin t))
    (low : ∀ l ∈ S, simultaneousBlockDecompositions_aux_low P M (a l) (b l) (2*k)) (n : ℕ) :
    ∃ D : J → I → K, simultaneousBlockDecompositions_aux_cost P D (blockBound k n) ∧
      ∀ l ∈ S, l.val < n → ∀ j ∈ P, ∀ i, a l i ≠ b l j → D j i = M j i := by
  induction n with
  | zero => exact ⟨0,⟨⊥,by simp,fun _ _ ↦ Submodule.zero_mem _⟩,by simp⟩
  | succ n ih =>
    obtain ⟨D,cost,old⟩ := ih
    by_cases hn : ∃ l ∈ S, l.val = n
    case neg =>
      obtain ⟨U,h,u⟩ := cost
      refine ⟨D,⟨U,h.trans (by rw [blockBound]; omega),u⟩,?_⟩
      intro l hl lt
      exact old l hl (lt_of_le_of_ne (Nat.le_of_lt_succ lt) (fun e ↦ hn ⟨l,hl,e⟩))
    obtain ⟨l,hl,e⟩ := hn
    let T := {r ∈ S | r.val < n}
    let u := fun i (r : T) ↦ a r i
    let v := fun j (r : T) ↦ b r j
    have prior (j) (hj : j ∈ P) (i) (h : u i ≠ v j) : (M j - D j) i = 0 := by
      by_contra bad
      apply h
      funext r
      exact by_contra fun ne ↦ bad (sub_eq_zero.mpr (old r r.2.1 r.2.2 j hj i ne).symm)
    obtain ⟨N,small,keep,off⟩ := simultaneousBlockDecompositions_aux_pattern (simultaneousBlockDecompositions_aux_reduce (low l hl) cost) u v prior
    obtain ⟨U,h,g⟩ := simultaneousBlockDecompositions_aux_cost_add cost small
    refine ⟨fun j ↦ D j + N j,⟨U,h.trans ?_,g⟩,?_⟩
    · rw [blockBound]
      nlinarith [Nat.le_mul_self (2*k + blockBound k n)]
    intro r hr lt j hj i ne
    change D j i + N j i = M j i
    by_cases y : r.val = n
    · have : r = l := Fin.ext (y.trans e.symm)
      subst r
      rw [off j hj i ne,Pi.sub_apply,add_sub_cancel]
    have z := lt_of_le_of_ne (Nat.le_of_lt_succ lt) y
    have diff : u i ≠ v j := fun eq ↦ ne (congrFun eq ⟨r,hr,z⟩)
    rw [keep j hj i diff,add_zero,old r hr z j hj i ne]

private theorem simultaneousBlockDecompositions_aux_total [Fintype I] [Fintype C] (g : J → C) (D : C → J → I → K)
    (q : ℕ) (cost : ∀ c, simultaneousBlockDecompositions_aux_cost {j | g j = c} (D c) q) :
    simultaneousBlockDecompositions_aux_cost Set.univ (fun j ↦ D (g j) j) (Fintype.card C * q) := by
  suffices ∀ S : Finset C, simultaneousBlockDecompositions_aux_cost {j | g j ∈ S} (fun j ↦ D (g j) j) (S.card * q) by
    simpa using this Finset.univ
  intro S
  induction S using Finset.induction_on with
  | empty => exact ⟨⊥,by simp,by simp⟩
  | @insert c S hc ih =>
    obtain ⟨U,h,u⟩ := ih
    obtain ⟨V,b,v⟩ := cost c
    rw [Finset.card_insert_of_notMem hc,add_mul,one_mul]
    refine ⟨U ⊔ V,(Submodule.finrank_add_le_finrank_add_finrank _ _).trans
      (Nat.add_le_add h b),?_⟩
    intro j hj
    rcases Finset.mem_insert.mp hj with e|e
    · dsimp only
      rw [e]
      exact Submodule.mem_sup_right (v _ e)
    exact Submodule.mem_sup_left (u _ e)

/-- Lemma 8.5 (Simultaneous block decompositions). Discard at most 2k batches
in each batching and make a single bounded-rank change vanishing on the identity. -/
theorem simultaneousBlockDecompositions [Fintype I] [Fintype F] [Fintype O]
    (A : Matrix I (F ⊕ O) K) (ι : I ↪ F) (hid : A.submatrix id (Sum.inl ∘ ι) = 1)
    (t k : ℕ) (D : Fin t → Batching O) (hw : ∀ i m, (D i).witness A m → m ≤ k) :
    ∃ B : Matrix I (F ⊕ O) K, B.rank ≤ 2^t * blockBound k t ∧
      (∀ i j, B i (.inl (ι j)) = 0) ∧ ∀ i, (D i).blocks (A-B) ι k := by
  choose P tag low pos other using fun l ↦ simultaneousBlockDecompositions_aux_batch A ι hid (D l) k (hw l)
  let p := Sum.inl (β := O) ∘ ι
  let a := fun l ↦ tag l ∘ p
  let g := fun j ↦ {l | j ∈ P l}
  have grouped (S : Set (Fin t)) (l) (hl : l ∈ S) :
      simultaneousBlockDecompositions_aux_low {j | g j = S} A.col (a l) (tag l) (2*k) := by
    intro T
    obtain ⟨W,h,w⟩ := low l T
    refine ⟨W,h,?_⟩
    rintro j ⟨hj,ho⟩
    have e : g j = S := hj
    have h : l ∈ g j := e.symm ▸ hl
    exact w _ ⟨h,ho⟩
  choose N small off using fun S ↦
    simultaneousBlockDecompositions_aux_group {j | g j = S} A.col a tag S (grouped S) t
  obtain ⟨W,dim,cols⟩ := simultaneousBlockDecompositions_aux_total g N _ small
  rw [Fintype.card_set,Fintype.card_fin] at dim
  let B := Matrix.of fun i j ↦ if j ∈ Set.range p then 0 else N (g j) j i
  have fixed (i j) : B i (Sum.inl (ι j)) = 0 := by
    exact ite_eq_left (Set.mem_range_self (f := p) j)
  have zero (l) (j) (hj : j ∈ P l) (i) (ne : a l i ≠ tag l j) :
      (A-B) i j = 0 := by
    rw [Matrix.sub_apply,sub_eq_zero]
    by_cases h : j ∈ Set.range p
    · obtain ⟨y,rfl⟩ := h
      have n : i ≠ y := fun e ↦ ne (congrArg (a l) e)
      change A.col (.inl (ι y)) i = B i (.inl (ι y))
      rw [fixed,simultaneousBlockDecompositions_aux_unit A ι hid,Pi.single_apply,ite_eq_right n]
    change A.col j i = if j ∈ Set.range p then 0 else N (g j) j i
    rw [ite_eq_right h]
    exact (off (g j) l hj l.isLt j rfl i ne).symm
  refine ⟨B,?_,fixed,?_⟩
  · rw [Matrix.rank_eq_finrank_span_cols]
    refine (Submodule.finrank_mono (Submodule.span_le.mpr ?_)).trans dim
    rintro _ ⟨j,rfl⟩
    by_cases h : j ∈ Set.range p
    · have : B.col j = 0 := by funext i; exact ite_eq_left h
      rw [this]
      exact W.zero_mem
    have : B.col j = N (g j) j := by funext i; exact ite_eq_right h
    rw [this]
    exact cols _ trivial
  intro l
  obtain ⟨X,hx,sz,good,marks⟩ := other l
  refine ⟨X,hx,sz,tag l ∘ Sum.inl,fun f ↦ good (.inl f),
    fun i f ↦ zero l _ (pos l f) i,?_⟩
  intro W hw u hu i ne
  obtain ⟨hj,e⟩ := marks W hw u hu
  exact zero l _ hj i (fun h ↦ ne (h.trans e))

end GroupOptimization.DeltaModularIP.Disk
end
