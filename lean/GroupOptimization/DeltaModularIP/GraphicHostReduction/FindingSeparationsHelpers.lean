import GroupOptimization.DeltaModularIP.GraphicHostReduction.CommonIndependentBound

noncomputable section

namespace GroupOptimization.DeltaModularIP

open Matrix Module GroupSFM.Machine
open scoped Classical
open GraphicHost

section

variable {h : ℕ} {I : Finset (Fin h)} {p : ℕ} {f g : Finset (Fin h) → ℕ}

/-- For the two contracted ranks, tight splits are closed under union and
intersection. Both rank inequalities are equalities on these splits. -/
private theorem findingSeparations_aux_uncross
    (sf : ∀ A B, f (A ∪ B) + f (A ∩ B) ≤ f A + f B)
    (sg : ∀ A B, g (A ∪ B) + g (A ∩ B) ≤ g A + g B)
    (lb : ∀ A ⊆ I, p ≤ f A + g (I \ A))
    {A B : Finset (Fin h)} (ha : A ⊆ I) (hb : B ⊆ I)
    (ta : f A + g (I \ A) = p) (tb : f B + g (I \ B) = p) :
    f (A ∪ B) + g (I \ (A ∪ B)) = p ∧
      f (A ∪ B) + f (A ∩ B) = f A + f B := by
  have u := lb _ (Finset.union_subset ha hb)
  have i := lb _ (Finset.inter_subset_left.trans ha : A ∩ B ⊆ I)
  have z := sg (I \ A) (I \ B)
  rw [show I \ A ∪ (I \ B) = I \ (A ∩ B) by grind,
      show (I \ A) ∩ (I \ B) = I \ (A ∪ B) by grind] at z
  have w := sf A B
  omega

/-- Recover the common independent set in the matroid intersection min-max
formula. Delete elements as long as the minimum stays fixed. Every surviving
element then switches sides between two tight splits. For any nonempty A of
survivors, choose a maximal tight left side T missing some x in A. Switching
x into T increases the first rank, so x also increases the rank of A − x. -/
private theorem findingSeparations_aux_minmax
    (sf : ∀ A B, f (A ∪ B) + f (A ∩ B) ≤ f A + f B)
    (sg : ∀ A B, g (A ∪ B) + g (A ∩ B) ≤ g A + g B)
    (cf : ∀ A, f A ≤ f ∅ + A.card) (cg : ∀ A, g A ≤ g ∅ + A.card)
    (lb : ∀ A ⊆ I, p ≤ f A + g (I \ A))
    (attain : ∃ T ⊆ I, f T + g (I \ T) = p)
    (drop : ∀ x ∈ I, ∃ D ⊆ I.erase x, f D + g (I.erase x \ D) < p) :
    f I = f ∅ + I.card ∧ g I = g ∅ + I.card ∧ p = f ∅ + g ∅ + I.card := by
  let tight := fun A ↦ A ⊆ I ∧ f A + g (I \ A) = p
  have join {A B} (a : tight A) (b : tight B) :
      tight (A ∪ B) ∧ f (A ∪ B) + f (A ∩ B) = f A + f B := by
    obtain ⟨t,e⟩ := findingSeparations_aux_uncross sf sg lb a.1 b.1 a.2 b.2
    exact ⟨⟨Finset.union_subset a.1 b.1,t⟩,e⟩
  have switch (x) (hx : x ∈ I) :
      ∃ D, x ∉ D ∧ tight D ∧ tight (insert x D) ∧ f D < f (insert x D) := by
    obtain ⟨D,hd,lt⟩ := drop x hx
    have no : x ∉ D := fun h ↦ Finset.notMem_erase _ _ (hd h)
    have sub := hd.trans (Finset.erase_subset _ _)
    have ins := Finset.insert_subset hx sub
    have a := lb D sub
    have b := lb _ ins
    have add (r : Finset (Fin h) → ℕ) (sr : ∀ A B, r (A ∪ B) + r (A ∩ B) ≤ r A + r B)
        (cr : ∀ A, r A ≤ r ∅ + A.card) (A : Finset (Fin h)) (n : x ∉ A) :
        r (insert x A) ≤ r A + 1 := by
      have s := sr {x} A
      rw [Finset.singleton_union,Finset.disjoint_iff_inter_eq_empty.mp
        (Finset.disjoint_singleton_left.mpr n)] at s
      have c := cr {x}
      rw [Finset.card_singleton] at c
      omega
    have u := add f sf cf D no
    have v := add g sg cg (I.erase x \ D) (by simp)
    rw [show insert x (I.erase x \ D) = I \ D by
      ext y
      by_cases e : y = x
      · simp [e,hx,no]
      simp [e]] at v
    rw [show I.erase x \ D = I \ insert x D by
      ext y
      simp only [Finset.mem_sdiff,Finset.mem_erase,Finset.mem_insert]
      tauto] at lt v
    exact ⟨D,no,⟨sub,by omega⟩,⟨ins,by omega⟩,by omega⟩
  have whole : tight I := by
    let U := Finset.univ.filter tight
    obtain ⟨S,hs,t⟩ := attain
    obtain ⟨T,ht,top⟩ := U.exists_max_image Finset.card
      ⟨S,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hs,t⟩⟩
    have tt := (Finset.mem_filter.mp ht).2
    suffices I ⊆ T by rwa [Finset.Subset.antisymm this tt.1]
    intro x hx
    obtain ⟨D,_,_,td,_⟩ := switch x hx
    have e := Finset.eq_of_subset_of_card_le (Finset.subset_union_left : T ⊆ T ∪ insert x D)
      (top _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,(join tt td).1⟩))
    rw [e]
    simp
  have lower (A : Finset (Fin h)) (ha : A ⊆ I) : f ∅ + A.card ≤ f A := by
    induction A using Finset.strongInductionOn with
    | _ A ih =>
      rcases A.eq_empty_or_nonempty with rfl|⟨a,h⟩
      · simp
      let U := Finset.univ.filter fun T ↦ tight T ∧ ¬ A ⊆ T
      obtain ⟨B,no,tb,_⟩ := switch a (ha h)
      obtain ⟨T,ht,top⟩ := U.exists_max_image Finset.card
        ⟨B,Finset.mem_filter.mpr ⟨Finset.mem_univ _,tb,fun s ↦ no (s h)⟩⟩
      obtain ⟨tt,miss⟩ := (Finset.mem_filter.mp ht).2
      obtain ⟨x,hx,nt⟩ := Finset.not_subset.mp miss
      obtain ⟨D,nd,td,ti,gain⟩ := switch x (ha hx)
      have maxT (S) (t : tight S) (sub : T ⊆ S) (m : ¬ A ⊆ S) : T = S :=
        Finset.eq_of_subset_of_card_le sub (top _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,t,m⟩))
      have eq := maxT _ (join tt td).1 Finset.subset_union_left (fun sub ↦ by
        rcases Finset.mem_union.mp (sub hx) with h|h
        · exact nt h
        exact nd h)
      have sub : D ⊆ T := Finset.union_eq_left.mp eq.symm
      obtain ⟨tu,modular⟩ := join tt ti
      rw [show T ∪ insert x D = insert x T by
        ext y
        by_cases e : y = x
        · simp [e]
        simp [e,or_iff_left_of_imp (@sub y)]] at tu modular
      rw [show T ∩ insert x D = D by
        ext y
        by_cases e : y = x
        · simp [e,nt,nd]
        simp [e,and_iff_right_of_imp (@sub y)]] at modular
      have cov : A ⊆ insert x T := by
        by_contra bad
        have e := maxT _ tu (Finset.subset_insert ..) bad
        exact nt (e.symm ▸ Finset.mem_insert_self x T)
      have step := sf T A
      have incl (y) (e : y ≠ x) (hy : y ∈ A) : y ∈ T :=
        (Finset.mem_insert.mp (cov hy)).resolve_left e
      rw [show T ∪ A = insert x T by
        ext y
        by_cases e : y = x
        · simp [e,hx]
        simp [e,or_iff_left_of_imp (incl y e)],
        show T ∩ A = A.erase x by
          ext y
          by_cases e : y = x
          · simp [e,nt]
          simp [e,and_iff_right_of_imp (incl y e)]] at step
      have lo := ih _ (Finset.erase_ssubset hx) ((Finset.erase_subset _ _).trans ha)
      have card := Finset.card_erase_add_one hx
      omega
  have t := whole.2
  rw [Finset.sdiff_self] at t
  have b := lb ∅ (Finset.empty_subset _)
  rw [Finset.sdiff_empty] at b
  have eq := le_antisymm (cf I) (lower I le_rfl)
  have c := cg I
  omega

end

section

open BinaryMatroids findingSeparation_aux_search GroupSFM IP.Greedy

variable {d h k : ℕ} (C : Matrix (Fin d) (Fin h) ℚ)

def findingSeparations_aux_matroid :=
  (exists_column_matroid C Set.univ).exists.choose

theorem findingSeparations_aux_ground : (findingSeparations_aux_matroid C).E = Set.univ :=
  (exists_column_matroid C Set.univ).exists.choose_spec.1

theorem findingSeparations_aux_rank (X : Finset (Fin h)) :
    BinaryMatroids.rank (findingSeparations_aux_matroid C) X = rankOf C X :=
  rank_columns (exists_column_matroid C Set.univ).exists.choose_spec.2
    (by change (X : Set _) ⊆ (findingSeparations_aux_matroid C).E; rw [findingSeparations_aux_ground]; exact Set.subset_univ _)

private theorem findingSeparations_aux_anchor (X : Finset (Fin h))
    (hx : k + 1 ≤ rankOf C X) :
    ∃ L ⊆ X, L.card = k + 1 ∧ LinearIndepOn ℚ C.col (L : Set (Fin h)) := by
  let M := findingSeparations_aux_matroid C
  obtain ⟨I,hI⟩ := M.exists_isBasis (X : Set (Fin h))
    (by rw [show M.E = _ from findingSeparations_aux_ground C]; exact Set.subset_univ _)
  rw [← findingSeparations_aux_rank] at hx
  have hi : k + 1 ≤ I.ncard := hx.trans_eq (congrArg ENat.toNat hI.eRk_eq_encard)
  obtain ⟨J,hj,_,he⟩ := Set.exists_subset_ncard_eq hi
  refine ⟨J.toFinset,by simpa using hj.trans hI.subset,?_,?_⟩
  · rw [← Set.ncard_eq_toFinset_card',he]
  rw [Set.coe_toFinset]
  exact ((exists_column_matroid C Set.univ).exists.choose_spec.2 J
    (hj.trans hI.left_subset_ground)).mp (hI.indep.subset hj)

private theorem findingSeparations_aux_mono {X Y : Finset (Fin h)} (hs : X ⊆ Y) :
    rankOf C X ≤ rankOf C Y :=
  Submodule.finrank_mono (Submodule.span_mono (Set.image_mono (Finset.coe_subset.mpr hs)))

variable (L R B : Finset (Fin h))

private def findingSeparations_aux_load (A : Finset (Fin h)) := rankOf C (A ∪ L)

private theorem findingSeparations_aux_sub (A D : Finset (Fin h)) :
    findingSeparations_aux_load C L (A ∪ D) + findingSeparations_aux_load C L (A ∩ D) ≤
    findingSeparations_aux_load C L A + findingSeparations_aux_load C L D := by
  unfold findingSeparations_aux_load
  rw [show (A ∪ D) ∪ L = (A ∪ L) ∪ (D ∪ L) by grind,
      show A ∩ D ∪ L = (A ∪ L) ∩ (D ∪ L) by grind]
  simp only [← findingSeparations_aux_rank,Finset.coe_union,Finset.coe_inter]
  exact rank_submod _ _ _

private theorem findingSeparations_aux_cap (A : Finset (Fin h)) :
    findingSeparations_aux_load C L A ≤ findingSeparations_aux_load C L ∅ + A.card := by
  have sub := rank_submod (findingSeparations_aux_matroid C) (↑A) (↑L)
  rw [← Finset.coe_union,← Finset.coe_inter] at sub
  simp only [findingSeparations_aux_rank] at sub
  have cost : rankOf C A ≤ A.card := by
    refine (finrank_span_le_ncard _ (Set.toFinite _)).trans (le_trans Set.ncard_image_le ?_)
    rw [Set.ncard_coe_finset]
  simp only [findingSeparations_aux_load,Finset.empty_union]
  omega

/-- The two rank tests for a split of B include their fixed independent sets.
The resulting objective differs from the contracted rank sum by a constant. -/
private def findingSeparations_aux_score (A : Finset (Fin h)) :=
  findingSeparations_aux_load C L (B ∩ A) + findingSeparations_aux_load C R (B \ A)

private theorem findingSeparations_aux_submod (A D : Finset (Fin h)) :
    (findingSeparations_aux_score C L R B (A ∩ D) : ℚ) +
      findingSeparations_aux_score C L R B (A ∪ D) ≤
    (findingSeparations_aux_score C L R B A : ℚ) + findingSeparations_aux_score C L R B D := by
  have a := findingSeparations_aux_sub C L (B ∩ A) (B ∩ D)
  have b := findingSeparations_aux_sub C R (B \ A) (B \ D)
  rw [show B ∩ A ∪ B ∩ D = B ∩ (A ∪ D) by grind,
      show B ∩ A ∩ (B ∩ D) = B ∩ (A ∩ D) by grind] at a
  rw [show B \ A ∪ (B \ D) = B \ (A ∩ D) by grind,
      show (B \ A) ∩ (B \ D) = B \ (A ∪ D) by grind] at b
  norm_cast
  unfold findingSeparations_aux_score
  omega

private def findingSeparations_aux_cut :=
  Schrijver.solve h (fun A ↦ (findingSeparations_aux_score C L R B A : ℚ))

private def findingSeparations_aux_value :=
  findingSeparations_aux_score C L R B (findingSeparations_aux_cut C L R B)

private theorem findingSeparations_aux_opt (A : Finset (Fin h)) :
    findingSeparations_aux_value C L R B ≤ findingSeparations_aux_score C L R B A := by
  unfold findingSeparations_aux_value findingSeparations_aux_cut
  exact_mod_cast Schrijver.correct h _ (findingSeparations_aux_submod C L R B) A

private theorem findingSeparations_aux_mon {D : Finset (Fin h)} (sub : D ⊆ B) :
    findingSeparations_aux_value C L R D ≤ findingSeparations_aux_value C L R B := by
  refine (findingSeparations_aux_opt C L R D (findingSeparations_aux_cut C L R B)).trans ?_
  exact Nat.add_le_add (findingSeparations_aux_mono C (Finset.union_subset_union
      (Finset.inter_subset_inter_right sub) le_rfl))
    (findingSeparations_aux_mono C (Finset.union_subset_union
      (Finset.sdiff_subset_sdiff sub le_rfl) le_rfl))

private def findingSeparations_aux_scan : ℕ → Finset (Fin h)
  | 0 => B
  | i + 1 =>
    let A := findingSeparations_aux_scan i
    if hi : i < h then
      let D := A.erase ⟨i,hi⟩
      if findingSeparations_aux_value C L R D = findingSeparations_aux_value C L R B then D else A
    else A

private theorem findingSeparations_aux_scanSpec (j : ℕ) (hj : j ≤ h) :
    let A := findingSeparations_aux_scan C L R B j
    A ⊆ B ∧ findingSeparations_aux_value C L R A = findingSeparations_aux_value C L R B ∧
    ∀ x ∈ A, x.val < j → findingSeparations_aux_value C L R (A.erase x) <
      findingSeparations_aux_value C L R B := by
  induction j with
  | zero => exact ⟨le_rfl,rfl,fun _ _ e ↦ (Nat.not_lt_zero _ e).elim⟩
  | succ j ih =>
    obtain ⟨sub,eq,drop⟩ := ih (Nat.le_of_succ_le hj)
    let A := findingSeparations_aux_scan C L R B j
    let x : Fin h := ⟨j,hj⟩
    have sx : A.erase x ⊆ A := Finset.erase_subset _ _
    rw [findingSeparations_aux_scan]
    simp only [dite_eq_left (show j < h from hj)]
    split
    · rename_i keep
      refine ⟨sx.trans sub,keep,fun i hi lt ↦ ?_⟩
      have ne : i.val ≠ j := fun e ↦ (Finset.mem_erase.mp hi).1 (Fin.ext e)
      exact lt_of_le_of_lt (findingSeparations_aux_mon C L R _
        (Finset.erase_subset_erase i sx)) (drop i (sx hi) (by omega))
    rename_i bad
    refine ⟨sub,eq,fun i hi lt ↦ ?_⟩
    by_cases e : i.val = j
    · rw [show i = x from Fin.ext e]
      exact lt_of_le_of_ne (findingSeparations_aux_mon C L R _ (sx.trans sub)) bad
    exact drop i hi (by omega)

/-- The scan needs one minimum for each trial deletion. The final mask I
certifies the minimum on the original ground set by equality in (F.3). -/
private theorem findingSeparations_aux_certificate
    (il : LinearIndepOn ℚ C.col (L : Set (Fin h)))
    (ir : LinearIndepOn ℚ C.col (R : Set (Fin h))) :
    let I := findingSeparations_aux_scan C L R B h
    I ⊆ B ∧ contractedRank C L I = I.card ∧ contractedRank C R I = I.card ∧
      findingSeparations_aux_value C L R B = L.card + R.card + I.card := by
  let I := findingSeparations_aux_scan C L R B h
  let p := findingSeparations_aux_value C L R B
  obtain ⟨sub,eq,drop⟩ := findingSeparations_aux_scanSpec C L R B h le_rfl
  have att (U) : ∃ T ⊆ U, findingSeparations_aux_load C L T + findingSeparations_aux_load C R (U \ T) =
      findingSeparations_aux_value C L R U := by
    let A := findingSeparations_aux_cut C L R U
    refine ⟨U ∩ A,Finset.inter_subset_left,?_⟩
    rw [show U \ (U ∩ A) = U \ A by grind]
    rfl
  have lb (A) (ha : A ⊆ I) : p ≤ findingSeparations_aux_load C L A +
      findingSeparations_aux_load C R (I \ A) := by
    have v := findingSeparations_aux_opt C L R I A
    unfold findingSeparations_aux_score at v
    rw [Finset.inter_eq_right.mpr ha] at v
    exact le_trans (le_of_eq eq.symm) v
  have hit := att I
  rw [show findingSeparations_aux_value C L R I = p from eq] at hit
  obtain ⟨xl,xr,sz⟩ := findingSeparations_aux_minmax
    (findingSeparations_aux_sub C L) (findingSeparations_aux_sub C R)
    (findingSeparations_aux_cap C L) (findingSeparations_aux_cap C R) lb hit (by
      intro x hx
      obtain ⟨D,hd,v⟩ := att (I.erase x)
      exact ⟨D,hd,v.trans_lt (drop x hx x.isLt)⟩)
  have l : rankOf C L = L.card := (finrank_columns_of_indep il).trans (Set.ncard_coe_finset _)
  have r : rankOf C R = R.card := (finrank_columns_of_indep ir).trans (Set.ncard_coe_finset _)
  simp only [findingSeparations_aux_load,Finset.empty_union,l,r] at xl xr sz
  refine ⟨sub,?_,?_,sz⟩
  · change rankOf C (I ∪ L) - L.card = I.card
    omega
  change rankOf C (I ∪ R) - R.card = I.card
  omega

private def findingSeparations_aux_trial :=
  let U := (L ∪ R)ᶜ
  let I := findingSeparations_aux_scan C L R U h
  let J := U ∩ findingSeparations_aux_cut C L R U
  if findingSeparations_aux_value C L R U = L.card + R.card + I.card then J ∪ L else ∅

def findingSeparations_aux_list :=
  (findingSeparation_aux_search.pairs h).map fun p ↦ findingSeparations_aux_trial C
    (findingSeparation_aux_marked p.1) (findingSeparation_aux_marked p.2)

private theorem findingSeparations_aux_split (disj : Disjoint L R) (D : Finset (Fin h)) :
    let U := (L ∪ R)ᶜ
    (U ∩ D ∪ L)ᶜ = (U \ D) ∪ R := by
  ext i
  have no := @Finset.disjoint_left.mp disj i
  simp only [Finset.mem_compl,Finset.mem_union,Finset.mem_inter,Finset.mem_sdiff]
  tauto

private theorem findingSeparations_aux_dimension (X : Finset (Fin h)) :
    finrank ℚ ↥(spanOf C X ⊓ spanOf C Xᶜ) + rankOf C Finset.univ = rankOf C X + rankOf C Xᶜ := by
  have eq : spanOf C X ⊔ spanOf C Xᶜ = spanOf C Finset.univ := by
    simp [spanOf,← Submodule.span_union,← Set.image_union]
  have v := Submodule.finrank_sup_add_finrank_inf_eq (spanOf C X) (spanOf C Xᶜ)
  rw [eq,add_comm] at v
  exact v

/-- Pin independent sets on opposite sides. Equality for the returned common
independent set and (F.3) for the proposed separation compare their orders. -/
private theorem findingSeparations_aux_complete (distinct : Function.Injective C.col)
    (hk : k ≤ 2) (prior : NoneBelow C k) {X : Finset (Fin h)} (hx : Separation C k X) :
    ∃ Y ∈ findingSeparations_aux_list C, Separation C k Y := by
  obtain ⟨L,hl,sl,il⟩ := findingSeparations_aux_anchor C X hx.2.1
  obtain ⟨R,hr,sr,ir⟩ := findingSeparations_aux_anchor C Xᶜ hx.2.2
  have disj : Disjoint L R := Finset.disjoint_left.mpr fun i a b ↦ Finset.mem_compl.mp (hr b) (hl a)
  let U := (L ∪ R)ᶜ
  let I := findingSeparations_aux_scan C L R U h
  let D := findingSeparations_aux_cut C L R U
  let Y := U ∩ D ∪ L
  have yc : Yᶜ = U \ D ∪ R := findingSeparations_aux_split L R disj D
  obtain ⟨sub,li,ri,sz⟩ := findingSeparations_aux_certificate C L R U il ir
  have mem : Y ∈ findingSeparations_aux_list C := by
    obtain ⟨l,ml,el⟩ := findingSeparation_aux_exact_word (h := 3) L (by omega)
    obtain ⟨r,mr,er⟩ := findingSeparation_aux_exact_word (h := 3) R (by omega)
    refine List.mem_map.mpr ⟨(l,r),List.mem_product.mpr ⟨ml,mr⟩,?_⟩
    change findingSeparations_aux_trial C (findingSeparation_aux_marked l)
      (findingSeparation_aux_marked r) = Y
    rw [el,er]
    exact ite_eq_left sz
  have xl : U ∩ X ∪ L = X := by
    ext i
    simp only [U,Finset.mem_compl,Finset.mem_union,Finset.mem_inter]
    refine ⟨fun e ↦ e.elim And.right (@hl i),fun e ↦ ?_⟩
    by_cases h : i ∈ L
    · exact .inr h
    exact .inl ⟨fun m ↦ Finset.mem_compl.mp (hr (m.resolve_left h)) e,e⟩
  have xr : (U \ (U ∩ X)) ∪ R = Xᶜ := by
    have yz : (U ∩ X ∪ L)ᶜ = U \ X ∪ R := findingSeparations_aux_split L R disj X
    rw [xl] at yz
    rw [show U \ (U ∩ X) = U \ X by
      ext i
      simp only [Finset.mem_sdiff,Finset.mem_inter]
      exact ⟨fun m ↦ ⟨m.1,fun e ↦ m.2 ⟨m.1,e⟩⟩,fun m ↦ ⟨m.1,fun e ↦ m.2 e.2⟩⟩,← yz]
  have lower := commonIndependentBound C k L R distinct disj sl sr il ir I sub li ri
    (U ∩ X) Finset.inter_subset_left
  have le : I.card ≤ rankOf C X - L.card + (rankOf C Xᶜ - R.card) := by
    have b := lower.1.trans_le lower.2
    change I.card ≤ rankOf C (U ∩ X ∪ L) - L.card +
      (rankOf C (U \ (U ∩ X) ∪ R) - R.card) at b
    rwa [xl,xr] at b
  have eq : rankOf C Y + rankOf C Yᶜ = L.card + R.card + I.card := by
    rw [yc]
    exact sz
  have a : k + 1 ≤ rankOf C Y := by
    rw [← sl,← show rankOf C L = L.card from
      (finrank_columns_of_indep il).trans (Set.ncard_coe_finset _)]
    exact findingSeparations_aux_mono C Finset.subset_union_right
  have b : k + 1 ≤ rankOf C Yᶜ := by
    rw [yc,← sr,← show rankOf C R = R.card from
      (finrank_columns_of_indep ir).trans (Set.ncard_coe_finset _)]
    exact findingSeparations_aux_mono C Finset.subset_union_right
  have ord : finrank ℚ ↥(spanOf C Y ⊓ spanOf C Yᶜ) ≤ k := by
    have v := findingSeparations_aux_dimension C Y
    have w := findingSeparations_aux_dimension C X
    rw [hx.1] at w
    have := hx.2
    omega
  exact ⟨Y,mem,ord.antisymm (le_of_not_gt fun lt ↦ prior _ lt Y
    ⟨rfl,(Nat.succ_le_succ ord).trans a,(Nat.succ_le_succ ord).trans b⟩),a,b⟩

def findingSeparations_aux_first (k : ℕ) (xs : List (Finset (Fin h))) :=
  (xs.find? fun X ↦ decide (Separation C k X)).getD ∅

def findingSeparations_aux_result (k : ℕ) :=
  let X := findingSeparations_aux_first C k
    (findingSeparations_aux_list C)
  if Separation C k X then GroupConstrainedIP.withResult (.mask X) else GroupConstrainedIP.noResult

theorem findingSeparations_aux_correct (distinct : Function.Injective C.col)
    (hk : k ≤ 2) (prior : NoneBelow C k) :
    let out := findingSeparations_aux_result C k
    (out = GroupConstrainedIP.noResult ∧ ∀ X, ¬ Separation C k X) ∨
      ∃ X, out = GroupConstrainedIP.withResult (.mask X) ∧ Separation C k X := by
  dsimp only [findingSeparations_aux_result,findingSeparations_aux_first]
  by_cases bad : Separation C k (findingSeparations_aux_first C k
    (findingSeparations_aux_list C))
  · exact Or.inr ⟨_,ite_eq_left bad,bad⟩
  refine Or.inl ⟨ite_eq_right bad,?_⟩
  unfold findingSeparations_aux_first at bad
  intro X hx
  obtain ⟨U,mem,hu⟩ := findingSeparations_aux_complete C distinct hk prior hx
  cases e : (findingSeparations_aux_list C).find?
      fun Y ↦ decide (Separation C k Y) with
  | none => exact (List.find?_eq_none.mp e _ mem) (decide_eq_true hu)
  | some Y =>
    rw [e] at bad
    have h := List.find?_some e
    exact bad (of_decide_eq_true h)

end

section

open GroupSFM findingSeparation_aux_search IP.Greedy BinaryMatroids

variable {Ω : Type*} {E : Env Ω} {d n k : Ω → ℕ}
    {A : ∀ u, Matrix (Fin (d u)) (Fin (n u)) ℚ} {X L R : ∀ u, Finset (Fin (n u))}

theorem findingSeparations_aux_readRank (ha : SP E (fun u ↦ .mat (A u)))
    (hx : SP E (fun u ↦ .mask (X u))) : SP E (fun u ↦ .idx (rankOf (A u) (X u))) := by
  refine (ha.pickColumns (hx.orderedIndices (fun _ ↦ rfl))).matrixRank.congr
    fun u ↦ congrArg Value.idx ?_
  rw [Matrix.rank_eq_finrank_span_cols]
  change finrank ℚ (Submodule.span ℚ (Set.range ((A u).col ∘ (X u).orderEmbOfFin rfl))) = _
  rw [Set.range_comp,Finset.range_orderEmbOfFin]
  rfl

private theorem findingSeparations_aux_readCut (ha : SP E (fun u ↦ .mat (A u)))
    (hx : SP E (fun u ↦ .mask (X u))) :
    SP E (fun u ↦ .idx (finrank ℚ ↥(spanOf (A u) (X u) ⊓ spanOf (A u) (X u)ᶜ))) := by
  have h := (findingSeparations_aux_readRank ha hx).add
    (findingSeparations_aux_readRank ha hx.findingSeparation_aux_otherShore)
  refine (h.sub (findingSeparations_aux_readRank ha hx.len.univ)).congr fun u ↦ ?_
  rw [← findingSeparations_aux_dimension,Nat.add_sub_cancel]

private theorem findingSeparations_aux_test (ha : SP E (fun u ↦ .mat (A u)))
    (hk : SP E (fun u ↦ .idx (k u))) (hx : SP E (fun u ↦ .mask (X u))) :
    SP E (fun u ↦ .bit (decide (Separation (A u) (k u) (X u)))) := by
  refine (((findingSeparations_aux_readCut ha hx).eq hk).conj
    ((hk.lt (findingSeparations_aux_readRank ha hx)).conj
    (hk.lt (findingSeparations_aux_readRank ha hx.findingSeparation_aux_otherShore)))).iff fun u ↦ ?_
  rfl

variable {B : ∀ u, Finset (Fin (n u))}

private theorem findingSeparations_aux_scoreRun (ha : SP E (fun u ↦ .mat (A u)))
    (hl : SP E (fun u ↦ .mask (L u))) (hr : SP E (fun u ↦ .mask (R u)))
    (hb : SP E (fun u ↦ .mask (B u))) (hx : SP E (fun u ↦ .mask (X u))) :
    SP E (fun u ↦ .idx (findingSeparations_aux_score (A u) (L u) (R u) (B u) (X u))) := by
  have h : SP E (fun u ↦ .mask (B u \ X u)) :=
    (hb.inter hx.findingSeparation_aux_otherShore).congr fun u ↦ by rw [sdiff_eq]
  exact (findingSeparations_aux_readRank ha ((hb.inter hx).union hl)).add
    (findingSeparations_aux_readRank ha (h.union hr))

private theorem findingSeparations_aux_optimum (ha : SP E (fun u ↦ .mat (A u)))
    (hl : SP E (fun u ↦ .mask (L u))) (hr : SP E (fun u ↦ .mask (R u)))
    (hb : SP E (fun u ↦ .mask (B u))) :
    SP E (fun u ↦ .mask (findingSeparations_aux_cut (A u) (L u) (R u) (B u))) := by
  obtain ⟨_,he⟩ := Evaluates.build
    (f := fun u D ↦ (findingSeparations_aux_score (A u) (L u) (R u) (B u) D : ℚ))
    hb.len fun l _ hx ↦ (findingSeparations_aux_scoreRun (ha.pull l)
      (hl.pull l) (hr.pull l) (hb.pull l) hx).castQ
  exact Schrijver.program hb.len he fun _ ↦ findingSeparations_aux_submod _ _ _ _

private theorem findingSeparations_aux_valueRun (ha : SP E (fun u ↦ .mat (A u)))
    (hl : SP E (fun u ↦ .mask (L u))) (hr : SP E (fun u ↦ .mask (R u)))
    (hb : SP E (fun u ↦ .mask (B u))) :
    SP E (fun u ↦ .idx (findingSeparations_aux_value (A u) (L u) (R u) (B u))) :=
  findingSeparations_aux_scoreRun ha hl hr hb (findingSeparations_aux_optimum ha hl hr hb)

private theorem findingSeparations_aux_scanRun (ha : SP E (fun u ↦ .mat (A u)))
    (hl : SP E (fun u ↦ .mask (L u))) (hr : SP E (fun u ↦ .mask (R u)))
    (hb : SP E (fun u ↦ .mask (B u))) :
    SP E (fun u ↦ .mask (findingSeparations_aux_scan (A u) (L u) (R u) (B u) (n u))) := by
  let s := fun u j ↦ Value.mask (findingSeparations_aux_scan (A u) (L u) (R u) (B u) j)
  refine hb.len.fold (s := s) hb (Storage.masks hb.len.idx_time) ?_
  intro F l hi hs
  dsimp only [s] at hs
  have del := hs.erase (i := fun i : Steps n ↦ i.2) hi
  have test := (findingSeparations_aux_valueRun (ha.pull l) (hl.pull l) (hr.pull l) del).eq
    ((findingSeparations_aux_valueRun ha hl hr hb).pull l)
  refine (test.ite del hs).congr fun i ↦ ?_
  simp only [s,findingSeparations_aux_scan,dite_eq_left i.2.isLt,Fin.eta]
  split <;> rfl

private theorem findingSeparations_aux_trialRun (ha : SP E (fun u ↦ .mat (A u)))
    (hl : SP E (fun u ↦ .mask (L u))) (hr : SP E (fun u ↦ .mask (R u))) :
    SP E (fun u ↦ .mask (findingSeparations_aux_trial (A u) (L u) (R u))) := by
  have hb := (hl.union hr).findingSeparation_aux_otherShore
  have i := findingSeparations_aux_scanRun ha hl hr hb
  have j := hb.inter (findingSeparations_aux_optimum ha hl hr hb)
  have test := (findingSeparations_aux_valueRun ha hl hr hb).eq ((hl.card.add hr.card).add i.card)
  refine (test.ite (j.union hl) hb.len.empty).congr fun u ↦ ?_
  simp only [findingSeparations_aux_trial]
  split <;> rfl

set_option maxHeartbeats 600000 in
private theorem findingSeparations_aux_trials (ha : SP E (fun u ↦ .mat (A u)))
    (hn : SP E (fun u ↦ .idx (n u))) :
    SP E (fun u ↦ .list .mask (findingSeparations_aux_list (A u))) := by
  unfold findingSeparations_aux_list findingSeparation_aux_search.pairs
  have ht := hn.findingSeparation_aux_guessWords 3
  refine (ht.product ht).listMap
    (f := fun u (p : findingSeparation_aux_search.Pair (n u)) ↦ findingSeparations_aux_trial (A u)
      (findingSeparation_aux_marked p.1) (findingSeparation_aux_marked p.2))
    (d := fun _ ↦ Value.mask) ?_
  intro F l hp
  exact findingSeparations_aux_trialRun (ha.pull l)
    ((hn.pull l).findingSeparation_aux_markedRows hp.fst)
    ((hn.pull l).findingSeparation_aux_markedRows hp.snd)

theorem findingSeparations_aux_searchProgram (ha : SP E (fun u ↦ .mat (A u)))
    (hn : SP E (fun u ↦ .idx (n u))) (hk : SP E (fun u ↦ .idx (k u))) :
    SP E (fun u ↦ findingSeparations_aux_result (A u) (k u)) := by
  have hx : SP E (fun u ↦ .mask (findingSeparations_aux_first (A u) (k u)
      (findingSeparations_aux_list (A u)))) := by
    refine (findingSeparations_aux_trials ha hn).select
      (g := fun u xs ↦ .mask (findingSeparations_aux_first (A u) (k u) xs)) hn.empty ?_ ?_
    · intro u x xs
      simp only [findingSeparations_aux_first,List.find?_cons]
      split
      · exact .inr ⟨le_rfl,le_rfl⟩
      exact .inl rfl
    intro D l x xs hx hy
    have h := findingSeparations_aux_test (ha.pull l) (hk.pull l) hx
    refine (h.ite hx hy).congr fun i ↦ ?_
    simp only [findingSeparations_aux_first,List.find?_cons]
    split <;> rename_i h <;> simp [h]
  exact (findingSeparations_aux_test ha hk hx).ite ((Run.yes E).both hx)
    ((Run.no E).both (Run.no E))

end
end GroupOptimization.DeltaModularIP
end
