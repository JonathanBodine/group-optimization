import GroupOptimization.DeltaModularIP.LabelsOfWordsAfterBoundedDeletion.WordLabelsAperiodic

noncomputable section

namespace GroupOptimization.DeltaModularIP.Words

open SignedGraph
open scoped Classical

variable {V E U G : Type} {H : SignedGraph V E} {a b n k : ℕ}

variable {Ψ : Subgraph H}

variable {q d b₀ r₀ : ℕ} {η : ℝ}

/-! ## Statements -/

section

variable [Fintype V] [Fintype E] [AddCommGroup G] [Fintype G]

variable {A : Finset V} {Ω : Finset V → Set (State V)} {M : Path (cover H)}

open private LinkedFence.join LinkedFence.join_start LinkedFence.join_finish from GroupOptimization.EP.WellLinkedFence
open Shared
open private Flow.MarkIntervals.divide Flow.MarkIntervals.charge from GroupOptimization.DeltaModularIP.Shared.Flow.ForcedBoard

/-! ## K.9. Proof of Theorem 13.4(i) -/

variable {γ : E → G} {𝓢₀ : Set G} {cStar F : ℕ}

open scoped Pointwise in
private lemma uniqueGeneratingOrbit_aux_sum {I : Type} (A : Finset I) (S : I → Set G)
    (z : ∀ i, 0 ∈ S i) (ap : ∀ y : G, (fun x ↦ x + y) '' (∑ i ∈ A, S i) = ∑ i ∈ A, S i → y = 0) :
    (A.filter fun i ↦ S i ≠ {0}).card ≤ Fintype.card G ∧
      ∀ i ∈ A, S i = ∑ k ∈ A, S k → ∀ j ∈ A, i ≠ j → S j = {0} := by
  let T := fun B : Finset I ↦ ∑ i ∈ B, S i
  have sub (B : Finset I) (i : I) (hi : i ∈ B) : S i ⊆ T B := by
    intro g hg
    refine (Set.mem_finsetSum _ _ _).mpr ⟨fun j ↦ if j = i then g else 0,?_,by simp [hi]⟩
    intro j _
    dsimp only
    split
    · subst j; exact hg
    · exact z j
  have grow (B : Finset I) (j : I) (hj : j ∉ B) (hB : insert j B ⊆ A) :
      T B ⊆ T (insert j B) ∧ (T B = T (insert j B) → S j = {0}) := by
    have ins : T (insert j B) = T B + S j := by simp [T,Finset.sum_insert hj,add_comm]
    constructor
    · rw [ins]
      intro x hx
      exact Set.mem_add.mpr ⟨x,hx,0,z j,add_zero x⟩
    intro h
    rw [ins] at h
    have eq : T A = T (A \ B) + T B := (Finset.sum_sdiff (Finset.subset_insert j B |>.trans hB)).symm
    apply Set.Subset.antisymm _ (Set.singleton_subset_iff.mpr (z j))
    intro y hy
    apply ap y
    refine Set.eq_of_subset_of_ncard_le ?_ ?_
    · change (fun x ↦ x + y) '' T A ⊆ T A
      rw [eq]
      rintro _ ⟨x,hx,rfl⟩
      obtain ⟨a,ha,b,hb,rfl⟩ := Set.mem_add.mp hx
      have m := Set.add_mem_add hb hy
      rw [← h] at m
      exact Set.mem_add.mpr ⟨a,ha,b+y,m,(add_assoc _ _ _).symm⟩
    · rw [Set.ncard_image_of_injective _ (add_left_injective y)]
  constructor
  · have bound (B : Finset I) (hB : B ⊆ A) :
        (B.filter fun i ↦ S i ≠ {0}).card ≤ (T B).ncard := by
      induction B using Finset.induction_on with
      | empty => simp
      | @insert j B hj ih =>
        have ih' := ih ((Finset.subset_insert j B).trans hB)
        obtain ⟨le,eq⟩ := grow B j hj hB
        by_cases h : S j = {0}
        · simpa [Finset.filter_insert,h] using ih'.trans (Set.ncard_le_ncard le)
        have lt := Set.ncard_lt_ncard (Set.ssubset_iff_subset_ne.mpr ⟨le,mt eq h⟩)
        simpa [Finset.filter_insert,h,hj] using Nat.succ_le_of_lt (ih'.trans_lt lt)
    exact (bound A Finset.Subset.rfl).trans (by simpa [Nat.card_eq_fintype_card] using (T A).ncard_le_card)
  · intro i hi he j hj ne
    have a := Finset.insert_erase hj
    obtain ⟨le,eq⟩ := grow (A.erase j) j (Finset.notMem_erase _ _) a.subset
    rw [a] at le eq
    apply eq
    refine Set.Subset.antisymm le ?_
    change (∑ k ∈ A, S k) ⊆ _
    rw [← he]
    exact sub _ _ (Finset.mem_erase.mpr ⟨ne,hi⟩)

omit [Fintype V] [Fintype E] in
private lemma uniqueGeneratingOrbit_aux_pack (hp : H.PackingAtMost q)
    {O O' : Set (Set (State V))} (hd : Disjoint (orbitVertices O) (orbitVertices O'))
    (C : H.Cycle) (hc : C.Unbalanced) (hv : Set.range C.vertex ⊆ orbitVertices O') :
    1 ≤ q ∧ (restrictEdges H (orbitEdges H O)).PackingAtMost (q-1) := by
  cases q with
  | zero =>
    exact (hp ⟨fun _ ↦ C,fun _ ↦ hc,fun i j h ↦ (h (by omega)).elim⟩).elim
  | succ q =>
    refine ⟨by omega,?_⟩
    rw [Nat.succ_sub_one]
    rintro ⟨P,hu,dis⟩
    let f : (orbitEdges H O) ↪ E := ⟨_,Subtype.val_injective⟩
    let R : Fin (q+1) → H.Cycle := fun i ↦
      ⟨(P i).length,(P i).positive,(P i).vertex,(P i).edge.trans f,(P i).follows⟩
    have sub (i) : Set.range (R i).vertex ⊆ orbitVertices O := by
      rintro _ ⟨j,rfl⟩
      obtain ⟨a,b⟩ := mateOrbits_aux_ends ((P i).edge j).property
      rcases (R i).follows j with ⟨e,_⟩ | ⟨_,e⟩
      · rw [← e]; exact a
      · rw [← e]; exact b
    have sep (i) := hd.mono (sub i) hv
    refine hp ⟨Fin.cons C R,?_,?_⟩
    · intro i
      cases i using Fin.cases with
      | zero => exact hc
      | succ i => simpa only [Fin.cons_succ] using (show (R i).Unbalanced from hu i)
    · intro i j h
      cases i using Fin.cases <;> cases j using Fin.cases
      · exact (h rfl).elim
      · exact (sep _).symm
      · exact sep _
      · exact dis (fun e ↦ h (congrArg Fin.succ e))

omit [Fintype V] [Fintype E] [Fintype G] in
private lemma uniqueGeneratingOrbit_aux_restrict (H : SignedGraph V E) (γ : E → G)
    (D : Set E) (Y : Finset V) :
    let H' := restrictEdges H D
    let γ' := γ ∘ (Subtype.val : D → E)
    𝓢 H' γ' (surviving H' Y) = 𝓢 H γ (D ∩ surviving H Y) ∧
    𝓗 H' γ' (surviving H' Y) = 𝓗 H γ (D ∩ surviving H Y) := by
  have e : Subtype.val '' surviving (restrictEdges H D) Y = D ∩ surviving H Y := by
    ext x
    constructor
    · rintro ⟨d,h,rfl⟩
      exact ⟨d.property,h⟩
    · rintro ⟨a,b⟩
      exact ⟨⟨_,a⟩,b,rfl⟩
  dsimp only
  rw [wordLabelsAfterDeletion_aux_word,wordLabelsAfterDeletion_aux_cycles,e]
  exact ⟨rfl,rfl⟩

open scoped Pointwise in
private lemma uniqueGeneratingOrbit_aux_expensive (hH : Loopless H) (γ : E → G)
    (hp : H.PackingAtMost q)
    (count : ((orbits H ∅).filter fun O ↦ 𝓢 H γ (orbitEdges H O) ≠ {0}).card ≤ Fintype.card G)
    (large : (q + Fintype.card G) * cStar < cost H γ) :
    ∃ O ∈ orbits H ∅,
      cStar < cost (restrictEdges H (orbitEdges H O)) (γ ∘ Subtype.val) := by
  let A := orbits H ∅
  let B := (A.filter fun O ↦ O.ncard = 1) ∪ (A.filter fun O ↦ 𝓢 H γ (orbitEdges H O) ≠ {0})
  obtain ⟨⟨_,dis⟩,⟨split,_⟩,_,⟨_,num⟩,free⟩ := mateOrbits H hH γ
  have size : B.card ≤ q + Fintype.card G :=
    (Finset.card_union_le _ _).trans (Nat.add_le_add (num q hp) count)
  by_contra! low
  have small (O) (ho : O ∈ A) : ∃ Y : Finset V, Y.card ≤ cStar ∧
      (O ∉ B → Y = ∅) ∧
      𝓢 H γ (orbitEdges H O ∩ surviving H Y) = (𝓗 H γ (orbitEdges H O ∩ surviving H Y) : Set G) := by
    by_cases hb : O ∈ B
    · obtain ⟨Y,hy,he⟩ := wordLabelsAfterDeletion_aux_witness _ _ (low O ho)
      obtain ⟨a,b⟩ := uniqueGeneratingOrbit_aux_restrict H γ (orbitEdges H O) Y
      exact ⟨Y,hy,fun h ↦ (h hb).elim,by rw [← a,← b]; exact he⟩
    refine ⟨∅,by simp,fun _ ↦ rfl,?_⟩
    rw [wordLabelsAfterDeletion_aux_empty,Set.inter_univ]
    have hz : 𝓢 H γ (orbitEdges H O) = {0} :=
      Classical.byContradiction fun ne ↦ hb (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨ho,ne⟩))
    obtain ⟨U,hu,rfl⟩ := mateOrbits_aux_mem.mp ho
    have ne : U ≠ mates U := by
      intro e
      exact hb (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨ho,by simp [orbit,← e]⟩))
    rw [(free U hu ne).2.2 hz,hz]
    rfl
  choose! Y hy hout he using small
  let T := B.biUnion fun O ↦ (Y O).filter fun v ↦ v ∈ orbitVertices O
  have sub : B ⊆ A := Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  have ht : T.card ≤ (q + Fintype.card G) * cStar :=
    (Finset.card_biUnion_le_card_mul _ _ cStar (fun O ho ↦
      (Finset.card_filter_le _ _).trans (hy O (sub ho)))).trans (Nat.mul_le_mul_right _ size)
  have agree (O) (ho : O ∈ A) (v) (hv : v ∈ orbitVertices O) : v ∈ T ↔ v ∈ Y O := by
    constructor
    · intro h
      obtain ⟨P,hp,h⟩ := Finset.mem_biUnion.mp h
      obtain ⟨h,h'⟩ := Finset.mem_filter.mp h
      have eq : O = P := Classical.byContradiction fun ne ↦ Set.disjoint_left.mp (dis _ ho _ (sub hp) ne) hv h'
      exact eq.symm ▸ h
    · intro h
      have b : O ∈ B := Classical.byContradiction fun hn ↦ by simp [hout O ho hn] at h
      exact Finset.mem_biUnion.mpr ⟨O,b,Finset.mem_filter.mpr ⟨h,hv⟩⟩
  apply large.not_ge
  refine le_trans (show cost H γ ≤ T.card from Nat.sInf_le ⟨T,rfl,?_⟩) ht
  rw [(split T).1,(split T).2]
  apply Finset.sum_congr rfl
  intro O ho
  have eq : orbitEdges H O ∩ surviving H T = orbitEdges H O ∩ surviving H (Y O) := by
    ext e
    apply and_congr_right
    intro h
    obtain ⟨l,r⟩ := mateOrbits_aux_ends h
    exact and_congr (not_congr (agree _ ho _ l)) (not_congr (agree _ ho _ r))
  rw [eq]
  exact he O ho

open scoped Pointwise in
private lemma uniqueGeneratingOrbit_aux_full (hm : InClass H γ q 𝓢₀)
    (bounds : SmallerClassBounds q 𝓢₀ cStar)
    (ap : ∀ y : G, (fun x ↦ x + y) '' 𝓢₀ = 𝓢₀ → y = 0)
    (large : (q + Fintype.card G) * cStar < cost H γ)
    (gen : 𝓗 H γ Set.univ = ⊤) :
    ∃ O ∈ orbits H ∅, 𝓗 H γ (orbitEdges H O) = ⊤ ∧
      ∀ P ∈ orbits H ∅, O ≠ P → 𝓗 H γ (orbitEdges H P) = ⊥ := by
  let A := orbits H ∅
  let S := fun O ↦ 𝓢 H γ (orbitEdges H O)
  let K := fun O ↦ 𝓗 H γ (orbitEdges H O)
  obtain ⟨⟨_,dis⟩,⟨split,_⟩,_,⟨self,_⟩,free⟩ := mateOrbits H hm.1 γ
  obtain ⟨w,g⟩ := split ∅
  simp only [wordLabelsAfterDeletion_aux_empty, Set.inter_univ, hm.2.2,gen] at w g
  have ap' : ∀ y : G, (fun x ↦ x + y) '' (∑ i ∈ A, S i) = ∑ i ∈ A, S i → y = 0 := by
    change ∀ y : G, (fun x ↦ x + y) '' (∑ i ∈ orbits H ∅, 𝓢 H γ (orbitEdges H i)) =
      ∑ i ∈ orbits H ∅, 𝓢 H γ (orbitEdges H i) → y = 0
    rw [← w]
    exact ap
  obtain ⟨count,only⟩ := uniqueGeneratingOrbit_aux_sum A S (fun _ ↦ Or.inl rfl) ap'
  obtain ⟨O,ho,hcost⟩ := uniqueGeneratingOrbit_aux_expensive hm.1 γ hm.2.1 count large
  let D := orbitEdges H O
  let J := restrictEdges H D
  let δ := γ ∘ (Subtype.val : D → E)
  have loop : Loopless J := fun e ↦ hm.1 e.val
  have word : 𝓢 J δ Set.univ = S O := by
    simpa only [wordLabelsAfterDeletion_aux_empty,Set.inter_univ] using
      (uniqueGeneratingOrbit_aux_restrict H γ D ∅).1
  have sub : S O ⊆ 𝓢₀ := by
    rw [← hm.2.2]
    rintro _ (rfl | ⟨W,_,h,rfl⟩)
    · exact Or.inl rfl
    · exact Or.inr ⟨W,Set.subset_univ _,h,rfl⟩
  have eq : S O = 𝓢₀ := by
    by_contra ne
    exact hcost.not_ge (bounds.1 _ (Set.ssubset_iff_subset_ne.mpr ⟨sub,ne⟩) (Or.inl rfl)
      J δ ⟨loop,wordLabelsAfterDeletion_aux_pack H D hm.2.1,word⟩)
  have other (P) (hp : P ∈ A) (ne : O ≠ P) : K P = ⊥ := by
    have hz := only O ho (eq.trans w) P hp ne
    obtain ⟨U,hu,rfl⟩ := mateOrbits_aux_mem.mp hp
    by_cases e : U = mates U
    · obtain ⟨C,hc,hv,_⟩ := (self U hu e).2
      have hv' : Set.range C.vertex ⊆ orbitVertices (orbit U) := by simpa [orbit,← e] using hv
      obtain ⟨pos,pack⟩ := uniqueGeneratingOrbit_aux_pack hm.2.1 (dis O ho _ hp ne) C hc hv'
      exact (hcost.not_ge (bounds.2.1 pos _ sub (Or.inl rfl) J δ ⟨loop,pack,word⟩)).elim
    · exact (free U hu e).2.2 hz
  refine ⟨O,ho,?_,other⟩
  have single : (∑ i ∈ A, (K i : Set G)) = (K O : Set G) := by
    apply Finset.sum_eq_single_of_mem O ho
    intro i hi ne
    rw [other _ hi ne.symm]
    rfl
  exact SetLike.coe_injective (single.symm.trans g.symm)

omit [Fintype V] [Fintype E] in
private lemma uniqueGeneratingOrbit_aux_comm (H : SignedGraph V E) (X : Finset V)
    {x : State V} (hx : x.1 ∉ X) (y : State V) : Communicate (delete H X) x y ↔
      Communicate (cover (restrictEdges H (surviving H X))) x y := by
  let D := surviving H X
  let J := restrictEdges H D
  have up (a b) (h : linkingMarks_aux_reach (delete H X) a b) :
      linkingMarks_aux_reach (cover J) a b := by
    obtain ⟨W,hw,rfl,rfl⟩ := h
    have he (i) : W.edge i ∈ D := by
      obtain ⟨l,r,a⟩ := hw.2 i
      rcases a with ⟨p,q⟩ | ⟨p,q⟩ <;> rw [p] at l <;> rw [q] at r
      · exact ⟨l,r⟩
      · exact ⟨r,l⟩
    exact ⟨⟨W.length,W.vertex,fun i ↦ ⟨W.edge i,he i⟩⟩,
      ⟨Set.subset_univ _,fun i ↦ (hw.2 i).2.2⟩,rfl,rfl⟩
  have down (a b : State V) (ha : a.1 ∉ X) (h : linkingMarks_aux_reach (cover J) a b) :
      linkingMarks_aux_reach (delete H X) a b ∧ b.1 ∉ X := by
    obtain ⟨W,hw,rfl,rfl⟩ := h
    have arc (i) : (delete H X).arc (W.edge i).val (W.vertex i.castSucc) (W.vertex i.succ) := by
      have p := (W.edge i).property
      refine ⟨?_,?_,hw.2 i⟩
      · rcases hw.2 i with ⟨e,_⟩ | ⟨e,_⟩ <;> rw [e]
        · exact p.1
        · exact p.2
      · rcases hw.2 i with ⟨_,e⟩ | ⟨_,e⟩ <;> rw [e]
        · exact p.2
        · exact p.1
    have all (i) : (W.vertex i).1 ∉ X := by
      cases i using Fin.cases with
      | zero => exact ha
      | succ i => exact (arc i).2.1
    exact ⟨⟨⟨W.length,W.vertex,fun i ↦ (W.edge i).val⟩,⟨Set.range_subset_iff.mpr all,arc⟩,
      rfl,rfl⟩,all _⟩
  exact ⟨fun h ↦ ⟨up _ _ h.1,up _ _ h.2⟩,fun h ↦
    ⟨(down _ _ hx h.1).1,(down _ _ (down _ _ hx h.1).2 h.2).1⟩⟩

omit [Fintype E] [Fintype G] in
private lemma uniqueGeneratingOrbit_aux_transfer (H : SignedGraph V E) (γ : E → G) (X : Finset V)
    {O} (ho : O ∈ orbits H X) :
    let J := restrictEdges H (surviving H X)
    O ∈ orbits J ∅ ∧
      𝓗 J (γ ∘ Subtype.val) (orbitEdges J O) = 𝓗 H γ (orbitEdges H O) := by
  intro J
  obtain ⟨U,hu,rfl⟩ := Set.mem_toFinset.mp ho
  change StrongComponent (delete H X) U at hu
  have sub (W) (hw : W ∈ orbit U) (x : State V) (hx : x ∈ W) : x.1 ∉ X := by
    rcases (show W = U ∨ W = mates U from hw) with rfl | rfl
    · exact mateOrbits_aux_subset hu hx
    · obtain ⟨y,hy,rfl⟩ := hx
      exact mateOrbits_aux_subset hu (a := y) hy
  constructor
  · apply mateOrbits_aux_mem.mpr
    refine ⟨U,?_,rfl⟩
    obtain ⟨x,hx,eq⟩ := hu
    refine ⟨x,hx,?_⟩
    ext y
    exact (Set.ext_iff.mp eq y).trans
      (uniqueGeneratingOrbit_aux_comm H X (sub U (Or.inl rfl) x hx) y)
  · rw [wordLabelsAfterDeletion_aux_cycles]
    congr 1
    ext e
    constructor
    · rintro ⟨d,⟨W,hw,x,hx,y,hy,h⟩,rfl⟩
      exact ⟨W,hw,x,hx,y,hy,h⟩
    · rintro ⟨W,hw,x,hx,y,hy,h⟩
      have he : e ∈ surviving H X := by
        have l := sub W hw _ hx
        have r := sub W hw _ hy
        rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
        · exact ⟨l,r⟩
        · exact ⟨r,l⟩
      exact ⟨⟨e,he⟩,⟨W,hw,x,hx,y,hy,h⟩,rfl⟩

/-- Section K.9, Theorem 13.4(i), (d) (Unique generating orbit). Under the cost bounds,
after deleting at most F vertices exactly one mate orbit has a nontrivial cycle
subgroup, and this subgroup is G. -/
theorem uniqueGeneratingOrbit (h : LargeCost H γ q 𝓢₀ cStar F)
    (X : Finset V) (hX : X.card ≤ F) :
    ∃ O ∈ orbits H X, 𝓗 H γ (orbitEdges H O) ≠ ⊥ ∧ 𝓗 H γ (orbitEdges H O) = ⊤ ∧
      ∀ O' ∈ orbits H X, 𝓗 H γ (orbitEdges H O') ≠ ⊥ → O' = O := by
  let D := surviving H X
  let J := restrictEdges H D
  let δ := γ ∘ (Subtype.val : D → E)
  obtain ⟨w,g⟩ := wordLabelsAfterDeletion_aux_delete H γ X ∅
  simp only [wordLabelsAfterDeletion_aux_empty, Finset.union_empty,
    wordLabelsAfterDeletion h X hX,cycleLabelsAfterDeletion h X hX] at w g
  have hm : InClass J δ q 𝓢₀ :=
    ⟨fun e ↦ h.member.1 e.val,wordLabelsAfterDeletion_aux_pack H D h.member.2.1,w⟩
  have large : (q + Fintype.card G) * cStar < cost J δ := by
    by_contra! hn
    obtain ⟨Y,hy,he⟩ := wordLabelsAfterDeletion_aux_witness _ _ hn
    obtain ⟨a,b⟩ := wordLabelsAfterDeletion_aux_delete H γ X Y
    have le : cost H γ ≤ (X ∪ Y).card := Nat.sInf_le ⟨_,rfl,by rw [← a,← b]; exact he⟩
    exact h.large.not_ge (le.trans ((Finset.card_union_le _ _).trans (Nat.add_le_add hX hy)))
  obtain ⟨O,ho,top,other⟩ := uniqueGeneratingOrbit_aux_full hm h.bounds
    (wordLabelsAperiodic h) large g
  let : Nontrivial G := Fintype.one_lt_card_iff_nontrivial.mp h.order
  have hn : 𝓗 J δ (orbitEdges J O) ≠ ⊥ := top ▸ top_ne_bot
  have edges : (orbitEdges J O).Nonempty := by
    by_contra he
    apply hn
    apply le_bot_iff.mp
    rw [𝓗,AddSubgroup.closure_le]
    rintro _ ⟨C,sub,_⟩
    exact (he ⟨_,sub (Set.mem_range_self (⟨0,C.positive⟩ : Fin C.length))⟩).elim
  obtain ⟨e,U,hu,x,hx,y,hy,a⟩ := edges
  have live : x.1 ∉ X := by
    rcases a with ⟨rfl,_⟩ | ⟨rfl,_⟩
    · exact e.property.1
    · exact e.property.2
  have ox : O ∈ orbits H X := by
    obtain ⟨comp,eq⟩ := mateOrbits_aux_one ho hu
    refine Set.mem_toFinset.mpr ⟨U,⟨x,hx,?_⟩,eq.symm⟩
    ext z
    exact (mateOrbits_aux_class comp hx z).trans (uniqueGeneratingOrbit_aux_comm H X live z).symm
  have trans := (uniqueGeneratingOrbit_aux_transfer H γ X ox).2
  refine ⟨O,ox,by rw [← trans]; exact hn,trans.symm.trans top,?_⟩
  intro P hp ne
  obtain ⟨hp',eq⟩ := uniqueGeneratingOrbit_aux_transfer H γ X hp
  by_contra n
  exact ne (eq.symm.trans (other P hp' (Ne.symm n)))

end
end GroupOptimization.DeltaModularIP.Words
end
