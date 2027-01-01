import GeneralDeltaIP.AstraRegular.GridSeries

/-! # Sampling short links and reserving long circuits -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Astra.Regular.FiniteGrid

open Binary Function Module
open Grid (Edge Vertex)
open scoped Classical

open Finset Matrix
open Grid (FullyLinked)

variable {𝕜 : Type} [Field 𝕜]

section

namespace Sample

variable {E : Type} [Fintype E] {U : Space 𝕜 E} {S T J D : Set E}

theorem retained (U : Space 𝕜 E) (dis : Disjoint S D) : rk (free U D) S = rk U S := by
  have eq : S \ D = S := Set.Subset.antisymm Set.sdiff_subset fun i hi ↦
    ⟨hi,Set.disjoint_left.mp dis hi⟩
  rw [freeRank,eq,Set.disjoint_iff_inter_eq_empty.mp dis,Set.ncard_empty,add_zero]

theorem retained_pin (U : Space 𝕜 E) (dis : Disjoint (S ∪ J) D) :
    rk (center (free U D) J) S = rk (center U J) S := by
  have l := Outside.pin_rank (free U D) J S
  have r := Outside.pin_rank U J S
  rw [retained U dis,retained U (dis.mono_left Set.subset_union_right)] at l
  omega

theorem retained_capacity (U : Space 𝕜 E) (dis : Disjoint (S ∪ T ∪ J) D) :
    capacity (free U D) S T J = capacity U S T J := by
  have left : Disjoint (S ∪ J) D :=
    dis.mono_left (Set.union_subset_union_left _ Set.subset_union_left)
  have right : Disjoint (T ∪ J) D :=
    dis.mono_left (Set.union_subset_union_left _ Set.subset_union_right)
  rw [capacity,overlap,retained_pin U left,retained_pin U right,retained_pin U dis]
  rfl

theorem capacity_le (U : Space 𝕜 E) (S T J : Set E) : capacity U S T J ≤ S.ncard := by
  rw [capacity,overlap_comm]
  exact (overlap_right _ _ _).trans (Capacity.card _ _)

end Sample

theorem shortLink [Fintype 𝕜] : ShortLink 𝕜 := by
  intro E _ U S T p d h trim size dis con
  obtain ⟨J,link,cap⟩ := maximumLink U S T p dis con
  have exactCap := le_antisymm ((Sample.capacity_le U S T J).trans_eq size) cap
  have null : nullity (center U (S ∪ T)) J ≤ p := by
    rw [link.formula] at exactCap
    omega
  obtain ⟨Y,sub,small,bound⟩ := trim (S ∪ T) J link.off
  refine ⟨Y,small.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (Fintype.card_pos (α := 𝕜)) null)),?_⟩
  intro D away A sa at'
  have low := connects_capacity (free U D) S T Y A sa at'
  rw [Sample.retained_capacity U away,(link.subset sub).formula] at low
  rw [link.formula] at cap
  omega

end

section

namespace Sample

variable {E : Type} [Fintype E] {U : Space 𝕜 E} {W T S R : Set E} {p d h : ℕ}

theorem connects (linked : FullyLinked U T) (s : S ⊆ T) (r : R ⊆ T)
    (ls : p ≤ S.ncard) (lr : p ≤ R.ncard) : Connects U S R p := by
  intro A sub dis
  have left : S ⊆ T ∩ A := Set.subset_inter s sub
  have right : R ⊆ T \ A := fun i hi ↦ ⟨r hi,Set.disjoint_left.mp dis.symm hi⟩
  have order := linked A
  rw [Nat.card_coe_set_eq,Nat.card_coe_set_eq] at order
  exact (le_min (ls.trans (Set.ncard_le_ncard left)) (lr.trans (Set.ncard_le_ncard right))).trans order

/-- The link only depends on the partition induced on the sample, so the
same choice works for every cut inducing this partition. -/
theorem one [Fintype 𝕜] (trim : Trim U d h) (linked : FullyLinked U T) (w : W ⊆ T) (p : ℕ) (A : Set E) :
    ∃ J : Set E, J.ncard ≤ h * Fintype.card 𝕜^p ∧
      (A ⊆ W → p ≤ A.ncard → p ≤ (W \ A).ncard →
        ∀ D, Disjoint (W ∪ J) D → Connects (free U D) A (W \ A) (p-d)) := by
  by_cases ok : A ⊆ W ∧ p ≤ A.ncard ∧ p ≤ (W \ A).ncard
  · obtain ⟨S,sub,size⟩ := Set.exists_subset_card_eq ok.2.1
    have dis : Disjoint S (W \ A) := Set.disjoint_left.mpr fun _ hs h ↦ h.2 (sub hs)
    have con := connects linked (sub.trans (ok.1.trans w)) (Set.sdiff_subset.trans w)
      size.ge ok.2.2
    obtain ⟨J,small,keep⟩ := shortLink U S (W \ A) p d h trim size dis con
    refine ⟨J,small,fun _ _ _ D away X ax sep ↦ ?_⟩
    have inc : S ∪ (W \ A) ⊆ W := Set.union_subset (sub.trans ok.1) Set.sdiff_subset
    exact keep D (away.mono_left (Set.union_subset_union_left _ inc)) X (sub.trans ax) sep
  exact ⟨∅,by simp,fun a l r ↦ (ok ⟨a,l,r⟩).elim⟩

end Sample

theorem smallSample [Fintype 𝕜] : SmallSample 𝕜 := by
  intro E _ U T W p d h trim linked w size
  choose J small keep using Sample.one trim linked w p
  let part := fun A : Finset E ↦ (J (A : Set E)).toFinset
  let arena := W.toFinset.powerset.biUnion part
  let X := W ∪ (arena : Set E)
  have limit (A) (_ : A ∈ W.toFinset.powerset) : (part A).card ≤ h * Fintype.card 𝕜^p := by
    unfold part
    rw [Set.toFinset_card,← Nat.card_eq_fintype_card,Nat.card_coe_set_eq]
    exact small _
  have cost : arena.card ≤ 2^(6*p) * (h * Fintype.card 𝕜^p) := by
    refine (card_biUnion_le_card_mul _ _ _ limit).trans (Nat.mul_le_mul_right _ ?_)
    rw [card_powerset,Set.toFinset_card,← Nat.card_eq_fintype_card,Nat.card_coe_set_eq,size]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  refine ⟨X,?_,Set.subset_union_left,?_⟩
  · apply (Set.ncard_union_le _ _).trans
    rw [size,Set.ncard_coe_finset]
    exact Nat.add_le_add_left cost _
  intro A left right
  have sub : W ∩ A ⊆ W := Set.inter_subset_left
  have inc : J (W ∩ A) ⊆ (arena : Set E) := by
    intro i hi
    apply mem_biUnion.mpr
    refine ⟨(W ∩ A).toFinset,mem_powerset.mpr (Set.toFinset_subset_toFinset.mpr sub),?_⟩
    simpa [part] using hi
  have off : Disjoint (W ∪ J (W ∩ A)) Xᶜ :=
    Set.disjoint_left.mpr fun _ mem out ↦ out (Set.union_subset_union_right W inc mem)
  have diff : W \ (W ∩ A) = W \ A := by ext; simp
  apply keep (W ∩ A) sub left (by rwa [diff]) _ off A Set.inter_subset_right
  rw [diff]
  exact Set.disjoint_left.mpr fun _ a h ↦ h.2 a

end

section

variable {E : Type} [Fintype E] {U : Space 𝕜 E} {C W D : Set E}

/-- A free label cannot occur in a circuit. The other labels retain their
ranks, so the same set is a circuit before deletion. -/
theorem Circuit.of_free (h : Circuit (free U D) C) : Circuit U C ∧ Disjoint D C := by
  have sub : C ⊆ Dᶜ := Compression.circuit_sub (U := U) (by rwa [compl_compl])
  have dis : Disjoint C D := Set.disjoint_left.mpr fun _ hc ↦ sub hc
  refine ⟨⟨?_,?_⟩,dis.symm⟩
  · exact (Sample.retained U dis).symm.trans_lt h.dep
  · intro S strict
    exact (Sample.retained U (dis.mono_left strict.1)).symm.trans (h.minimal S strict)

theorem Balanced.free_loss {p k : ℕ} (bal : Balanced U W p k) (H : Set E) :
    Balanced (free U H) W p (k - H.ncard) := by
  intro A l r
  have loss := Padded.loss (dual U) H A
  rw [cutOrder_dual] at loss
  rw [free,cutOrder_dual]
  exact Nat.sub_le_iff_le_add.mpr ((bal A l r).trans loss)

theorem freshCircuit [Fintype 𝕜] : FreshCircuit 𝕜 := by
  intro d h a m
  let p := m^2 + a + d + 1
  let b := 3*p + 2^(6*p) * (h * Fintype.card 𝕜^p)
  refine ⟨b,?_⟩
  intro E _ U T H trim linked many used
  have enough : 3*p ≤ T.ncard := (Nat.le_add_right _ _).trans many
  obtain ⟨W,sub,size⟩ := Set.exists_subset_card_eq enough
  obtain ⟨X,small,_,bal⟩ := smallSample U T W p d h trim linked sub size
  have strong : Balanced (free (free U Xᶜ) H) W p (m^2 + 1) := by
    intro A l r
    have bound := bal.free_loss H A l r
    unfold p at bound
    omega
  obtain ⟨C,c,long⟩ := longCircuit _ W p m (by unfold p; omega) size.ge strong
  obtain ⟨kept,off⟩ := c.of_free
  have inside := Compression.circuit_sub kept
  exact ⟨C,kept.of_free.1,off,long,(Set.ncard_le_ncard inside).trans small⟩

end

section

variable {E : Type} [Fintype E] {U : Space 𝕜 E} {A B D Y S : Set E}

theorem basis_off (U : Space 𝕜 E) (D Y : Set E) :
    ∃ S ⊆ Yᶜ, Disjoint D S ∧ rk (center U D) S = S.ncard ∧
      rk (center U D) S = rk (center U D) Yᶜ := by
  obtain ⟨S,sub,off,span,add⟩ := rank_extend U D Yᶜ
  have x := Outside.pin_rank U D S
  have y := Outside.pin_rank U D Yᶜ
  rw [Set.union_comm] at x y
  exact ⟨S,sub,off,by omega,by omega⟩

theorem price_of_ind (U : Space 𝕜 E) (Y : Set E) (ind : rk U S = S.ncard) :
    nullity (center U Y) S = overlap U S Y := by
  have := Outside.pin_rank U Y S
  have := Capacity.subadd U S Y
  unfold nullity overlap
  omega

theorem basis_price (sub : S ⊆ Yᶜ) (rank : rk U S = rk U Yᶜ) :
    overlap U S Y = cutOrder U Y := by
  have up := rank_gain U Y sub
  have le := Linking.mono U (show S ∪ Y ⊆ Yᶜ ∪ Y from Set.union_subset_union sub Set.Subset.rfl)
  rw [← rank_cut,overlap_comm U Y Yᶜ]
  have eq : rk U (S ∪ Y) = rk U (Yᶜ ∪ Y) := by omega
  rw [overlap,overlap,eq,rank]

theorem seal_identity (U : Space 𝕜 E) (sub : B ⊆ Yᶜ) (ind : rk U B = B.ncard) :
    cutOrder (center U B) Y + nullity (center U Y) B = cutOrder U Y := by
  rw [price_of_ind U Y ind,← rank_cut,← rank_cut U,overlap_comm _ Y,overlap_comm U Y,
    overlap_pin,Set.union_eq_self_of_subset_left sub]

theorem sealCut [Fintype 𝕜] : Seal 𝕜 := by
  intro E _ U D Y d h trim _
  let V := center (dual U) D
  obtain ⟨S,sub,off,ind,span⟩ := basis_off (dual U) D Y
  have sep : Disjoint (D ∪ Y) S :=
    Set.disjoint_union_left.mpr ⟨off,Set.disjoint_left.mpr fun _ y s ↦ sub s y⟩
  obtain ⟨B,bs,small,keep⟩ := trim (D ∪ Y) S sep
  rw [center_union,price_of_ind _ Y ind,basis_price sub span] at small keep
  have bound : cutOrder V Y ≤ Y.ncard :=
    (cutOrder_le_finrank_project V Y).trans (Capacity.card V Y)
  refine ⟨B,sep.mono_right bs,small.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right
    (Fintype.card_pos (α := 𝕜)) bound)),?_⟩
  rw [free,cutOrder_dual,center_union]
  have eq := seal_identity V (bs.trans sub) (Capacity.sub_ind ind bs)
  change cutOrder (center V B) Y ≤ d
  change cutOrder V Y ≤ nullity (center V Y) B + d at keep
  omega

end

section

variable {E : Type} [Fintype E] {U : Space 𝕜 E} {P : Set (Set E)}
    {D B C : Set E} {d m : ℕ}

theorem Reserved.empty (U : Space 𝕜 E) (m d : ℕ) : Reserved U ∅ ∅ m d := by
  constructor
  · constructor <;> simp
  all_goals simp

/-- Further deletion cannot increase the order of an old cut. -/
theorem cut_free_union (U : Space 𝕜 E) (D B X : Set E) :
    cutOrder (free U (D ∪ B)) X ≤ cutOrder (free U D) X := by
  rw [free,free,cutOrder_dual,cutOrder_dual,center_union]
  exact Capacity.cut_pin _ _ _

theorem Reserved.extend (res : Reserved U P D m d) (c : Circuit U C)
    (away : Disjoint (D ∪ ⋃₀ P) C) (big : m < C.ncard)
    (off : Disjoint (D ∪ (C ∪ ⋃₀ P)) B)
    (joint : cutOrder (free U (D ∪ B)) (C ∪ ⋃₀ P) ≤ d) :
    Reserved U (insert C P) (D ∪ B) m d := by
  have old : Disjoint C (⋃₀ P) := away.symm.mono_right Set.subset_union_right
  have pair (A : Set E) (a : A ∈ P) := old.mono_right (Set.subset_sUnion_of_mem a)
  have sep : Disjoint D (C ∪ ⋃₀ P) := Set.disjoint_union_right.mpr
    ⟨away.mono_left Set.subset_union_left,res.off⟩
  constructor
  · constructor
    · rintro A (rfl|a)
      · exact c.nonempty
      exact res.nonempty A a
    rintro A (rfl|a) F (rfl|f) ne
    · exact (ne rfl).elim
    · exact pair F f
    · exact (pair A a).symm
    exact res.apart A a F f ne
  · rw [Set.sUnion_insert]
    exact Set.disjoint_union_left.mpr ⟨sep,off.symm.mono_right Set.subset_union_right⟩
  · rintro A (rfl|a)
    · exact c
    exact res.circuit A a
  · rintro A (rfl|a)
    · exact big
    exact res.big A a
  · rwa [Set.sUnion_insert]
  rintro A (eq|a)
  · subst A
    have diff : (C ∪ ⋃₀ P) \ (⋃₀ P) = C := by
      ext i
      have : i ∈ C → i ∉ ⋃₀ P := fun h ↦ Set.disjoint_left.mp old h
      simp only [Set.mem_sdiff,Set.mem_union]
      tauto
    have bound := cutOrder_diff_le (free U (D ∪ B)) (C ∪ ⋃₀ P) (⋃₀ P)
    rw [diff] at bound
    have prior := (cut_free_union U D B (⋃₀ P)).trans res.joint
    omega
  exact (cut_free_union U D B A).trans (res.localCut A a)

end

section

variable {E : Type} [Fintype E] {U : Space 𝕜 E} {P : Set (Set E)} {C D : Set E} {d h : ℕ}

/-- Each disjoint support supplies a coordinate outside the hull of the
coordinates already counted, as witnessed by the word on that support. -/
theorem Pieces.rank_bound (p : Pieces P) (W : Space 𝕜 E) (T : Set E)
    (hit : ∀ C ∈ P, ∃ e ∈ T ∩ C, ∃ x ∈ W, ∀ i, x i ≠ 0 ↔ i ∈ C) :
    P.ncard ≤ rk W (T ∩ ⋃₀ P) := by
  induction P, P.toFinite using Set.Finite.induction_on with
  | empty => simp
  | @insert C P fresh _ ih =>
    have old := ih (p.subset (Set.subset_insert _ _))
      (fun B b ↦ hit B (Set.mem_insert_of_mem _ b))
    have c : C ∈ insert C P := Set.mem_insert _ _
    obtain ⟨e,⟨et,ec⟩,x,hx,word⟩ := hit C c
    have live : e ∉ hull W (T ∩ ⋃₀ P) := by
      intro mem
      apply (word e).mpr ec
      refine (mem_hull W _ _).mp mem x ⟨hx,LinearMap.mem_ker.mpr ?_⟩
      funext i
      change x i = 0
      by_contra nz
      obtain ⟨B,b,ib⟩ := i.property.2
      exact Set.disjoint_left.mp (p.apart C c B (Set.mem_insert_of_mem _ b)
        (fun eq ↦ fresh (eq ▸ b))) ((word i).mp nz) ib
    have inc : insert e (T ∩ ⋃₀ P) ⊆ T ∩ ⋃₀ (insert C P) :=
      Set.insert_subset ⟨et,C,c,ec⟩ (Set.inter_subset_inter Set.Subset.rfl
        (Set.sUnion_mono (Set.subset_insert _ _)))
    have up : rk W (T ∩ ⋃₀ P) < rk W (insert e (T ∩ ⋃₀ P)) :=
      lt_of_le_of_ne (Linking.mono W (Set.subset_insert _ _)) (fun eq ↦ live eq.symm)
    rw [Set.ncard_insert_of_notMem fresh]
    exact old.trans_lt (up.trans_le (Linking.mono W inc))

theorem Reserved.meets [Fintype 𝕜] (r : Reserved U P D (h * Fintype.card 𝕜^(2*d+1)) d) (c : C ∈ P) :
    (thick (center (dual U) D) h ∩ C).Nonempty := by
  have off : Disjoint C D := r.off.symm.mono_left (Set.subset_sUnion_of_mem c)
  have diff : C \ D = C := Set.Subset.antisymm Set.sdiff_subset fun i hi ↦
    ⟨hi,Set.disjoint_left.mp off hi⟩
  have same : rk (free U D) C = rk U C := by
    rw [freeRank,diff,Set.disjoint_iff_inter_eq_empty.mp off,Set.ncard_empty,add_zero]
  have rank : rk (center (dual U) D) C ≤ 2*d + 1 := by
    have eq := cut_add_nullity (free U D) C
    have n : nullity (free U D) C = 1 := by
      rw [nullity,same]
      exact (r.circuit C c).nullity_eq
    rw [n,free,dual_dual] at eq
    rw [← eq]
    exact Nat.add_le_add_right (r.localCut C c) _
  by_contra miss
  have sub : C ⊆ C \ thick (center (dual U) D) h :=
    fun i hi ↦ ⟨hi,fun live ↦ miss ⟨i,live,hi⟩⟩
  exact (r.big C c).not_ge ((Set.ncard_le_ncard sub).trans
    ((coordinateCount _ _ _).trans (Nat.mul_le_mul_left h (Nat.pow_le_pow_right (Fintype.card_pos (α := 𝕜)) rank))))

theorem countReserved [Fintype 𝕜] : CountReserved 𝕜 := by
  intro E _ U P D d h thin r
  let W := center (dual U) D
  refine le_trans ?_ (thin D)
  refine (r.toPieces.rank_bound W (thick W h) ?_).trans (Linking.mono W Set.inter_subset_left)
  intro C c
  obtain ⟨e,he⟩ := r.meets c
  have dis : Disjoint C D := r.off.symm.mono_left (Set.subset_sUnion_of_mem c)
  have dep := (Dep.free_iff dis).mpr (r.circuit C c).dependency
  have word := dep.word
  rw [free,dual_dual] at word
  exact ⟨e,he,word⟩

end

section

theorem reserveMany [Fintype 𝕜] : ReserveMany 𝕜 := by
  intro d h m l
  induction l with
  | zero =>
    refine ⟨0,?_⟩
    intro E _ U T _ _ _ _
    exact ⟨∅,∅,Set.ncard_empty _,Reserved.empty U m d,by simp⟩
  | succ l ih =>
    obtain ⟨a,reserve⟩ := ih
    obtain ⟨b,fresh⟩ := freshCircuit (𝕜 := 𝕜) d h a m
    refine ⟨a + b + h * Fintype.card 𝕜^(a+b),?_⟩
    intro E _ U T trim opposite linked many
    obtain ⟨P,D,size,res,cost⟩ := reserve U T trim opposite linked (by omega)
    obtain ⟨C,c,away,long,small⟩ := fresh U T (D ∪ ⋃₀ P) trim linked (by omega) cost
    have new : C ∉ P := by
      intro mem
      obtain ⟨i,hi⟩ := c.nonempty
      exact Set.disjoint_left.mp away (.inr ⟨C,mem,hi⟩) hi
    have sep : Disjoint D (C ∪ ⋃₀ P) := Set.disjoint_union_right.mpr
      ⟨away.mono_left Set.subset_union_left,res.off⟩
    obtain ⟨B,off,price,joint⟩ := sealCut U D (C ∪ ⋃₀ P) d h opposite sep
    refine ⟨insert C P,D ∪ B,by rw [Set.ncard_insert_of_notMem new,size],
      res.extend c away long off joint,?_⟩
    have initial : (D ∪ (C ∪ ⋃₀ P)).ncard ≤ a + b := by
      rw [Set.union_comm C,← Set.union_assoc]
      exact (Set.ncard_union_le _ _).trans (Nat.add_le_add cost small)
    have used := (Set.ncard_le_ncard
      (show C ∪ ⋃₀ P ⊆ D ∪ (C ∪ ⋃₀ P) from Set.subset_union_right)).trans initial
    have limit := price.trans (Nat.mul_le_mul_left h (Nat.pow_le_pow_right (Fintype.card_pos (α := 𝕜)) used))
    rw [Set.sUnion_insert,Set.union_right_comm]
    exact (Set.ncard_union_le _ _).trans (Nat.add_le_add initial limit)

theorem forceBundle [Fintype 𝕜] : ForceBundle 𝕜 := by
  intro n l h hn hl hh
  obtain ⟨d,_,extract⟩ := longBundle (𝕜 := 𝕜) n l hn hl
  obtain ⟨b,reserve⟩ := reserveMany (𝕜 := 𝕜) d h (h * Fintype.card 𝕜^(2*d+1)) (d+1)
  refine ⟨b,?_⟩
  intro E _ U T excluded linked many
  by_cases thin : Thin U d h
  · by_cases other : Thin (dual U) d h
    · obtain ⟨P,D,num,r,_⟩ := reserve U T (trimming U d h thin)
        (trimming (dual U) d h other) linked many
      have := countReserved U P D d h thin r
      omega
    exact ⟨dual U,Or.inr rfl,extract _ h hh excluded.dual other⟩
  exact ⟨U,Or.inl rfl,extract _ h hh excluded thin⟩

end

end GroupOptimization.GeneralDeltaIP.Astra.Regular.FiniteGrid
