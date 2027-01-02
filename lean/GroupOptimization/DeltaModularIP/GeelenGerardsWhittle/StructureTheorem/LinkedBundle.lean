import GroupOptimization.DeltaModularIP.GeelenGerardsWhittle.StructureTheorem.Blocks

noncomputable section

/- The argument follows GGW (2007), Theorems 1.1 and 2.2.
All contractions are given by setting coordinates to zero. A restriction
can retain discarded positions as loops, or as free coordinates in the
dual. The two exclusions below are expressed by equality of projection
ranks with a binary representation of the grid.

The reduction to fully linked sets comes first. The density estimate
and the extraction of bundles give the inputs for the linking argument.
The last two steps are the selection of skew circuits and the density
contradiction from the two possible types of incidences. -/

namespace GroupOptimization.DeltaModularIP.Shared.geelenGerardsWhittle_aux_GGW

open Binary Module Function
open scoped Classical

variable {𝕜 : Type} [Field 𝕜]

open Finset Matrix
open Grid (FullyLinked)
open Grid (FullyLinked)

section

namespace Series

variable {E : Type} [Fintype E] {U V : Space 𝕜 E} {P : Set (Set E)} {h l : ℕ}

theorem select (sub : Binary.dual U ≤ V) (p : Bundle U P) (many : 3 ≤ P.ncard)
    (size : P.ncard = l+2) (detect : center (Binary.dual U) (thick V h) = ⊥) :
    ∃ Q ⊆ P, Q.ncard = l ∧ ∀ C ∈ Q, h ≤ C.ncard := by
  let short := {C : Set E | C.ncard < h}
  have one : (P ∩ short).Subsingleton := by
    rintro C ⟨c,sc⟩ D ⟨d,sd⟩
    by_contra ne
    obtain ⟨i,hit,hi⟩ := meets detect (p.pair C c D d ne)
      ((p.nonempty C c).mono Set.subset_union_left)
    rcases hit with ic | id
    · exact (not_lt.mpr (le_trans hi (Set.ncard_le_ncard (contains sub p many c ic)))) sc
    exact (not_lt.mpr (le_trans hi (Set.ncard_le_ncard (contains sub p many d id)))) sd
  have := Set.ncard_le_one_iff_subsingleton.mpr one
  have := Set.ncard_inter_add_ncard_sdiff_eq_ncard P short
  obtain ⟨Q,inc,num⟩ := Set.exists_subset_card_eq (show l ≤ (P \ short).ncard by omega)
  exact ⟨Q,inc.trans Set.sdiff_subset,num,fun _ m ↦ not_lt.mp (inc m).2⟩

theorem pin (V : Space 𝕜 E) (T : Set E) :
    ∃ I, rk V T ≤ rk (center V I) Set.univ ∧ center (center V I) T = ⊥ := by
  obtain ⟨I,_,_,full,add⟩ := rank_extend V T Set.univ
  rw [Set.union_univ,rank_univ] at full
  have dim := Padded.dimension V I
  have := Capacity.card V I
  have total := Padded.dimension V (T ∪ I)
  refine ⟨I,?_,Submodule.finrank_eq_zero.mp ?_⟩
  · rw [← rank_univ V] at dim full
    rw [← rank_univ (center V I)] at dim
    omega
  rw [← center_union,Set.union_comm]
  omega

theorem lift {D : Set E} (p : Bundle (free U D) P) (many : 3 ≤ P.ncard) : Bundle U P := by
  have dis := avoid p many
  refine ⟨p.toPieces, fun S sub dep ↦ p.whole S sub ((Dep.free_iff (dis.mono_left sub)).mpr dep),
    fun C c B b ne ↦ ?_⟩
  have sub := Set.union_subset (Set.subset_sUnion_of_mem c) (Set.subset_sUnion_of_mem b)
  exact (Dep.free_iff (dis.mono_left sub)).mp (p.pair C c B b ne)

end Series

variable [Fintype 𝕜]

theorem longBundle : LongBundle 𝕜 := by
  intro n l hn hl
  obtain ⟨d,hd,extract⟩ := bundleExtraction (𝕜 := 𝕜) n (l+2) hn (by omega)
  refine ⟨d,hd,?_⟩
  intro E _ U h _ exc fail
  obtain ⟨D,big⟩ := not_forall.mp fail
  let V := center (Binary.dual U) D
  obtain ⟨I,keep,detect⟩ := Series.pin V (thick V h)
  let W := free U (D ∪ I)
  have eq : Binary.dual W = center V I := by
    unfold W V
    rw [free,dual_dual,center_union]
  have high : d ≤ nullity W Set.univ := by
    rw [nullity_univ,eq]
    exact (lt_of_not_ge big).le.trans keep
  obtain ⟨P,size,p⟩ := extract W (paddedExclusion n U (D ∪ I) exc).2 high
  have many : 3 ≤ P.ncard := by omega
  have sub : Binary.dual W ≤ V := eq.trans_le inf_le_left
  rw [← eq] at detect
  obtain ⟨Q,inc,num,long⟩ := Series.select sub p many size detect
  have lifted := Series.lift p many
  exact ⟨Q,num,lifted.subset inc,long⟩

end

section

variable [Fintype 𝕜]

/-- Each surviving coordinate labels a linear functional on the projection.
No functional labels more than the allowed number of coordinates. -/
theorem coordinateCount : CoordinateCount 𝕜 := by
  intro E _ V S h
  let W := project V S
  let col (i : E) : W →ₗ[𝕜] 𝕜 :=
    if hi : i ∈ S then (LinearMap.proj (⟨i,hi⟩ : S)).comp W.subtype else 0
  let _ := Fintype.ofInjective (fun f : W →ₗ[𝕜] 𝕜 ↦ (f : W → 𝕜))
    DFunLike.coe_injective
  let Y := S \ thick V h
  by_contra! bad
  have size : (univ : Finset (W →ₗ[𝕜] 𝕜)).card * h < Y.toFinset.card := by
    rw [card_univ,Module.card_eq_pow_finrank (K := 𝕜) (V := W →ₗ[𝕜] 𝕜),
      Module.finrank_linearMap,Module.finrank_self,mul_one,mul_comm,
      Set.toFinset_card,← Nat.card_eq_fintype_card (α := ↥Y),Nat.card_coe_set_eq]
    exact bad
  obtain ⟨f,_,many⟩ := exists_lt_card_fiber_of_mul_lt_card_of_maps_to
    (f := col) (fun _ _ ↦ mem_univ _) size
  obtain ⟨e,he⟩ := card_pos.mp ((Nat.zero_le _).trans_lt many)
  obtain ⟨ey,eq⟩ := mem_filter.mp he
  have live : e ∈ Y := Set.mem_toFinset.mp ey
  apply live.2
  change h ≤ (copies V e).ncard
  rw [← Nat.card_coe_set_eq,Nat.card_eq_fintype_card,← Set.toFinset_card]
  refine many.le.trans (card_le_card ?_)
  intro i hi
  obtain ⟨iy,same⟩ := mem_filter.mp hi
  have inside : i ∈ Y := Set.mem_toFinset.mp iy
  have agree := same.trans eq.symm
  simp only [col,dite_eq_left inside.1,dite_eq_left live.1] at agree
  apply Set.mem_toFinset.mpr
  intro x hx
  exact DFunLike.congr_fun agree ⟨_,mem_project.mpr ⟨x,hx,rfl⟩⟩

/-- The nullity added by the free labels equals their dual rank after
pinning everything outside the two sets. -/
theorem projectedNullity : ProjectedNullity 𝕜 := by
  intro E _ U A S dis
  have full := nullity_add_dual_rank U (A ∪ S)
  have base := nullity_add_dual_rank U A
  have pin := Outside.pin_rank U A S
  rw [Set.union_comm] at pin
  have dualPin := Outside.pin_rank (Binary.dual U) (A ∪ S)ᶜ S
  have eq : S ∪ (A ∪ S)ᶜ = Aᶜ := by
    ext i
    have : i ∈ A → i ∈ S → False := fun a s ↦ Set.disjoint_left.mp dis a s
    simp only [Set.mem_union,Set.mem_compl_iff]
    tauto
  rw [eq] at dualPin
  have := Capacity.card U A
  have := Capacity.card U (A ∪ S)
  unfold nullity at base full ⊢
  rw [Set.ncard_union_eq dis] at full
  omega

theorem nullity_loss {E : Type} [Fintype E] (U : Space 𝕜 E) {A S Y : Set E}
    (dis : Disjoint A S) (sub : Y ⊆ S) :
    nullity (center U A) S = nullity (center U A) Y +
      rk (center (Binary.dual U) (A ∪ S)ᶜ) (S \ Y) := by
  rw [projectedNullity U A S dis,projectedNullity U A Y (dis.mono_right sub)]
  have outside : (A ∪ Y)ᶜ = (A ∪ S)ᶜ ∪ (S \ Y) := by
    ext i
    have : i ∈ A → i ∈ S → False := fun a s ↦ Set.disjoint_left.mp dis a s
    have le : i ∈ Y → i ∈ S := fun iy ↦ sub iy
    simp only [Set.mem_union,Set.mem_compl_iff,Set.mem_sdiff]
    tauto
  rw [outside,center_union,Outside.pin_rank _ (S \ Y) Y,Set.union_sdiff_cancel sub]

theorem trimming : Trimming 𝕜 := by
  intro E _ U d h thin A S dis
  let V := center (Binary.dual U) (A ∪ S)ᶜ
  let Y := S \ thick V h
  have sub : Y ⊆ S := Set.sdiff_subset
  refine ⟨Y,sub,?_,?_⟩
  · rw [projectedNullity U A S dis]
    exact coordinateCount V S h
  rw [nullity_loss U dis sub]
  have small : S \ Y ⊆ thick V h := by
    rintro i ⟨hi,off⟩
    by_contra short
    exact off ⟨hi,short⟩
  exact Nat.add_le_add_left ((Linking.mono V small).trans (thin _)) _

end

section

variable {E : Type} [Fintype E] {U : Space 𝕜 E} {A B W S : Set E} {p k : ℕ}

omit [Fintype E] in
theorem rank_cut (U : Space 𝕜 E) (A : Set E) :
    overlap U A Aᶜ = cutOrder U A := by
  rw [overlap,Set.union_compl_self,rank_univ]
  rfl

theorem cut_add_nullity (U : Space 𝕜 E) (A : Set E) :
    cutOrder U A + nullity U A = rk (Binary.dual U) A := by
  rw [← rank_cut,overlap_add_nullity]

theorem find_circuit (h : rk U S < S.ncard) : ∃ C ⊆ S, Circuit U C := by
  let F := {C | C ⊆ S ∧ rk U C < C.ncard}
  obtain ⟨C,⟨sub,dep⟩,minC⟩ :=
    Set.exists_min_image F Set.ncard F.toFinite ⟨S,Set.Subset.rfl,h⟩
  refine ⟨C,sub,dep,fun D d ↦ le_antisymm (Capacity.card _ _) ?_⟩
  exact le_of_not_gt fun bad ↦ (Set.ncard_lt_ncard d).not_ge (minC D ⟨d.1.trans sub,bad⟩)

theorem ConnectedPart.longest (h : ConnectedPart U A) (big : 2 ≤ A.ncard) :
    ∃ C ⊆ A, Circuit U C ∧ 2 ≤ C.ncard ∧
      ∀ D ⊆ A, Circuit U D → D.ncard ≤ C.ncard := by
  obtain ⟨x,xA⟩ := (Set.ncard_pos A.toFinite).mp (by omega)
  have s := Set.singleton_subset_iff.mpr xA
  have one := Set.ncard_singleton x
  have pos := h.2 {x} ⟨s,fun le ↦ by have := Set.ncard_le_ncard le; omega⟩ ⟨x,rfl⟩
  have le := Linking.mono (Binary.dual U) s
  rw [← cut_add_nullity,← cut_add_nullity,h.1] at le
  obtain ⟨D,d,c⟩ := find_circuit (U := U) (S := A) (by unfold nullity at le; omega)
  let F := {C | C ⊆ A ∧ Circuit U C}
  obtain ⟨C,⟨sub,circ⟩,maxC⟩ :=
    Set.exists_max_image F Set.ncard F.toFinite ⟨D,d,c⟩
  refine ⟨C,sub,circ,?_,fun B b i ↦ maxC B ⟨b,i⟩⟩
  by_contra! small
  have cp := h.2 C ⟨sub,fun le ↦ by have := Set.ncard_le_ncard le; omega⟩ circ.nonempty
  have rank : cutOrder U C ≤ rk U C := cutOrder_le_finrank_project _ _
  have := circ.dep
  omega

theorem Balanced.majority (bal : Balanced U W p k) (kp : 0 < k) (many : 3*p ≤ W.ncard)
    (cut : cutOrder U S = 0) (large : p ≤ (W ∩ S).ncard) :
    2*p < (W ∩ S).ncard := by
  have eq := Set.ncard_inter_add_ncard_sdiff_eq_ncard W S
  by_contra! no
  have := bal S large (by omega)
  omega

theorem Balanced.component (bal : Balanced U W p k) (kp : 0 < k) (many : 3*p ≤ W.ncard)
    (cut : cutOrder U A = 0) (large : p ≤ (W ∩ A).ncard) :
    ∃ B ⊆ A, ConnectedPart U B ∧ 2*p < (W ∩ B).ncard := by
  let F := {B | B ⊆ A ∧ cutOrder U B = 0 ∧ p ≤ (W ∩ B).ncard}
  obtain ⟨B,⟨sub,zero,big⟩,least⟩ :=
    Set.exists_min_image F Set.ncard F.toFinite ⟨A,Set.Subset.rfl,cut,large⟩
  have high := bal.majority kp many zero big
  refine ⟨B,sub,⟨zero,?_⟩,high⟩
  intro S ss ne
  by_contra! bad
  have low : (W ∩ S).ncard < p := lt_of_not_ge fun count ↦
    (Set.ncard_lt_ncard ss).not_ge
      (least S ⟨ss.1.trans sub,Nat.eq_zero_of_le_zero bad,count⟩)
  have z : cutOrder U (B \ S) = 0 := by
    have := cutOrder_diff_le U B S
    omega
  have count : p ≤ (W ∩ (B \ S)).ncard := by
    have eq := Set.ncard_inter_add_ncard_sdiff_eq_ncard (W ∩ B) S
    rw [Set.inter_assoc,Set.inter_eq_right.mpr ss.1] at eq
    have : W ∩ (B \ S) = (W ∩ B) \ S := by ext; simp; tauto
    rw [this]
    omega
  have strict : B \ S ⊂ B := by
    obtain ⟨x,xS⟩ := ne
    exact ⟨Set.sdiff_subset,fun le ↦ (le (ss.1 xS)).2 xS⟩
  exact (Set.ncard_lt_ncard strict).not_ge (least _ ⟨strict.1.trans sub,z,count⟩)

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

variable [Fintype 𝕜]

theorem sealCut : Seal 𝕜 := by
  intro E _ U D Y d h trim _
  let V := center (Binary.dual U) D
  obtain ⟨S,sub,off,ind,span⟩ := basis_off (Binary.dual U) D Y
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

namespace Join

variable {E : Type} [Fintype E] {U : Space 𝕜 E} {J D A S : Set E}

theorem minimal (low : rk U A < A.ncard) : ∃ J ⊆ A, Circuit U J := by
  let choices := {J : Set E | J ⊆ A ∧ rk U J < J.ncard}
  obtain ⟨J,⟨sub,dep⟩,least⟩ := Set.exists_min_image choices Set.ncard choices.toFinite
    ⟨A,Set.Subset.rfl,low⟩
  refine ⟨J,sub,dep,fun S strict ↦ le_antisymm (Capacity.card U S) ?_⟩
  by_contra! bad
  exact (Set.ncard_lt_ncard strict).not_ge (least S ⟨strict.1.trans sub,bad⟩)

variable [Fintype 𝕜]

theorem no_dep (ind : rk U D = D.ncard) (sub : S ⊆ D) (dep : Dep U S) : S = ∅ := by
  rcases S.eq_empty_or_nonempty with rfl|ne
  · rfl
  obtain ⟨C,cs,circ⟩ := dep.exists_circuit ne
  exact (circ.dep.ne (Capacity.sub_ind ind (cs.trans sub))).elim

end Join
end

/- GGW (2007), Lemma 8.2. Join two skew circuits across an independent
link. The coefficients on either terminal may be adjusted by a multiple
of its circuit dependency. -/
section

variable [Fintype 𝕜] {E : Type} [Fintype E] {U : Space 𝕜 E} {J A C F S : Set E}

omit [Fintype 𝕜] in
/-- In the support of a dependency each coordinate is spanned by the others. -/
theorem Dep.spans (d : Dep U S) (i : E) (hi : i ∈ S) :
    rk U (S \ {i}) = rk U S := by
  obtain ⟨x,hx,supp⟩ := d.word
  have h : i ∈ hull U (S \ {i}) := by
    rw [mem_hull]
    intro y hy
    have eq := mem_dual.mp hx _ hy.1
    rw [dotProduct,Finset.sum_eq_single i] at eq
    · exact (mul_eq_zero.mp eq).resolve_right ((supp i).mpr hi)
    · intro j _ ne
      by_cases hj : j ∈ S
      · rw [(mem_center_iff.mp hy).2 j ⟨hj,ne⟩,zero_mul]
      rw [not_ne_iff.mp (mt (supp j).mp hj),mul_zero]
    simp
  change rk U (insert i (S \ {i})) = _ at h
  rwa [Set.insert_sdiff_singleton,Set.insert_eq_of_mem hi,eq_comm] at h

omit [Fintype 𝕜] in
theorem Dep.of_nullity (d : Dep U S) (one : nullity U S = 1) : Circuit U S := by
  unfold nullity at one
  refine ⟨by omega,?_⟩
  intro T sub
  obtain ⟨i,hi,out⟩ := Set.not_subset.mp sub.2
  have ind : rk U (S \ {i}) = (S \ {i}).ncard := by
    rw [d.spans i hi,Set.ncard_sdiff_singleton_of_mem hi]
    omega
  exact Capacity.sub_ind ind (fun j hj ↦ ⟨sub.1 hj,fun h ↦ out ((show j = i from h) ▸ hj)⟩)

namespace Join

theorem adjust (c : Circuit U C) (off : Disjoint J (C ∪ F))
    (ne : J.Nonempty) (skew : rk U (F ∪ J) = rk U F + J.ncard)
    {x : E → 𝕜} (hx : x ∈ Binary.dual U) (live : ∀ i ∈ J, x i ≠ 0)
    (sub : ∀ i, x i ≠ 0 → i ∈ J ∪ (C ∪ F)) :
    ∃ y ∈ Binary.dual U, (∀ i ∉ C, y i = x i) ∧ activeOn C y ⊂ C ∧
      C.ncard ≤ 2 * (activeOn C y).ncard := by
  obtain ⟨u,hu,eq⟩ := c.dependency.word
  let z (e : E) := x - (x e / u e) • u
  have ok (e) : z e ∈ Binary.dual U := (Binary.dual U).sub_mem hx ((Binary.dual U).smul_mem _ hu)
  have same (e i) (hi : i ∉ C) : z e i = x i := by
    have h := not_ne_iff.mp (mt (eq i).mp hi)
    simp [z,h]
  have strict (e) (he : e ∈ C) : activeOn C (z e) ⊂ C :=
    ⟨fun _ h ↦ h.1,fun all ↦ (all he).2 (by simp [z,div_mul_cancel₀ _ ((eq e).mpr he)])⟩
  obtain ⟨a,ha⟩ := c.nonempty
  by_cases big : C.ncard ≤ 2 * (activeOn C (z a)).ncard
  · exact ⟨_,ok a,same a,strict a ha,big⟩
  have nonempty : (activeOn C (z a)).Nonempty := by
    by_contra empty
    have dep : Dep (center U F) J := by
      refine ⟨Fᶜ.indicator (z a),PanelDuality.dual_center.mpr ⟨_,ok a,fun i hi ↦
        (Set.indicator_of_mem (Set.mem_compl hi) _).symm⟩,?_⟩
      ext i
      simp only [activeOn,Set.mem_ofPred_eq,Set.mem_univ,true_and]
      constructor
      · intro nz
        have out : i ∉ F := fun h ↦ nz (Set.indicator_of_notMem (not_not.mpr h) _)
        rw [Set.indicator_of_mem (Set.mem_compl out)] at nz
        have miss : i ∉ C := fun h ↦ empty ⟨i,h,nz⟩
        rw [same a i miss] at nz
        exact (sub i nz).resolve_right (fun hit ↦ hit.elim miss out)
      intro hi
      have away := Set.disjoint_left.mp off hi
      rw [Set.indicator_of_mem (Set.mem_compl (show i ∉ F from fun h ↦ away (.inr h))),
        same a i (fun h ↦ away (.inl h))]
      exact live i hi
    have r := Outside.pin_rank U F J
    rw [Set.union_comm] at r
    exact ne.ne_empty (no_dep (D := J) (by omega) Set.Subset.rfl dep)
  obtain ⟨b,hb,nz⟩ := nonempty
  refine ⟨_,ok b,same b,strict b hb,?_⟩
  have le : C \ activeOn C (z a) ⊆ activeOn C (z b) := by
    rintro i ⟨hi,miss⟩
    refine ⟨hi,fun zero ↦ nz ?_⟩
    have zi : z a i = 0 := by_contra fun ne ↦ miss ⟨hi,ne⟩
    have coeff := mul_right_cancel₀ ((eq i).mpr hi)
      ((sub_eq_zero.mp zi).symm.trans (sub_eq_zero.mp zero) :
        x a / u a * u i = x b / u b * u i)
    simp [z,coeff,div_mul_cancel₀ _ ((eq b).mpr hb)]
  have := Set.ncard_le_ncard le
  have h := Set.ncard_inter_add_ncard_sdiff_eq_ncard C (activeOn C (z a))
  rw [Set.inter_eq_right.mpr (show activeOn C (z a) ⊆ C from fun _ h ↦ h.1)] at h
  omega

end Join

theorem joinCircuits : JoinCircuits 𝕜 := by
  intro E _ U C F c f dis zero con
  obtain ⟨H,link,cap⟩ := maximumLink U C F 1 dis con
  rw [link.formula,zero,nullity] at cap
  obtain ⟨J,jh,circ⟩ := Join.minimal
    (show rk (center U (C ∪ F)) H < H.ncard by omega)
  have links := link.subset jh
  have off := links.off.symm
  obtain ⟨D,sub,d⟩ := circ.dependency.unpin off
  obtain ⟨x,hx,sx⟩ := d.word
  obtain ⟨y,hy,ey,pc,lc⟩ := Join.adjust c off circ.nonempty links.right hx
    (fun i hi ↦ (sx i).mpr (.inl hi))
    (fun i h ↦ ((sx i).mp h).imp_right (@sub i))
  obtain ⟨z,hz,ez,pf,lf⟩ := Join.adjust f (by rw [Set.union_comm F C]; exact off)
    circ.nonempty links.left hy
    (fun i hi ↦ (ey i (fun h ↦ Set.disjoint_left.mp off hi (.inl h))).trans_ne
      ((sx i).mpr (.inl hi))) (by
        intro i hi
        by_cases mem : i ∈ C
        · exact .inr (.inr mem)
        rw [ey i mem] at hi
        exact ((sx i).mp hi).imp_right (fun h ↦ (sub h).elim Or.inr Or.inl))
  let B := activeOn C y ∪ activeOn F z
  have bs : B ⊆ C ∪ F := Set.union_subset_union pc.1 pf.1
  have dep : Dep U (J ∪ B) := by
    refine ⟨z,hz,?_⟩
    ext i
    simp only [B,activeOn,Set.mem_ofPred_eq,Set.mem_univ,true_and,Set.mem_union]
    by_cases hc : i ∈ C
    · have miss := Set.disjoint_left.mp dis hc
      have nj : i ∉ J := fun h ↦ Set.disjoint_left.mp off h (.inl hc)
      simp [ez i miss,miss,hc,nj]
    by_cases hf : i ∈ F
    · have nj : i ∉ J := fun h ↦ Set.disjoint_left.mp off h (.inr hf)
      simp [hc,hf,nj]
    have nd : i ∉ D := fun h ↦ (sub h).elim hc hf
    simp [ez i hf,ey i hc,sx,hc,hf,nd]
  have sep := dis.mono pc.1 pf.1
  have ind : rk U B = B.ncard := by
    have smaller := Nat.eq_zero_of_le_zero ((overlap_mono U pc.1 pf.1).trans_eq zero)
    have eq := (overlap_zero_iff _ _ _).mp smaller
    rw [c.minimal _ pc,f.minimal _ pf,← Set.ncard_union_eq sep] at eq
    exact eq
  have g : Circuit U (J ∪ B) := by
    apply dep.of_nullity
    have h := rank_gain U J bs
    rw [Set.union_comm B,Set.union_comm (C ∪ F),← Outside.pin_rank U (C ∪ F) J] at h
    have n := circ.card_eq
    have p := (dep.exists_circuit (circ.nonempty.mono Set.subset_union_left))
    obtain ⟨R,r,cr⟩ := p
    have loss := nullity_mono U r
    rw [cr.nullity_eq] at loss
    unfold nullity at loss ⊢
    rw [Set.ncard_union_eq (off.mono_right bs)] at loss ⊢
    omega
  refine ⟨J ∪ B,g,?_,?_⟩
  · obtain ⟨i,hi⟩ := (Set.ncard_pos (activeOn C y).toFinite).mp
      (show 0 < (activeOn C y).ncard by have := c.dep; omega)
    exact ⟨i,.inr (.inl hi),hi.1⟩
  rw [Set.ncard_union_eq (off.mono_right bs)]
  unfold B
  rw [Set.ncard_union_eq sep]
  have := circ.dep
  omega

end

section

variable {E : Type} [Fintype E] {U : Space 𝕜 E} {A C : Set E}

theorem Circuit.inside (h : Circuit U C) (zero : cutOrder U A = 0)
    (hit : (C ∩ A).Nonempty) : C ⊆ A := by
  by_contra miss
  have both : overlap U A Aᶜ = 0 := by
    apply (overlap_zero_iff U _ _).mpr
    have cut : cutOrder U A + Module.finrank 𝕜 U = rk U A + rk U Aᶜ :=
      cutOrder_add_finrank U A
    rw [Set.union_compl_self, rank_univ, ← cut, zero, zero_add]
  have split : C ∩ A ∪ C \ A = C := Set.inter_union_sdiff _ _
  have add := (overlap_zero_iff U (C ∩ A) (C \ A)).mp
    (Nat.eq_zero_of_le_zero ((overlap_mono U Set.inter_subset_right
      (show C \ A ⊆ Aᶜ from fun _ m ↦ m.2)).trans_eq both))
  have ss : C ∩ A ⊂ C :=
    ⟨Set.inter_subset_left,fun sub ↦ miss (sub.trans Set.inter_subset_right)⟩
  obtain ⟨i,hi,ha⟩ := hit
  have st : C \ A ⊂ C := ⟨Set.sdiff_subset,fun sub ↦ (sub hi).2 ha⟩
  rw [split,h.minimal _ ss,h.minimal _ st,Set.ncard_inter_add_ncard_sdiff_eq_ncard] at add
  exact h.dep.ne add

variable [Fintype 𝕜]

theorem liftCircuit : LiftCircuit 𝕜 := by
  intro E _ U D F circ dis
  obtain ⟨B,sub,_,span,ind⟩ := rank_extend U ∅ D
  rw [Set.empty_union,Set.empty_union] at span
  rw [Set.empty_union,rank_empty,zero_add] at ind
  have eq (S : Set E) (sf : S ⊆ F) :
      nullity U (S ∪ B) = nullity (center U D) S := by
    have dim := Outside.pin_rank U D S
    have up := rank_gain U S sub
    rw [Set.union_comm D,Set.union_comm B] at up
    have lo := Linking.mono U (Set.union_subset_union_right S sub)
    unfold nullity
    rw [Set.ncard_union_eq (dis.symm.mono sf sub)]
    omega
  let family := {C | C ⊆ F ∪ B ∧ rk U C < C.ncard}
  have dep : F ∪ B ∈ family := by
    have loss := eq F Set.Subset.rfl
    rw [circ.nullity_eq,nullity] at loss
    exact ⟨Set.Subset.rfl,by omega⟩
  obtain ⟨C,⟨inc,lt⟩,least⟩ := Set.exists_min_image family Set.ncard family.toFinite ⟨_,dep⟩
  refine ⟨C,⟨lt,?_⟩,?_,inc.trans (Set.union_subset_union_right _ sub)⟩
  · intro S ss
    exact le_antisymm (Capacity.card U S) (le_of_not_gt fun bad ↦
      (Set.ncard_lt_ncard ss).not_ge (least S ⟨ss.1.trans inc,bad⟩))
  by_contra miss
  have ss : C ∩ F ⊂ F :=
    ⟨Set.inter_subset_right,fun incl ↦ miss (incl.trans Set.inter_subset_left)⟩
  have mono := nullity_mono U (show C ⊆ C ∩ F ∪ B from
    fun _ hc ↦ (inc hc).imp_left fun hf ↦ ⟨hc,hf⟩)
  rw [eq _ ss.1,nullity,nullity,circ.minimal _ ss] at mono
  omega

end

section

variable {E : Type} [Fintype E] {U : Space 𝕜 E} {A C F : Set E}

private theorem off_pins (circ : Circuit (center U C) F) (large : 2 ≤ F.ncard) :
    Disjoint C F := by
  apply Set.disjoint_left.mpr
  intro i hi hf
  have ss : {i} ⊂ F := by
    refine ⟨Set.singleton_subset_iff.mpr hf,fun sub ↦ ?_⟩
    have := Set.ncard_le_ncard sub
    rw [Set.ncard_singleton] at this
    omega
  have rank := circ.minimal _ ss
  have pin := Outside.pin_rank U C {i}
  rw [Set.union_eq_self_of_subset_left (Set.singleton_subset_iff.mpr hi),rank,
    Set.ncard_singleton] at pin
  omega

private theorem linked (part : ConnectedPart U A) (cs : C ⊆ A) (fs : F ⊆ A)
    (left : C.Nonempty) (right : F.Nonempty) : Connects U C F 1 := by
  intro S sub dis
  obtain ⟨i,hi⟩ := right
  have ss : S ∩ A ⊂ A :=
    ⟨Set.inter_subset_right,fun le ↦ Set.disjoint_left.mp dis (le (fs hi)).1 hi⟩
  have pos := part.2 _ ss (left.mono (Set.subset_inter sub cs))
  have bd := cutOrder_inter_le U S A
  rw [part.1] at bd
  omega

variable [Fintype 𝕜]

theorem shorter_of_join (join : JoinCircuits 𝕜) : Shorter 𝕜 := by
  intro E _ U C A part cs circ two longest F fs quo
  by_contra! large
  have dis := off_pins quo (two.trans large)
  obtain ⟨D,cycle,inc,sub⟩ := liftCircuit U C F quo dis
  have bound := longest D (sub.trans (Set.union_subset fs cs)) cycle
  have eq : F = D := Set.eq_of_subset_of_ncard_le inc (bound.trans large)
  have old : Circuit U F := eq.symm ▸ cycle
  have zero : overlap U C F = 0 := by
    apply (overlap_zero_iff _ _ _).mpr
    rw [Set.union_comm, ← Outside.pin_rank]
    have := old.card_eq
    have := quo.card_eq
    omega
  obtain ⟨G,g,hit,long⟩ := join U C F circ old dis zero
    (linked part cs fs circ.nonempty old.nonempty)
  have gs := g.inside part.1 (hit.mono (Set.inter_subset_inter_right G cs))
  have := longest G gs g
  omega

end

section

variable [Fintype 𝕜]

theorem shorter : Shorter 𝕜 := shorter_of_join joinCircuits

variable {E : Type} [Fintype E] {U : Space 𝕜 E} {W A : Set E} {p : ℕ}

theorem Balanced.long (hp : 1 ≤ p) (many : 3*p ≤ W.ncard) (a : ℕ)
    (bal : Balanced U W p (a^2 + 1)) (zero : cutOrder U A = 0)
    (large : p ≤ (W ∩ A).ncard) : ∃ C ⊆ A, Circuit U C ∧ a < C.ncard := by
  induction a generalizing U A with
  | zero =>
    obtain ⟨B,sub,conn,high⟩ := bal.component (by omega) many zero large
    have := Set.ncard_le_ncard (Set.inter_subset_right (s := W) (t := B))
    obtain ⟨C,c,circ,two,_⟩ := conn.longest (by omega)
    exact ⟨C,c.trans sub,circ,by omega⟩
  | succ a ih =>
    obtain ⟨B,sub,conn,high⟩ := bal.component (by omega) many zero large
    have := Set.ncard_le_ncard (Set.inter_subset_right (s := W) (t := B))
    obtain ⟨C,c,circ,two,best⟩ := conn.longest (by omega)
    by_cases gt : a+1 < C.ncard
    · exact ⟨C,c.trans sub,circ,gt⟩
    have next : Balanced (center U C) W p (a^2+1) := by
      intro S l r
      have loss := Padded.loss U C S
      have le := bal S l r
      rw [add_sq,one_pow,mul_one] at le
      omega
    have z := Nat.eq_zero_of_le_zero ((Capacity.cut_pin U C B).trans_eq conn.1)
    obtain ⟨F,f,cycle,long⟩ := ih next z (by omega)
    have := shorter U C B conn c circ two best F f cycle
    omega

theorem longCircuit : LongCircuit 𝕜 := by
  intro E _ U W p a hp many bal
  obtain ⟨C,_,circ,high⟩ := bal.long hp many a (cutOrder_univ _) (by rw [Set.inter_univ]; omega)
  exact ⟨C,circ,high⟩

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
  have loss := Padded.loss (Binary.dual U) H A
  rw [cutOrder_dual] at loss
  rw [free,cutOrder_dual]
  exact Nat.sub_le_iff_le_add.mpr ((bal A l r).trans loss)

variable [Fintype 𝕜]

theorem freshCircuit : FreshCircuit 𝕜 := by
  intro d h a m
  let p := m^2 + a + d + 1
  let b := 3*p + 2^(6*p) * (h * Fintype.card 𝕜 ^ p)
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

variable [Fintype 𝕜]

theorem Reserved.meets (r : Reserved U P D (h * Fintype.card 𝕜 ^ (2*d+1)) d) (c : C ∈ P) :
    (thick (center (Binary.dual U) D) h ∩ C).Nonempty := by
  have off : Disjoint C D := r.off.symm.mono_left (Set.subset_sUnion_of_mem c)
  have diff : C \ D = C := Set.Subset.antisymm Set.sdiff_subset fun i hi ↦
    ⟨hi,Set.disjoint_left.mp off hi⟩
  have same : rk (free U D) C = rk U C := by
    rw [freeRank,diff,Set.disjoint_iff_inter_eq_empty.mp off,Set.ncard_empty,add_zero]
  have rank : rk (center (Binary.dual U) D) C ≤ 2*d + 1 := by
    have eq := cut_add_nullity (free U D) C
    have n : nullity (free U D) C = 1 := by
      rw [nullity,same]
      exact (r.circuit C c).nullity_eq
    rw [n,free,dual_dual] at eq
    rw [← eq]
    exact Nat.add_le_add_right (r.localCut C c) _
  by_contra miss
  have sub : C ⊆ C \ thick (center (Binary.dual U) D) h :=
    fun i hi ↦ ⟨hi,fun live ↦ miss ⟨i,live,hi⟩⟩
  exact (r.big C c).not_ge ((Set.ncard_le_ncard sub).trans
    ((coordinateCount _ _ _).trans (Nat.mul_le_mul_left h (Nat.pow_le_pow_right Fintype.card_pos rank))))

theorem countReserved : CountReserved 𝕜 := by
  intro E _ U P D d h thin r
  let W := center (Binary.dual U) D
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

variable [Fintype 𝕜]

theorem reserveMany : ReserveMany 𝕜 := by
  intro d h m l
  induction l with
  | zero =>
    refine ⟨0,?_⟩
    intro E _ U T _ _ _ _
    exact ⟨∅,∅,Set.ncard_empty _,Reserved.empty U m d,by simp⟩
  | succ l ih =>
    obtain ⟨a,reserve⟩ := ih
    obtain ⟨b,fresh⟩ := freshCircuit (𝕜 := 𝕜) d h a m
    refine ⟨a + b + h * Fintype.card 𝕜 ^ (a+b),?_⟩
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
    have limit := price.trans (Nat.mul_le_mul_left h (Nat.pow_le_pow_right Fintype.card_pos used))
    rw [Set.sUnion_insert,Set.union_right_comm]
    exact (Set.ncard_union_le _ _).trans (Nat.add_le_add initial limit)

theorem forceBundle : ForceBundle 𝕜 := by
  intro n l h hn hl hh
  obtain ⟨d,_,extract⟩ := longBundle (𝕜 := 𝕜) n l hn hl
  obtain ⟨b,reserve⟩ := reserveMany (𝕜 := 𝕜) d h (h * Fintype.card 𝕜 ^ (2*d+1)) (d+1)
  refine ⟨b,?_⟩
  intro E _ U T excluded linked many
  by_cases thin : Thin U d h
  · by_cases other : Thin (Binary.dual U) d h
    · obtain ⟨P,D,num,r,_⟩ := reserve U T (trimming U d h thin)
        (trimming (Binary.dual U) d h other) linked many
      have := countReserved U P D d h thin r
      omega
    exact ⟨Binary.dual U,Or.inr rfl,extract _ h hh excluded.dual other⟩
  exact ⟨U,Or.inl rfl,extract _ h hh excluded thin⟩

end

/- GGW (2007), Lemmas 4.7–4.10, 6.1 and 8.1. Select in two
passes. The first pass gives a serial order, the second gives
linkage even after contracting all other members of the family. -/

section

variable [Fintype 𝕜]

variable {E : Type}

def ExactLink (𝕜 : Type) [Field 𝕜] [Fintype 𝕜] : Prop :=
  ∀ {E : Type} [Fintype E] (U : Space 𝕜 E) (S T : Set E) (k : ℕ),
    Disjoint S T → overlap U S T ≤ k → Connects U S T k →
    ∃ J : Set E, LinkingSet U S T J ∧ capacity U S T J = k

def Keep (U : Space 𝕜 E) (S T J : Set E) (k : ℕ) :=
  ∃ X ⊆ S, ∃ Y ⊆ T, X.ncard = k ∧ Y.ncard = k ∧
    let W := center U ((S \ X) ∪ (T \ Y))
    LinkingSet W X Y J ∧ capacity W X Y J = k ∧ Connects W X Y k

def KeepLink (𝕜 : Type) [Field 𝕜] [Fintype 𝕜] : Prop :=
  ∀ {E : Type} [Fintype E] (U : Space 𝕜 E) (S T J : Set E) (k : ℕ),
    Disjoint S T → rk U (S ∪ T) = (S ∪ T).ncard →
    LinkingSet U S T J → capacity U S T J = k → Keep U S T J k

def PinShrink (𝕜 : Type) [Field 𝕜] [Fintype 𝕜] : Prop :=
  ∀ {E : Type} [Fintype E] (U : Space 𝕜 E) (S T : Set E) (k : ℕ),
    Disjoint S T → rk U (S ∪ T) = (S ∪ T).ncard → Connects U S T k →
    ∃ J : Set E, LinkingSet U S T J ∧ capacity U S T J = k ∧ Keep U S T J k

end

section

variable [Fintype 𝕜]

variable {E : Type}

/-- Earlier pins are kept on the ground set as zeros. -/
def PairTest (U : Space 𝕜 E) (Y C D : Set E) (k : ℕ) : Prop :=
  Connects (center U (Y \ (C ∪ D))) C D k

def TestShrink (𝕜 : Type) [Field 𝕜] [Fintype 𝕜] : Prop :=
  ∀ {E : Type} [Fintype E] (U : Space 𝕜 E) (C D : Set E) (t : ℕ),
    Disjoint C D → nullity U (C ∪ D) ≤ 2 → Connects U C D (t+2) →
      ∃ X ⊆ C, ∃ Y ⊆ D, ∃ I ⊆ C ∪ D,
        X.ncard = t ∧ Y.ncard = t ∧ Connects (center U I) X Y t ∧
        center (center U I) (X ∪ Y) = center U (C ∪ D)

def PreserveOne (𝕜 : Type) [Field 𝕜] [Fintype 𝕜] : Prop :=
  ∀ n b : ℕ, 4 ≤ n → 1 ≤ b → ∃ t : ℕ, b ≤ t ∧
    ∀ u : ℕ, 2 ≤ u → ∃ h : ℕ, u ≤ h ∧
    ∀ {E : Type} [Fintype E] (U : Space 𝕜 E) (C D Z : Set E),
      OmitBoth n U → Disjoint C D → Disjoint (C ∪ D) Z →
      nullity U (C ∪ D) ≤ 2 → Connects U C D t →
      h ≤ nullity (center U (C ∪ D)) Z →
      ∃ S ⊆ Z, u ≤ nullity (center U (C ∪ D)) S ∧ Connects (center U S) C D b

/-- A set of ordered pairs. This avoids choosing representatives of
unordered pairs. -/
def tests (P : Set (Set E)) := {p : Set E × Set E | p.1 ∈ P ∧ p.2 ∈ P ∧ p.1 ≠ p.2}

def TestPair (𝕜 : Type) [Field 𝕜] [Fintype 𝕜] : Prop :=
  ∀ {E : Type} [Fintype E] (U : Space 𝕜 E) (P : Set (Set E)) (C D : Set E),
    Direct U P → (C,D) ∈ tests P →
    let A := (⋃₀ P) \ (C ∪ D)
    (A = ⋃₀ (P \ {C,D})) ∧ nullity (center U A) (C ∪ D) = 2 ∧
      overlap (center U A) C D = 0

def PreserveMany (𝕜 : Type) [Field 𝕜] [Fintype 𝕜] : Prop :=
  ∀ n b : ℕ, 4 ≤ n → 1 ≤ b → ∃ t : ℕ, b ≤ t ∧
    ∀ p u : ℕ, 2 ≤ u → ∃ h : ℕ, u ≤ h ∧
    ∀ {E : Type} [Fintype E] (U : Space 𝕜 E) (P : Set (Set E)) (K : Set (Set E × Set E))
      (Z : Set E), OmitBoth n U → Direct U P → K ⊆ tests P → K.ncard = p →
      Disjoint (⋃₀ P) Z → (∀ q ∈ K, PairTest U (⋃₀ P) q.1 q.2 t) →
      h ≤ nullity (center U (⋃₀ P)) Z →
      ∃ S ⊆ Z, u ≤ nullity (center U (⋃₀ P)) S ∧
        ∀ q ∈ K, PairTest (center U S) (⋃₀ P) q.1 q.2 b

end

section

variable [Fintype 𝕜]

variable {E : Type}

/-- Coordinates outside Y in its span, with independent images on
each endpoint after quotienting out all the other summands. -/
structure PairColumns (U : Space 𝕜 E) (Y C D L : Set E) : Prop where
  off : Disjoint Y L
  span : L ⊆ hull U Y
  first : rk (center U (Y \ C)) L = L.ncard
  last : rk (center U (Y \ D)) L = L.ncard

def MakeLink (𝕜 : Type) [Field 𝕜] [Fintype 𝕜] : Prop :=
  ∀ {E : Type} [Fintype E] (U : Space 𝕜 E) (P : Set (Set E)) (C D : Set E) (k : ℕ),
    Direct U P → (C,D) ∈ tests P → PairTest U (⋃₀ P) C D k →
    ∃ J : Set E, Disjoint (⋃₀ P) J ∧ k ≤ nullity (center U (⋃₀ P)) J ∧
      rk (center U ((⋃₀ P) \ C)) J = J.ncard ∧ rk (center U ((⋃₀ P) \ D)) J = J.ncard

def ChooseColumns (𝕜 : Type) [Field 𝕜] [Fintype 𝕜] : Prop :=
  ∀ {E : Type} [Fintype E] (U : Space 𝕜 E) (Y C D J : Set E) (c : ℕ),
    Disjoint Y J → c ≤ nullity (center U Y) J →
    rk (center U (Y \ C)) J = J.ncard → rk (center U (Y \ D)) J = J.ncard →
    ∃ B ⊆ J, ∃ L ⊆ J, overlap U B Y = 0 ∧ L.ncard = c ∧
      PairColumns (center U B) Y C D L

def KeepColumns (𝕜 : Type) [Field 𝕜] [Fintype 𝕜] : Prop :=
  ∀ {E : Type} [Fintype E] (U : Space 𝕜 E) (P : Set (Set E)) (B : Set E),
    Direct U P → overlap U B (⋃₀ P) = 0 →
    Direct (center U B) P ∧ ∀ C D L : Set E,
      PairColumns U (⋃₀ P) C D L → PairColumns (center U B) (⋃₀ P) C D L

structure Assigned (U : Space 𝕜 E) (Y : Set E) (K : Set (Set E × Set E))
    (L : Set E × Set E → Set E) (c : ℕ) : Prop where
  cols : ∀ q ∈ K, PairColumns U Y q.1 q.2 (L q)
  size : ∀ q ∈ K, (L q).ncard = c
  apart : ∀ p ∈ K, ∀ q ∈ K, p ≠ q → Disjoint (L p) (L q)

def AssignPairs (𝕜 : Type) [Field 𝕜] [Fintype 𝕜] : Prop :=
  ∀ n c p s : ℕ, 4 ≤ n → 2 ≤ c → ∃ h : ℕ, 1 ≤ h ∧
    ∀ {E : Type} [Fintype E] (U : Space 𝕜 E) (P : Set (Set E)) (K : Set (Set E × Set E))
      (D : Set E), OmitBoth n U → Direct U P → K ⊆ tests P → K.ncard = p →
      D.ncard ≤ s → (∀ q ∈ K, PairTest U (⋃₀ P) q.1 q.2 h) →
      ∃ B L, overlap U B (⋃₀ P) = 0 ∧ Assigned (center U B) (⋃₀ P) K L c ∧
        ∀ q ∈ K, Disjoint (L q) D

def AllPairs (𝕜 : Type) [Field 𝕜] [Fintype 𝕜] : Prop :=
  ∀ n c m : ℕ, 4 ≤ n → 2 ≤ c → ∃ h : ℕ, 1 ≤ h ∧
    ∀ {E : Type} [Fintype E] (U : Space 𝕜 E) (P : Set (Set E)),
      OmitBoth n U → Direct U P → P.ncard = m → PairLinks U P h →
      ∃ (V : Space 𝕜 E) (L : Set E × Set E → Set E), OmitBoth n V ∧ Direct V P ∧ Assigned V (⋃₀ P) (tests P) L c

end

section

variable [Fintype 𝕜]

variable {E : Type} [Fintype E]

/-- All positions remain in the ground type. Both the contracted and
deleted positions are given independent free coordinates. -/
def cleared (U : Space 𝕜 E) (J D : Set E) := free (center U J) (J ∪ D)

def ordinary (X Y : Set E) (P : Set (Set E)) := (X ∪ Y ∪ ⋃₀ P)ᶜ

def Collectible (U : Space 𝕜 E) (X Y : Set E) (P : Set (Set E)) (b d : ℕ) : Prop :=
  ∃ Q ⊆ P, Q.ncard = d ∧ Connects (center U (⋃₀ Q)) X Y b

structure LinkedBundle (U : Space 𝕜 E) (X Y : Set E) (P : Set (Set E)) (t : ℕ) : Prop where
  sep : Disjoint X Y
  left : X.ncard = t
  right : Y.ncard = t
  link : Connects U X Y t
  bundle : Bundle U P
  off : Disjoint (X ∪ Y) (⋃₀ P)

structure Prepared (U : Space 𝕜 E) (X Y : Set E) (P : Set (Set E)) (t : ℕ) : Prop
    extends LinkedBundle U X Y P t where
  pin : ∀ e ∈ ⋃₀ P, ¬ Connects (center U {e}) X Y t
  drop : ∀ e ∈ ordinary X Y P, Connects (free U {e}) X Y t →
    rk U {e}ᶜ < rk U Set.univ

def ClearLaws (𝕜 : Type) [Field 𝕜] [Fintype 𝕜] : Prop :=
  ∀ {E : Type} [Fintype E] (U : Space 𝕜 E) (J D : Set E),
    (Disjoint J D → center (free U D) J = free (center U J) D) ∧
    (∀ S, cutOrder (cleared U J D) S = cutOrder (free (center U J) D) S) ∧
    (∀ e ∈ J ∪ D, rk (cleared U J D) {e}ᶜ < rk (cleared U J D) Set.univ)

def Prepare (𝕜 : Type) [Field 𝕜] [Fintype 𝕜] : Prop :=
  ∀ {E : Type} [Fintype E] (n t b d : ℕ) (U : Space 𝕜 E) (X Y : Set E) (P : Set (Set E)),
    b ≤ t → OmitBoth n U → LinkedBundle U X Y P t → ¬ Collectible U X Y P b d →
    ∃ (V : Space 𝕜 E) (Q : Set (Set E)), OmitBoth n V ∧ Prepared V X Y Q t ∧
      P.ncard < Q.ncard + d ∧ ¬ Collectible V X Y Q b d

end

section

variable [Fintype 𝕜]

variable {E : Type}

def Tight (U : Space 𝕜 E) (S T : Set E) (k : ℕ) (A : Set E) :=
  S ⊆ A ∧ Disjoint A T ∧ cutOrder U A = k

def PairedCuts (U : Space 𝕜 E) (S T : Set E) (k : ℕ) (e : E) :=
  ∃ A : Set E, e ∉ A ∧ Tight U S T k A ∧ Tight U S T k (insert e A)

def prefixSet (S T : Set E) (f : E → ℕ) (i : ℕ) :=
  S ∪ {e | e ∉ S ∪ T ∧ f e < i}

def OrderedCuts (U : Space 𝕜 E) (S T : Set E) (k : ℕ) :=
  ∃ f : E → ℕ, Set.InjOn f (S ∪ T)ᶜ ∧ ∀ i, Tight U S T k (prefixSet S T f i)

def TightStep (𝕜 : Type) [Field 𝕜] [Fintype 𝕜] : Prop :=
  ∀ {E : Type} [Fintype E] (U : Space 𝕜 E) (S T : Set E) (k : ℕ) (e : E),
    Disjoint S T → Connects U S T k → e ∉ S ∪ T →
    (¬ Connects (center U {e}) S T k ∨ ¬ Connects (free U {e}) S T k) →
    PairedCuts U S T k e

def ChainCuts (𝕜 : Type) [Field 𝕜] [Fintype 𝕜] : Prop :=
  ∀ {E : Type} [Fintype E] (U : Space 𝕜 E) (S T : Set E) (k : ℕ),
    Disjoint S T → Connects U S T k →
    (S ∪ T)ᶜ.Nonempty → (∀ e ∉ S ∪ T, PairedCuts U S T k e) → OrderedCuts U S T k

def PaddedOrder (𝕜 : Type) [Field 𝕜] [Fintype 𝕜] : Prop :=
  ∀ {E : Type} [Fintype E] (U : Space 𝕜 E) (S T : Set E) (k : ℕ),
    Disjoint S T → Connects U S T k → S.ncard = k → T.ncard = k →
    (∀ e ∉ S ∪ T, cutOrder U {e} = 0 ∨
      ¬ Connects (center U {e}) S T k ∨ ¬ Connects (free U {e}) S T k) →
      OrderedCuts U S T k

end

section

variable [Fintype 𝕜]

variable {E : Type}

def Spans (U : Space 𝕜 E) (S : Set E) := rk U S = rk U Set.univ

def IsBasis (U : Space 𝕜 E) (S : Set E) := rk U S = S.ncard ∧ Spans U S

structure BasisOrder [Fintype E] (U : Space 𝕜 E) (X Y : Set E) (P : Set (Set E)) (t : ℕ)
    (f : E → ℕ) : Prop extends LinkedBundle U X Y P t where
  first : IsBasis U (X ∪ ordinary X Y P)
  last : IsBasis U (Y ∪ ordinary X Y P)
  inj : Set.InjOn f (X ∪ Y)ᶜ
  tight : ∀ i, Tight U X Y t (prefixSet X Y f i)

def PrepareOrder (𝕜 : Type) [Field 𝕜] [Fintype 𝕜] : Prop :=
  ∀ {E : Type} [Fintype E] (U : Space 𝕜 E) (X Y : Set E) (P : Set (Set E)) (t : ℕ),
    Prepared U X Y P t → ∃ f, BasisOrder U X Y P t f

def SpanPrefix (𝕜 : Type) [Field 𝕜] [Fintype 𝕜] : Prop :=
  ∀ {E : Type} [Fintype E] (U : Space 𝕜 E) (X Y : Set E) (P : Set (Set E)) (t : ℕ) (f : E → ℕ),
    BasisOrder U X Y P t f → ∀ i,
    let S := prefixSet X Y f i
    let R := ordinary X Y P
    S ⊆ hull U (X ∪ (R ∩ S)) ∧ Sᶜ ⊆ hull U (Y ∪ (R \ S))

end

section

variable [Fintype 𝕜]

def SelectionStep (𝕜 : Type) [Field 𝕜] [Fintype 𝕜] : Prop :=
  ∀ n b d : ℕ, 4 ≤ n → 1 ≤ b → 3 ≤ d →
    ∃ t r : ℕ, b ≤ t ∧ d ≤ r ∧
    ∀ {E : Type} [Fintype E] (U : Space 𝕜 E) (C A : Set E) (P : Set (Set E)),
      OmitBoth n U → Disjoint C A → A.ncard = t → Connects U C A t →
      Bundle U P → Disjoint (C ∪ A) (⋃₀ P) → r ≤ P.ncard →
      ∃ Q ⊆ P, ∃ B ⊆ A, Q.ncard = d ∧ B.ncard = b ∧
        Connects (center U (⋃₀ Q)) C B B.ncard

def FirstPass (𝕜 : Type) [Field 𝕜] [Fintype 𝕜] : Prop :=
  ∀ n b l : ℕ, 4 ≤ n → 1 ≤ b →
    ∃ t r : ℕ, b ≤ t ∧ 3 ≤ r ∧
    ∀ {E : Type} [Fintype E] (U : Space 𝕜 E) (A : Set E) (P : Set (Set E)),
      OmitBoth n U → A.ncard = t → Bundle U P → r ≤ P.ncard → CommonLinks U P A →
      ∃ R ∈ P, ∃ Q ⊆ P \ {R}, ∃ B ⊆ A, Q.ncard = l ∧ B.ncard = b ∧
        Direct (center U R) Q ∧ SerialLinks (center U R) Q B

def SecondPass (𝕜 : Type) [Field 𝕜] [Fintype 𝕜] : Prop :=
  ∀ n b l : ℕ, 4 ≤ n → 1 ≤ b →
    ∃ t r : ℕ, b ≤ t ∧ 3 ≤ r ∧
    ∀ {E : Type} [Fintype E] (U : Space 𝕜 E) (A : Set E) (P : Set (Set E)),
      OmitBoth n U → A.ncard = t → Direct U P → r ≤ P.ncard → SerialLinks U P A →
      ∃ Q ⊆ P, ∃ B ⊆ A, Q.ncard = l ∧ B.ncard = b ∧ Direct U Q ∧ AllLinks U Q B

def PairSelection (𝕜 : Type) [Field 𝕜] [Fintype 𝕜] : Prop :=
  ∀ {E : Type} [Fintype E] (U : Space 𝕜 E) (A : Set E) (P : Set (Set E)) (h : ℕ),
    Direct U P → AllLinks U P A → 2*h ≤ A.ncard → PairLinks U P h

def PassReduction (𝕜 : Type) [Field 𝕜] [Fintype 𝕜] : Prop := WholeStrands 𝕜 → FirstPass 𝕜 ∧ SecondPass 𝕜

def CircuitReduction (𝕜 : Type) [Field 𝕜] [Fintype 𝕜] : Prop := WholeStrands 𝕜 → NoCircuitFamily 𝕜 → LinkedBound 𝕜

end

section

variable {E : Type} {U : Space 𝕜 E} {S T X Y : Set E} {g : ℕ}

theorem Connects.symm (h : Connects U S T g) : Connects U T S g := by
  intro A sub dis
  rw [← cutOrder_compl]
  exact h Aᶜ (fun _ hx hit ↦ Set.disjoint_left.mp dis hit hx)
    (Set.disjoint_left.mpr fun _ off ht ↦ off (sub ht))

theorem Connects.mono (h : Connects U S T g) (left : S ⊆ X) (right : T ⊆ Y) :
    Connects U X Y g :=
  fun A sub dis ↦ h A (left.trans sub) (dis.mono_right right)

variable [Fintype E]

/-- Moving the terminals on the near side to the far side bounds how
many were already on the far side. -/
private theorem far (h : Connects U S X X.ncard) (sep : Disjoint S X)
    {A : Set E} (sub : S ⊆ A) : (X \ A).ncard ≤ cutOrder U A := by
  have low := h (A \ (X ∩ A))
    (fun _ hs ↦ ⟨sub hs,fun hit ↦ Set.disjoint_left.mp sep hs hit.1⟩)
    (Set.disjoint_left.mpr fun _ hx hit ↦ hx.2 ⟨hit,hx.1⟩)
  have upper := (cutOrder_diff_le U A (X ∩ A)).trans
    (Nat.add_le_add_left (Grid.Many.order_le U _) _)
  have count := Set.ncard_inter_add_ncard_sdiff_eq_ncard X A
  omega

theorem sharedTerminal : SharedTerminal 𝕜 := by
  intro E _ U S T X g _ sep size left right A sub dis
  obtain ⟨sx,tx⟩ := Set.disjoint_union_left.mp sep
  have l := far left sx sub
  have r := far right tx (show T ⊆ Aᶜ from fun _ ht ha ↦ Set.disjoint_left.mp dis ha ht)
  rw [cutOrder_compl,Set.sdiff_compl] at r
  have count := Set.ncard_inter_add_ncard_sdiff_eq_ncard X A
  omega

end

section

private theorem enlarge {E : Type} [Fintype E] {U : Space 𝕜 E} {S T X : Set E} {g : ℕ}
    (sep : Disjoint S T) (linked : Connects U S T g) (sub : X ⊆ S)
    (ok : Connects U X T X.ncard) (small : X.ncard < g) :
    ∃ x ∈ S, x ∉ X ∧ Connects U (insert x X) T (X.ncard + 1) := by
  let cuts := {A : Set E | X ⊆ A ∧ Disjoint A T ∧ cutOrder U A ≤ X.ncard}
  have start : X ∈ cuts := ⟨Set.Subset.rfl,sep.mono_left sub,Grid.Many.order_le _ _⟩
  obtain ⟨A,⟨xa,at',low⟩,big⟩ := Set.exists_max_image cuts Set.ncard cuts.toFinite ⟨_,start⟩
  have missing : ¬ S ⊆ A := fun sa ↦ small.not_ge ((linked _ sa at').trans low)
  obtain ⟨x,hx,off⟩ := Set.not_subset.mp missing
  refine ⟨x,hx,fun h ↦ off (xa h),?_⟩
  intro B incl bt
  by_contra! fail
  have xb := (Set.subset_insert x X).trans incl
  have inter := ok (A ∩ B) (Set.subset_inter xa xb) (at'.mono_left Set.inter_subset_left)
  have sm := cutOrder_submodular U A B
  have good : A ∪ B ∈ cuts := ⟨xa.trans Set.subset_union_left,
    Set.disjoint_union_left.mpr ⟨at',bt⟩,by omega⟩
  have eq := Set.eq_of_subset_of_ncard_le Set.subset_union_left (big _ good)
  exact off (eq.ge (.inr (incl (Set.mem_insert x X))))

theorem shrink : Shrink 𝕜 := by
  intro E _ U S T g sep linked
  let choices := {X : Set E | X ⊆ S ∧ X.ncard ≤ g ∧ Connects U X T X.ncard}
  have empty : ∅ ∈ choices := ⟨Set.empty_subset _,by simp,fun _ _ _ ↦ by simp⟩
  obtain ⟨X,⟨sub,le,ok⟩,best⟩ :=
    Set.exists_max_image choices Set.ncard choices.toFinite ⟨_,empty⟩
  rcases le.eq_or_lt with eq|lt
  · exact ⟨X,sub,eq,eq ▸ ok⟩
  obtain ⟨x,hx,off,more⟩ := enlarge sep linked sub ok lt
  have count := Set.ncard_insert_of_notMem off
  have good : insert x X ∈ choices :=
    ⟨Set.insert_subset hx sub,count.trans_le lt,by rwa [count]⟩
  have := best _ good
  omega

end

section

variable {E : Type} [Fintype E] {U : Space 𝕜 E} {X Y A B C D R : Set E}
    {P Q : Set (Set E)} {k : ℕ}

theorem Connects.fewer (h : Connects (center U B) X Y k) (sub : A ⊆ B) :
    Connects (center U A) X Y k := by
  have eq : center (center U A) B = center U B := by
    rw [← center_union,Set.union_eq_self_of_subset_left sub]
  rw [← eq] at h
  exact h.unpin

variable [Fintype 𝕜]

theorem selectionStep_of_whole (whole : WholeStrands 𝕜) : SelectionStep 𝕜 := by
  intro n b d hn hb hd
  obtain ⟨t,bt,next⟩ := whole n b hn hb
  obtain ⟨r,dr,use⟩ := next d hd
  refine ⟨t,r,bt,dr,?_⟩
  intro E _ U C A P exc dis _ link bundle off many
  obtain ⟨Q,sub,count,after⟩ := use U C A P exc dis link bundle off many
  obtain ⟨B,inside,size,good⟩ := shrink _ _ _ b dis.symm after.symm
  exact ⟨Q,sub,B,inside,count,size,by rw [size]; exact good.symm⟩

theorem pairSelection : PairSelection 𝕜 := by
  intro E _ U A P h dir link size C c D d ne
  let Q := P \ {C,D}
  have off : Disjoint (C ∪ D) A := link.1.mono_left
    (Set.union_subset (Set.subset_sUnion_of_mem c) (Set.subset_sUnion_of_mem d))
  refine sharedTerminal _ C D A h (dir.apart C c D d ne) off (by omega) ?_ ?_
  · exact (link.2 C c).fewer (Set.sUnion_mono (show Q ⊆ P \ {C} from
      fun _ hx ↦ ⟨hx.1,fun eq ↦ hx.2 (.inl eq)⟩))
  · exact (link.2 D d).fewer (Set.sUnion_mono (show Q ⊆ P \ {D} from
      fun _ hx ↦ ⟨hx.1,fun eq ↦ hx.2 (.inr eq)⟩))

omit [Fintype 𝕜] in
theorem SerialLinks.append (h : SerialLinks U P A) (new : C ∉ P) (dis : Disjoint C A)
    (ready : Connects (center U (⋃₀ P)) C A A.ncard) :
    SerialLinks U (insert C P) A := by
  obtain ⟨off,f,inj,links⟩ := h
  let k := Finset.univ.sup f + 1
  let g (D : Set E) := if D = C then k else f D
  have lt (D : Set E) : f D < k :=
    Nat.lt_succ_of_le (Finset.le_sup (f := f) (Finset.mem_univ D))
  have old (D : Set E) (d : D ∈ P) : g D = f D :=
    by simp [g,show D ≠ C from fun eq ↦ new (eq ▸ d)]
  have top : g C = k := by simp [g]
  refine ⟨by rw [Set.sUnion_insert]; exact Set.disjoint_union_left.mpr ⟨dis,off⟩,g,?_,?_⟩
  · rintro D (rfl|d) F (rfl|a) eq
    · rfl
    · rw [top,old F a] at eq
      exact ((lt F).ne eq.symm).elim
    · rw [top,old D d] at eq
      exact ((lt D).ne eq).elim
    · rw [old D d,old F a] at eq
      exact inj d a eq
  rintro D (rfl|d)
  · refine ready.fewer (Set.sUnion_mono ?_)
    rintro F ⟨(rfl|a),small⟩
    · exact (lt_irrefl _ small).elim
    exact a
  refine (links D d).fewer (Set.sUnion_mono ?_)
  rintro F ⟨(rfl|a),small⟩
  · rw [top,old D d] at small
    exact (lt_asymm small (lt D)).elim
  rw [old D d,old F a] at small
  exact ⟨a,small⟩

end

section

variable {E : Type} [Fintype E] {U : Space 𝕜 E} {Y D S B J L : Set E}
    {P : Set (Set E)} {K : Set (Set E × Set E)} {p : Set E × Set E}
    {M : Set E × Set E → Set E} {n b c h t s : ℕ}

theorem avoid_nullity (U : Space 𝕜 E) (J D : Set E) :
    nullity U J ≤ nullity U (J \ D) + D.ncard := by
  have rank := Linking.mono U (show J \ D ⊆ J from Set.sdiff_subset)
  have eq := Set.ncard_inter_add_ncard_sdiff_eq_ncard J D
  have small := Set.ncard_le_ncard (Set.inter_subset_right (s := J) (t := D))
  unfold nullity
  omega

omit [Fintype E] in
theorem Assigned.insert (rest : Assigned U Y (K \ {p}) M c)
    (new : PairColumns U Y p.1 p.2 L) (num : L.ncard = c) (sep : Disjoint L D)
    (avoid : ∀ q ∈ K \ {p}, Disjoint (M q) (D ∪ L)) :
    ∃ N, Assigned U Y K N c ∧ ∀ q ∈ K, Disjoint (N q) D := by
  let N := fun q ↦ if q = p then L else M q
  have value : N p = L := by simp [N]
  have other (q) (ne : q ≠ p) : N q = M q := by simp [N,ne]
  refine ⟨N,⟨?_,?_,?_⟩,?_⟩
  · intro q mem
    by_cases eq : q = p
    · rwa [eq,value]
    rw [other _ eq]
    exact rest.cols _ ⟨mem,eq⟩
  · intro q mem
    by_cases eq : q = p
    · rwa [eq,value]
    rw [other _ eq]
    exact rest.size _ ⟨mem,eq⟩
  · intro q mem r inside ne
    by_cases e : q = p
    · have diff := ne.symm.trans_eq e
      rw [e,value,other _ diff]
      exact ((avoid r ⟨inside,diff⟩).mono_right Set.subset_union_right).symm
    rw [other _ e]
    by_cases f : r = p
    · rw [f,value]
      exact (avoid q ⟨mem,e⟩).mono_right Set.subset_union_right
    rw [other _ f]
    exact rest.apart q ⟨mem,e⟩ r ⟨inside,f⟩ ne
  intro q mem
  by_cases eq : q = p
  · rwa [eq,value]
  rw [other _ eq]
  exact (avoid q ⟨mem,eq⟩).mono_right Set.subset_union_left

omit [Fintype E] in
theorem PairTest.lower {C F : Set E} (h : PairTest U Y C F t) (le : b ≤ t) :
    PairTest U Y C F b := fun _ x y ↦ le.trans (h _ x y)

end

section

variable {E : Type} [Fintype E] {U : Space 𝕜 E} {X Y J D F : Set E} {P : Set (Set E)} {t : ℕ}

theorem cleared_empty (U : Space 𝕜 E) : cleared U ∅ ∅ = U := by
  have z (V : Space 𝕜 E) : center V ∅ = V := by
    ext x
    simp [mem_center_iff]
  rw [cleared,free,Set.empty_union,z,z,dual_dual]

variable [Fintype 𝕜]

theorem cleared_pin (laws : ClearLaws 𝕜) (U : Space 𝕜 E) (off : Disjoint F (J ∪ D)) (S : Set E) :
    cutOrder (cleared U (J ∪ F) D) S = cutOrder (center (cleared U J D) F) S := by
  have eq : cleared U (J ∪ F) D = cleared U (J ∪ F) (J ∪ D) := by
    unfold cleared
    rw [← Set.union_assoc (J ∪ F) J D,
      Set.union_eq_self_of_subset_right Set.subset_union_left]
  rw [eq,(laws U (J ∪ F) (J ∪ D)).2.1,cleared,(laws (center U J) F (J ∪ D)).1 off,
    center_union]

theorem LinkedBundle.shorten_at (net : LinkedBundle U X Y P t)
    (pins : J ⊆ ⋃₀ P) (delete : D ⊆ ordinary X Y P)
    (link : Connects (cleared U J D) X Y t) :
    LinkedBundle (cleared U J D) X Y (shorten P J) t := by
  obtain ⟨b,labels,_⟩ := pinBundle U P J net.bundle pins
  have dis : Disjoint (⋃₀ (shorten P J)) (J ∪ D) := by
    rw [labels]
    exact Set.disjoint_left.mpr fun _ hx h ↦ h.elim hx.2
      (fun hd ↦ delete hd (.inr hx.1))
  refine ⟨net.sep,net.left,net.right,link,deleteBundle _ _ _ b dis,?_⟩
  rw [labels]
  exact net.off.mono_right Set.sdiff_subset

end

section

variable {E : Type} [Fintype E] (U : Space 𝕜 E)

theorem free_union (D B : Set E) : free U (D ∪ B) = free (free U D) B := by
  simp only [free,dual_dual,center_union]

namespace Clearing

theorem membership {x : E → 𝕜} {D : Set E} :
    x ∈ free U D ↔ ∃ y ∈ U, ∀ i ∉ D, y i = x i := by
  rw [free,PanelDuality.dual_center,dual_dual]

theorem commute {J D : Set E} (dis : Disjoint J D) :
    center (free U D) J = free (center U J) D := by
  ext x
  rw [mem_center_iff,membership,membership]
  constructor
  · rintro ⟨⟨y,hy,same⟩,zero⟩
    refine ⟨y,mem_center_iff.mpr ⟨hy,?_⟩,same⟩
    intro i hi
    exact (same i (Set.disjoint_left.mp dis hi)).trans (zero i hi)
  rintro ⟨y,hy,same⟩
  obtain ⟨mem,zero⟩ := mem_center_iff.mp hy
  refine ⟨⟨y,mem,same⟩,fun i hi ↦ ?_⟩
  exact (same i (Set.disjoint_left.mp dis hi)).symm.trans (zero i hi)

theorem rank (J D S : Set E) :
    rk (cleared U J D) S = rk (free (center U J) D) S + ((J \ D) ∩ S).ncard := by
  have join : (S \ (J ∪ D)) ∪ J = (S \ D) ∪ J := by
    ext i
    simp only [Set.mem_union,Set.mem_sdiff]
    tauto
  have same : rk (center U J) (S \ (J ∪ D)) = rk (center U J) (S \ D) := by
    apply Nat.add_right_cancel (m := rk U J)
    rw [Outside.pin_rank,Outside.pin_rank,join]
  have split : S ∩ (J ∪ D) = (S ∩ D) ∪ (J \ D) ∩ S := by
    ext i
    simp only [Set.mem_union,Set.mem_sdiff,Set.mem_inter_iff]
    tauto
  have dis : Disjoint (S ∩ D) ((J \ D) ∩ S) := Set.disjoint_left.mpr fun _ l r ↦ r.1.2 l.2
  rw [cleared,freeRank,freeRank,same,split,Set.ncard_union_eq dis,add_assoc]

theorem order (J D S : Set E) :
    cutOrder (cleared U J D) S = cutOrder (free (center U J) D) S := by
  have cut (V : Space 𝕜 E) : cutOrder V S + rk V Set.univ = rk V S + rk V Sᶜ := by
    rw [rank_univ]
    exact cutOrder_add_finrank V S
  have left := cut (cleared U J D)
  rw [rank,rank,rank,Set.inter_univ] at left
  have right := cut (free (center U J) D)
  have split := Set.ncard_inter_add_ncard_sdiff_eq_ncard (J \ D) S
  rw [Set.sdiff_eq (J \ D)] at split
  omega

theorem coloop {D : Set E} {e : E} (mem : e ∈ D) :
    rk (free U D) {e}ᶜ < rk (free U D) Set.univ := by
  have strict : {e}ᶜ ∩ D ⊂ (Set.univ ∩ D) :=
    ⟨Set.inter_subset_inter_left D (Set.subset_univ _),
      fun le ↦ (le ⟨Set.mem_univ e,mem⟩).1 rfl⟩
  rw [freeRank,freeRank]
  exact Nat.add_lt_add_of_le_of_lt
    (Linking.mono U (fun _ m ↦ ⟨Set.mem_univ _,m.2⟩)) (Set.ncard_lt_ncard strict)

end Clearing

variable [Fintype 𝕜]

theorem clearLaws : ClearLaws 𝕜 :=
  fun U J D ↦ ⟨Clearing.commute U,Clearing.order U J D,fun _ mem ↦ Clearing.coloop _ mem⟩

end

section

variable [Fintype 𝕜]

variable {E : Type} [Fintype E] {U : Space 𝕜 E} {X Y J D : Set E} {P : Set (Set E)} {t : ℕ}

theorem LinkedBundle.maximal (net : LinkedBundle U X Y P t) (laws : ClearLaws 𝕜) :
    ∃ J ⊆ ⋃₀ P, ∃ D ⊆ ordinary X Y P, Prepared (cleared U J D) X Y (shorten P J) t := by
  let choices := {p : Set E × Set E | p.1 ⊆ ⋃₀ P ∧ p.2 ⊆ ordinary X Y P ∧
    Connects (cleared U p.1 p.2) X Y t}
  have init : (∅,∅) ∈ choices :=
    ⟨Set.empty_subset _,Set.empty_subset _,by simpa only [cleared_empty] using net.link⟩
  obtain ⟨⟨J,D⟩,⟨pins,del,con⟩,best⟩ :=
    Set.exists_max_image choices (fun p ↦ p.1.ncard + p.2.ncard) choices.toFinite ⟨_,init⟩
  dsimp only at pins del con best
  refine ⟨J,pins,D,del,net.shorten_at pins del con,?_,?_⟩
  · intro e he good
    rw [sUnion_shorten] at he
    have dis : Disjoint {e} (J ∪ D) := Set.disjoint_singleton_left.mpr
      fun m ↦ m.elim he.2 (fun d ↦ del d (.inr he.1))
    have ok : Connects (cleared U (J ∪ {e}) D) X Y t := by
      intro S sub sep
      rw [cleared_pin laws U dis]
      exact good S sub sep
    have size := best (J ∪ {e},D) ⟨Set.union_subset pins (Set.singleton_subset_iff.mpr he.1),del,ok⟩
    dsimp only at size
    rw [Set.union_comm J,Set.singleton_union,Set.ncard_insert_of_notMem he.2] at size
    omega
  · intro e he good
    by_cases hit : e ∈ J ∪ D
    · exact (laws U J D).2.2 _ hit
    have was : e ∈ ordinary X Y P := by
      unfold ordinary at he
      rw [sUnion_shorten] at he
      exact fun m ↦ he (m.imp_right fun mem ↦ ⟨mem,fun j ↦ hit (.inl j)⟩)
    have ok : Connects (cleared U J (D ∪ {e})) X Y t := by
      rw [cleared,← Set.union_assoc,free_union _ (J ∪ D)]
      exact good
    have size := best (J,D ∪ {e}) ⟨pins,Set.union_subset del (Set.singleton_subset_iff.mpr was),ok⟩
    dsimp only at size
    have miss : e ∉ D := fun d ↦ hit (.inr d)
    rw [Set.union_comm D,Set.singleton_union,Set.ncard_insert_of_notMem miss] at size
    omega

end

section

variable [Fintype 𝕜]

theorem collect_lift (laws : ClearLaws 𝕜) {E : Type} [Fintype E] {U : Space 𝕜 E}
    {X Y J D : Set E} {P : Set (Set E)} {b d : ℕ}
    (p : Pieces P) (sub : J ⊆ ⋃₀ P) (off : Disjoint D (⋃₀ P))
    (h : Collectible (cleared U J D) X Y (shorten P J) b d) :
    Collectible U X Y P b d := by
  obtain ⟨Q,short,size,link⟩ := h
  let R := {C ∈ P | ¬ C ⊆ J ∧ C \ J ∈ Q}
  have rp : R ⊆ P := fun _ c ↦ c.1
  have image : (fun C ↦ C \ J) '' R = Q := by
    refine Set.Subset.antisymm ?_ ?_
    · rintro _ ⟨C,c,rfl⟩
      exact c.2.2
    intro S s
    obtain ⟨C,⟨c,live⟩,rfl⟩ := short s
    exact ⟨C,⟨c,live,s⟩,rfl⟩
  have inj := (p.shorten_inj J).mono
    (show R ⊆ {C ∈ P | ¬ C ⊆ J} from fun _ c ↦ ⟨c.1,c.2.1⟩)
  refine ⟨R,rp,by rw [← inj.ncard_image,image,size],?_⟩
  have labels : ⋃₀ Q ⊆ (⋃₀ P) \ J := (Set.sUnion_mono short).trans
    (sUnion_shorten P J).subset
  have safe := off.mono_right (Set.union_subset sub (labels.trans Set.sdiff_subset))
  have avoid : Disjoint (⋃₀ Q) (J ∪ D) := by
    refine Set.disjoint_union_right.mpr ⟨Set.disjoint_left.mpr fun _ hi ↦ (labels hi).2,?_⟩
    exact safe.symm.mono_left Set.subset_union_right
  have pins : ⋃₀ R ⊆ J ∪ ⋃₀ Q := by
    rintro i ⟨C,c,ic⟩
    by_cases hit : i ∈ J
    · exact .inl hit
    exact .inr ⟨C \ J,c.2.2,ic,hit⟩
  rw [cleared,(laws _ _ _).1 avoid,← center_union] at link
  exact (outward _ _ _ _ _ link).fewer pins

theorem collect_full (laws : ClearLaws 𝕜) {E : Type} [Fintype E] {U : Space 𝕜 E}
    {X Y J D : Set E} {P : Set (Set E)} {b d t : ℕ} (bt : b ≤ t)
    (h : Connects (cleared U J D) X Y t) (many : d ≤ {C ∈ P | C ⊆ J}.ncard) :
    Collectible U X Y P b d := by
  obtain ⟨Q,sub,size⟩ := Set.exists_subset_card_eq many
  refine ⟨Q,fun _ c ↦ (sub c).1,size,?_⟩
  have pins : ⋃₀ Q ⊆ J := by
    rintro i ⟨C,c,ic⟩
    exact (sub c).2 ic
  have link : Connects (free (center U J) D) X Y b := fun A xa dis ↦
    (bt.trans (h A xa dis)).trans_eq ((laws U J D).2.1 A)
  exact (outward _ _ _ _ _ link).fewer pins

end

section

variable [Fintype 𝕜]

theorem prepare : Prepare 𝕜 := by
  intro E _ n t b d U X Y P bt exc net bad
  obtain ⟨J,pins,D,del,h⟩ := net.maximal clearLaws
  have off : Disjoint D (⋃₀ P) := Set.disjoint_left.mpr fun _ m hit ↦ del m (.inr hit)
  have few : {C ∈ P | C ⊆ J}.ncard < d := lt_of_not_ge fun many ↦
    bad (collect_full clearLaws bt h.link many)
  have size := net.bundle.toPieces.ncard_shorten J
  have omits := (paddedExclusion n _ (J ∪ D) (paddedExclusion n U J exc).1).2
  exact ⟨_,_,omits,h,by omega,fun yes ↦
    bad (collect_lift clearLaws net.bundle.toPieces pins off yes)⟩

end

section

namespace Chain

variable {E : Type} [Fintype E] {U : Space 𝕜 E} {S T A B : Set E} {k : ℕ}

theorem uncross (con : Connects U S T k) (ha : Tight U S T k A) (hb : Tight U S T k B) :
    Tight U S T k (A ∪ B) ∧ Tight U S T k (A ∩ B) := by
  have su := ha.1.trans (Set.subset_union_left (t := B))
  have si := Set.subset_inter ha.1 hb.1
  have du : Disjoint (A ∪ B) T := Set.disjoint_union_left.mpr ⟨ha.2.1,hb.2.1⟩
  have di : Disjoint (A ∩ B) T := ha.2.1.mono_left Set.inter_subset_left
  have low := con _ su du
  have low' := con _ si di
  have sum := cutOrder_submodular U A B
  rw [ha.2.2,hb.2.2] at sum
  exact ⟨⟨su,du,by omega⟩,⟨si,di,by omega⟩⟩

theorem start (con : Connects U S T k) (ne : (S ∪ T)ᶜ.Nonempty)
    (pairs : ∀ e ∉ S ∪ T, PairedCuts U S T k e) : Tight U S T k S := by
  obtain ⟨x,hx⟩ := ne
  obtain ⟨X,_,tight,_⟩ := pairs x hx
  let F := {B | Tight U S T k B}
  obtain ⟨A,ha,least⟩ := Set.exists_min_image F Set.ncard F.toFinite ⟨X,tight⟩
  change Tight U S T k A at ha
  have sub : A ⊆ S := by
    intro e he
    by_contra no
    have out : e ∉ S ∪ T := fun h ↦ h.elim no (Set.disjoint_left.mp ha.2.1 he)
    obtain ⟨B,miss,hb,_⟩ := pairs e out
    have eq := Set.eq_of_subset_of_ncard_le Set.inter_subset_left
      (least (A ∩ B) (uncross con ha hb).2)
    exact miss (eq.symm.subset he).2
  exact Set.Subset.antisymm sub ha.1 ▸ ha

theorem advance (con : Connects U S T k) (pairs : ∀ e ∉ S ∪ T, PairedCuts U S T k e)
    (ha : Tight U S T k A) (ne : (A ∪ T)ᶜ.Nonempty) :
    ∃ e ∉ A ∪ T, Tight U S T k (insert e A) := by
  have out (e) (he : e ∉ A ∪ T) : e ∉ S ∪ T :=
    fun h ↦ he (h.imp_left (fun hx ↦ ha.1 hx))
  let F := {B : Set E | Tight U S T k B ∧ A ⊆ B ∧ ¬ B ⊆ A}
  have some : F.Nonempty := by
    obtain ⟨x,hx⟩ := ne
    obtain ⟨X,_,_,endX⟩ := pairs x (out x hx)
    exact ⟨_,(uncross con ha endX).1,Set.subset_union_left,
      fun sub ↦ hx (.inl (sub (.inr (Set.mem_insert _ _))))⟩
  obtain ⟨B,⟨hb,ab,strict⟩,least⟩ := Set.exists_min_image F Set.ncard F.toFinite some
  obtain ⟨e,eb,ea⟩ := Set.not_subset.mp strict
  have ext : e ∉ A ∪ T := fun h ↦ h.elim ea (Set.disjoint_left.mp hb.2.1 eb)
  obtain ⟨C,off,hc,plus⟩ := pairs e (out e ext)
  have before : B ∩ C ⊆ A := by
    by_contra no
    have mem : A ∪ (B ∩ C) ∈ F :=
      ⟨(uncross con ha (uncross con hb hc).2).1,Set.subset_union_left,
        fun sub ↦ no (Set.subset_union_right.trans sub)⟩
    have eq := Set.eq_of_subset_of_ncard_le
      (Set.union_subset ab Set.inter_subset_left) (least _ mem)
    exact off (((eq.symm.subset eb).resolve_left ea).2)
  have after : A ∪ (B ∩ insert e C) = insert e A := by
    apply Set.Subset.antisymm
    · rintro x (xa|⟨xb,hx|xc⟩)
      · exact .inr xa
      · exact .inl hx
      exact .inr (before ⟨xb,xc⟩)
    exact Set.insert_subset (.inr ⟨eb,.inl rfl⟩) Set.subset_union_left
  exact ⟨e,ext,after ▸ (uncross con ha (uncross con hb plus).2).1⟩

end Chain
end

section

namespace Chain

variable {E : Type} {U : Space 𝕜 E} {S T A : Set E} {k : ℕ}

private theorem prepend {e : E} (f : E → ℕ) (inj : Set.InjOn f (insert e A ∪ T)ᶜ)
    (cuts : ∀ i, Tight U S T k (prefixSet (insert e A) T f i)) (ha : Tight U S T k A)
    (out : e ∉ A ∪ T) :
    ∃ g : E → ℕ, Set.InjOn g (A ∪ T)ᶜ ∧ ∀ i, Tight U S T k (prefixSet A T g i) := by
  let g (x) := if x = e then 0 else f x + 1
  have later {x} (hx : x ∉ A ∪ T) (ne : x ≠ e) : x ∉ insert e A ∪ T := by
    rintro ((eq|xa)|xt)
    · exact ne eq
    · exact hx (.inl xa)
    exact hx (.inr xt)
  refine ⟨g,?_,?_⟩
  · intro x hx y hy eq
    by_cases xe : x = e <;> by_cases ye : y = e
    · exact xe.trans ye.symm
    · simp [g,xe,ye] at eq
    · simp [g,xe,ye] at eq
    exact inj (later hx xe) (later hy ye) (by simpa [g,xe,ye] using eq)
  rintro (_|i)
  · simpa [prefixSet] using ha
  have eq : prefixSet A T g (i+1) = prefixSet (insert e A) T f i := by
    ext x
    by_cases xe : x = e
    · subst x
      simp [prefixSet,g]
      exact .inr ⟨fun h ↦ out (.inl h),fun h ↦ out (.inr h)⟩
    simp [prefixSet,g,xe]
  rw [eq]
  exact cuts i

private theorem number [Fintype E] (con : Connects U S T k)
    (pairs : ∀ e ∉ S ∪ T, PairedCuts U S T k e) (A : Set E) (ha : Tight U S T k A) :
    ∃ g : E → ℕ, Set.InjOn g (A ∪ T)ᶜ ∧ ∀ i, Tight U S T k (prefixSet A T g i) := by
  rcases (A ∪ T)ᶜ.eq_empty_or_nonempty with empty|ne
  · refine ⟨fun _ ↦ 0,by simp [empty],fun i ↦ ?_⟩
    have eq : prefixSet A T (fun _ ↦ 0) i = A := by
      apply Set.union_eq_self_of_subset_right
      exact fun x hx ↦ (Set.notMem_empty x (empty.subset hx.1)).elim
    rwa [eq]
  obtain ⟨e,off,step⟩ := advance con pairs ha ne
  have less : (insert e A ∪ T)ᶜ.ncard < (A ∪ T)ᶜ.ncard := by
    refine Set.ncard_lt_ncard ?_
    refine ⟨Set.compl_subset_compl.mpr (Set.union_subset_union_left T (Set.subset_insert e A)),?_⟩
    exact fun sub ↦ sub off (.inl (Set.mem_insert _ _))
  obtain ⟨f,inj,cuts⟩ := number con pairs (insert e A) step
  exact prepend f inj cuts ha off
termination_by (A ∪ T)ᶜ.ncard
decreasing_by assumption

end Chain

variable [Fintype 𝕜]

/-- GGW (2007), Lemma 4.11. Consecutive tight cuts give an ordering
of the labels outside the two terminals. -/
theorem chainCuts : ChainCuts 𝕜 := by
  intro E _ U S T k _ con ne pairs
  exact Chain.number con pairs S (Chain.start con ne pairs)

end

section

namespace TightStep

variable {E : Type} [Fintype E] {U V : Space 𝕜 E} {S T : Set E} {k : ℕ} {e : E}

theorem zero (U : Space 𝕜 E) (e : E) : cutOrder (center U {e}) {e} = 0 := by
  have pin := Outside.pin_rank U {e} {e}
  rw [Set.union_self] at pin
  have le : cutOrder (center U {e}) {e} ≤ rk (center U {e}) {e} :=
    cutOrder_le_finrank_project _ _
  omega

theorem paired (con : Connects U S T k) (out : e ∉ S ∪ T)
    (fail : ¬ Connects V S T k) (trivial : cutOrder V {e} = 0)
    (loss : ∀ A, cutOrder U A ≤ cutOrder V A + 1) : PairedCuts U S T k e := by
  unfold Connects at fail
  push Not at fail
  obtain ⟨A,sub,sep,low⟩ := fail
  have tight (B) (sb : S ⊆ B) (bt : Disjoint B T) (le : cutOrder V B ≤ cutOrder V A) :
      Tight U S T k B := by
    have upper := loss B
    exact ⟨sb,bt,le_antisymm (by omega) (con B sb bt)⟩
  let D := A \ {e}
  have sd : S ⊆ D := fun x hx ↦ ⟨sub hx,fun eq ↦ out (.inl ((show x = e from eq) ▸ hx))⟩
  have dt : Disjoint D T := sep.mono_left Set.sdiff_subset
  have le : cutOrder V D ≤ cutOrder V A := by
    simpa [D,trivial] using cutOrder_diff_le V A {e}
  refine ⟨D,fun h ↦ h.2 rfl,tight D sd dt le,
    tight (insert e D) (sd.trans (Set.subset_insert e D)) ?_ ?_⟩
  · apply Set.disjoint_left.mpr
    rintro _ (rfl|hit) ht
    · exact out (.inr ht)
    exact Set.disjoint_left.mp dt hit ht
  have union : insert e D = {e} ∪ D := by ext; simp
  rw [union]
  exact (cutOrder_union_le V {e} D).trans (by rwa [trivial,zero_add])

end TightStep

variable [Fintype 𝕜]

theorem tightStep : TightStep 𝕜 := by
  intro E _ U S T k e _ con out fail
  rcases fail with pin | del
  · exact TightStep.paired con out pin (TightStep.zero U e)
      (fun A ↦ by simpa using Padded.loss U {e} A)
  apply TightStep.paired con out del
  · rw [free,cutOrder_dual,TightStep.zero]
  intro A
  simpa [free] using Padded.loss (Binary.dual U) {e} A

end

section

variable [Fintype 𝕜]

variable {E : Type} [Fintype E] {U : Space 𝕜 E} {S T X Y J C A B : Set E}
    {g h k n : ℕ}

theorem paddedOrder : PaddedOrder 𝕜 := by
  intro E _ U S T k off con size _ critical
  have eq : cutOrder U S = k :=
    le_antisymm ((Grid.Many.order_le U S).trans_eq size) (con S Set.Subset.rfl off)
  have tight : Tight U S T k S := ⟨Set.Subset.rfl,off,eq⟩
  rcases (S ∪ T)ᶜ.eq_empty_or_nonempty with empty|ext
  · refine ⟨fun _ ↦ 0,by simp [empty],fun i ↦ ?_⟩
    have eq' : prefixSet S T (fun _ ↦ 0) i = S :=
      Set.union_eq_self_of_subset_right fun x hx ↦ (Set.notMem_empty x (empty.subset hx.1)).elim
    rwa [eq']
  apply chainCuts U S T k off con ext
  intro e he
  rcases critical e he with zero|bad
  · have dis : Disjoint (insert e S) T :=
      Set.disjoint_insert_left.mpr ⟨fun h ↦ he (.inr h),off⟩
    refine ⟨S,fun h ↦ he (.inl h),tight,Set.subset_insert _ _,dis,?_⟩
    have lo := con _ (Set.subset_insert e S) dis
    have hi := cutOrder_union_le U {e} S
    rw [Set.singleton_union] at hi
    omega
  exact tightStep U S T k e off con he bad

end

section

variable {E : Type} [Fintype E] {U : Space 𝕜 E} {X Y C : Set E} {P : Set (Set E)} {t : ℕ}

/-- Contracting a common basis extension leaves the two terminals spanning
the same space of dimension equal to the terminal size. -/
theorem common_capacity (off : Disjoint (X ∪ Y) C)
    (first : IsBasis U (X ∪ C)) (last : IsBasis U (Y ∪ C)) :
    capacity U X Y C = X.ncard := by
  have ind := Capacity.sub_ind first.1 (show C ⊆ X ∪ C from Set.subset_union_right)
  have left := first.1
  rw [Set.ncard_union_eq (off.mono_left Set.subset_union_left)] at left
  have span : rk U (Y ∪ C) = rk U Set.univ := last.2
  have both := Linking.mono U (show Y ∪ C ⊆ X ∪ Y ∪ C from
    Set.union_subset_union_left _ Set.subset_union_right)
  have bound := Linking.mono U (Set.subset_univ (X ∪ Y ∪ C))
  have := Outside.pin_rank U C X
  have := Outside.pin_rank U C Y
  have := Outside.pin_rank U C (X ∪ Y)
  unfold capacity overlap
  omega

/-- Each extension label can be pinned. Every exterior nonmember can be
deleted and leaves a whole basis. Preparedness therefore fixes the extension. -/
theorem Prepared.extension_eq (p : Prepared U X Y P t) (off : Disjoint (X ∪ Y) C)
    (first : IsBasis U (X ∪ C)) (last : IsBasis U (Y ∪ C)) :
    C = ordinary X Y P := by
  have cap := (common_capacity off first last).trans p.left
  apply Set.Subset.antisymm
  · intro e he
    rintro (xy|strand)
    · exact Set.disjoint_left.mp off xy he
    apply p.pin e strand
    have con := Capacity.connects_overlap (center U C) X Y
    rw [show overlap (center U C) X Y = t from cap] at con
    have same : center (center U {e}) C = center U C := by
      rw [← center_union,Set.union_eq_self_of_subset_left (Set.singleton_subset_iff.mpr he)]
    exact Connects.unpin (J := C) (by rwa [same])
  intro e he
  by_contra miss
  have absent : e ∉ X ∪ Y ∪ C := fun m ↦ m.elim (fun xy ↦ he (.inl xy)) miss
  have dis : Disjoint (X ∪ Y ∪ C) {e} := Set.disjoint_singleton_right.mpr absent
  have con := connects_capacity (free U {e}) X Y C
  rw [Sample.retained_capacity U dis,cap] at con
  have sub : X ∪ C ⊆ {e}ᶜ := fun _ h ↦ Set.disjoint_left.mp dis
    (Set.union_subset_union_left _ Set.subset_union_left h)
  exact (p.drop e he con).not_ge ((show rk U (X ∪ C) = rk U Set.univ from first.2).symm.trans_le
    (Linking.mono U sub))

variable [Fintype 𝕜]

omit [Fintype 𝕜] in
theorem Prepared.bases (p : Prepared U X Y P t) :
    IsBasis U (X ∪ ordinary X Y P) ∧ IsBasis U (Y ∪ ordinary X Y P) := by
  obtain ⟨C,off,ix,iy,sx,sy⟩ := commonBasis U X Y p.sep (p.left.trans p.right.symm)
    (by rw [p.left]; exact p.link)
  have first : IsBasis U (X ∪ C) := ⟨ix,by rw [Spans,rank_univ,sx]⟩
  have last : IsBasis U (Y ∪ C) := ⟨iy,by rw [Spans,rank_univ,sy]⟩
  rw [← p.extension_eq off first last]
  exact ⟨first,last⟩

theorem prepareOrder : PrepareOrder 𝕜 := by
  intro E _ U X Y P t p
  obtain ⟨first,last⟩ := p.bases
  suffices OrderedCuts U X Y t by
    obtain ⟨f,inj,tight⟩ := this
    exact ⟨f,p.toLinkedBundle,first,last,inj,tight⟩
  apply paddedOrder U X Y t p.sep p.link p.left p.right
  intro e he
  by_cases mem : e ∈ ⋃₀ P
  · exact Or.inr (Or.inl (p.pin e mem))
  by_cases con : Connects (free U {e}) X Y t
  · left
    have low := p.drop e (fun h ↦ h.elim he mem) con
    have one := Capacity.card U {e}
    rw [Set.ncard_singleton] at one
    have eq : cutOrder U {e} + rk U Set.univ = rk U {e} + rk U {e}ᶜ := by
      rw [rank_univ]
      exact cutOrder_add_finrank U _
    omega
  exact Or.inr (Or.inr con)

end

section

variable {E : Type} [Fintype E] {U : Space 𝕜 E} {X Y S R : Set E}
    {P : Set (Set E)} {t : ℕ} {f : E → ℕ}

/-- The two independent sets on a tight cut have total size equal to the
sum of the two ranks. Thus both lower bounds are attained. -/
theorem BasisOrder.rank_split (b : BasisOrder U X Y P t f) (tight : Tight U X Y t S) :
    let R := ordinary X Y P
    rk U (X ∪ (R ∩ S)) = rk U S ∧ rk U (Y ∪ (R \ S)) = rk U Sᶜ := by
  let R := ordinary X Y P
  have left : Disjoint X R := Set.disjoint_left.mpr fun _ x r ↦ r (.inl (.inl x))
  have right : Disjoint Y R := Set.disjoint_left.mpr fun _ y r ↦ r (.inl (.inr y))
  have first : rk U (X ∪ R) = (X ∪ R).ncard := b.first.1
  have total : rk U (X ∪ R) = rk U Set.univ := b.first.2
  have last : rk U (Y ∪ R) = (Y ∪ R).ncard := b.last.1
  have l := Capacity.sub_ind first (Set.union_subset_union_right X
    (show R ∩ S ⊆ R from Set.inter_subset_left))
  have r := Capacity.sub_ind last (Set.union_subset_union_right Y
    (show R \ S ⊆ R from Set.sdiff_subset))
  have lsub : X ∪ (R ∩ S) ⊆ S := Set.union_subset tight.1 Set.inter_subset_right
  have rsub : Y ∪ (R \ S) ⊆ Sᶜ :=
    Set.union_subset (fun _ y ↦ Set.disjoint_left.mp tight.2.1.symm y) (fun _ h ↦ h.2)
  have cut : cutOrder U S + rk U Set.univ = rk U S + rk U Sᶜ := by
    rw [rank_univ]
    exact cutOrder_add_finrank U _
  rw [tight.2.2] at cut
  rw [Set.ncard_union_eq left,b.left] at first
  rw [Set.ncard_union_eq (left.mono_right Set.inter_subset_left),b.left] at l
  rw [Set.ncard_union_eq (right.mono_right Set.sdiff_subset),b.right] at r
  have := Set.ncard_inter_add_ncard_sdiff_eq_ncard R S
  have := Linking.mono U lsub
  have := Linking.mono U rsub
  change rk U (X ∪ (R ∩ S)) = rk U S ∧ rk U (Y ∪ (R \ S)) = rk U Sᶜ
  omega

variable [Fintype 𝕜]

theorem spanPrefix : SpanPrefix 𝕜 := by
  intro E _ U X Y P t f b i
  have tight := b.tight i
  obtain ⟨left,right⟩ := b.rank_split tight
  have span {A B : Set E} (eq : rk U A = rk U B) (inc : A ⊆ B) : B ⊆ hull U A := by
    intro e he
    exact le_antisymm ((Linking.mono U (Set.insert_subset he inc)).trans_eq eq.symm)
      (Linking.mono U (Set.subset_insert _ _))
  exact ⟨span left (Set.union_subset tight.1 Set.inter_subset_right),
    span right (Set.union_subset (fun _ y ↦ Set.disjoint_left.mp tight.2.1.symm y)
      (fun _ h ↦ h.2))⟩

end

section

variable {E : Type} [Fintype E] {U : Space 𝕜 E} {X A B : Set E}

theorem Connects.restrict_full (link : Connects U X A A.ncard) (dis : Disjoint X A)
    (sub : B ⊆ A) : Connects U X B B.ncard := by
  intro S xs off
  have low := link (S \ (A \ B))
    (fun _ hx ↦ ⟨xs hx,fun hit ↦ Set.disjoint_left.mp dis hx hit.1⟩)
    (Set.disjoint_left.mpr fun _ hs ha ↦ hs.2 ⟨ha,Set.disjoint_left.mp off hs.1⟩)
  have high := (cutOrder_diff_le U S (A \ B)).trans
    (Nat.add_le_add_left (Grid.Many.order_le U _) _)
  have count := Set.ncard_inter_add_ncard_sdiff_eq_ncard A B
  rw [Set.inter_eq_right.mpr sub] at count
  omega

namespace Beginning

theorem large {g : ℕ → ℕ} {a : ℕ} (mono : Monotone g) (control : Controlled U g)
    (x : g a < X.ncard) (y : g a < A.ncard) : Connects U X A a := by
  intro S sub dis
  by_contra! small
  have limit := (control S).trans (mono small.le)
  rw [Nat.card_coe_set_eq,Nat.card_coe_set_eq] at limit
  have l := x.trans_le (Set.ncard_le_ncard sub)
  have r := y.trans_le (Set.ncard_le_ncard (show A ⊆ Sᶜ from
    fun _ ha hs ↦ Set.disjoint_left.mp dis hs ha))
  exact limit.not_gt (lt_min l r)

/-- There are at most two to the power of the reserve size possible targets. -/
theorem common {P : Set (Set E)} {d a : ℕ} (off : Disjoint (⋃₀ P) A)
    (enough : 2^A.ncard * d ≤ P.ncard) (pos : 1 ≤ d)
    (links : ∀ C ∈ P, Connects U A C a) :
    ∃ Q ⊆ P, ∃ B : Set E, Q.ncard = d ∧ B.ncard = a ∧ CommonLinks U Q B := by
  have choices (C : Set E) : ∃ B ⊆ A, C ∈ P → B.ncard = a ∧ Connects U C B a := by
    by_cases c : C ∈ P
    · obtain ⟨B,ba,size,ok⟩ := shrink U A C a
        (off.symm.mono_right (Set.subset_sUnion_of_mem c)) (links C c)
      exact ⟨B,ba,fun _ ↦ ⟨size,ok.symm⟩⟩
    exact ⟨∅,Set.empty_subset _,fun h ↦ (c h).elim⟩
  choose B inside good using choices
  let color := fun C ↦ (B C).toFinset
  have many : A.toFinset.powerset.card * d ≤ P.toFinset.card := by
    rw [card_powerset]
    simpa only [Set.toFinset_card,← Nat.card_eq_fintype_card,Nat.card_coe_set_eq] using enough
  obtain ⟨T,ht,high⟩ := exists_le_card_fiber_of_mul_le_card_of_maps_to
    (f := color) (fun C _ ↦ mem_powerset.mpr (Set.toFinset_subset_toFinset.mpr (inside C)))
    (powerset_nonempty _) many
  obtain ⟨Q,sub,num⟩ := exists_subset_card_eq high
  have qp : (Q : Set (Set E)) ⊆ P := fun _ hc ↦ Set.mem_toFinset.mp (mem_filter.mp (sub hc)).1
  have ta : (T : Set E) ⊆ A := fun _ hi ↦ Set.mem_toFinset.mp (mem_powerset.mp ht hi)
  have ok (C : Set E) (hc : C ∈ Q) : (T : Set E).ncard = a ∧ Connects U C T a := by
    have eq : (B C).toFinset = T := (mem_filter.mp (sub hc)).2
    rw [← eq,Set.coe_toFinset]
    exact good C (qp hc)
  obtain ⟨C,hc⟩ := card_pos.mp (show 0 < Q.card by omega)
  have size := (ok C hc).1
  refine ⟨Q,qp,T,by rw [Set.ncard_coe_finset,num],size,off.mono (Set.sUnion_mono qp) ta,?_⟩
  intro D hd
  rw [size]
  exact (ok D hd).2

end Beginning

variable [Fintype 𝕜]

/-- GGW (2007), Lemma 8.4. Choose common terminals for the long strands. -/
theorem beginSelection : BeginSelection 𝕜 := by
  intro g a d mono apos dpos
  let h := max a (g a + 1)
  have gt : g a < h := le_max_right a (g a + 1)
  refine ⟨2^h * d + 1,h,by omega,by omega,?_⟩
  intro E _ U P control bundle count long
  obtain ⟨R,r⟩ := (Set.ncard_pos P.toFinite).mp (by omega)
  obtain ⟨A,ar,size⟩ := Set.exists_subset_card_eq (long R r)
  have off := (bundle.toPieces.rest r).symm.mono_right ar
  have many : 2^A.ncard * d ≤ (P \ {R}).ncard := by
    rw [Set.ncard_sdiff_singleton_of_mem r,size,count]
    omega
  have links (C : Set E) (c : C ∈ P \ {R}) : Connects U A C a :=
    Beginning.large mono control (by omega) (gt.trans_le (long _ c.1))
  obtain ⟨Q,sub,rest⟩ := Beginning.common off many dpos links
  exact ⟨Q,sub.trans Set.sdiff_subset,rest⟩

end

section

variable [Fintype 𝕜]

/-- GGW (2007), Lemma 8.1. Pass from a bundle linked to common terminals
to pairwise linked skew circuits in a minor of one of the two polarities. -/
theorem circuitReduction_of_pass (pass : PassReduction 𝕜) : CircuitReduction 𝕜 := by
  intro whole obstruction n g hn mono _
  obtain ⟨first,second⟩ := pass whole
  obtain ⟨m,h,hm,hh,forbid⟩ := obstruction n hn
  obtain ⟨a,l,large,many,back⟩ := second n (2*h) m hn (by omega)
  obtain ⟨t,r,need,hr,forward⟩ := first n a l hn (by omega)
  obtain ⟨k,w,hk,hw,start⟩ := beginSelection (𝕜 := 𝕜) g t r mono (by omega) (by omega)
  obtain ⟨b,force⟩ := forceBundle (𝕜 := 𝕜) n k w hn hk hw
  refine ⟨b,?_⟩
  intro E _ U T exc control linked
  rw [Nat.card_coe_set_eq]
  by_contra! big
  obtain ⟨V,choice,P,size,bundle,long⟩ := force U T exc linked big.le
  have omits : OmitBoth n V ∧ Controlled V g := by
    rcases choice with rfl|rfl
    · exact ⟨exc,control⟩
    · exact ⟨exc.dual,fun X ↦ by rw [cutOrder_dual]; exact control X⟩
  obtain ⟨Q,sub,A,count,card,common⟩ := start V P omits.2 bundle size long
  obtain ⟨R,_,F,_,B,_,sz,base,dir,links⟩ :=
    forward V A Q omits.1 card (bundle.subset sub) count.ge common
  have ok := (paddedExclusion n V R omits.1).1
  obtain ⟨G,_,C,_,length,term,direct,all⟩ :=
    back (center V R) B F ok base dir sz.ge links
  exact forbid _ G ok direct length (pairSelection _ C G h direct all term.ge)

end

section

variable [Fintype 𝕜]

theorem oneReserve : OneReserve 𝕜 := by
  intro E _ U P R h r
  have rest := Reserve.pin h (Set.singleton_subset_iff.mpr r)
  rw [Set.sUnion_singleton] at rest
  refine Reserve.direct rest ?_
  rintro C ⟨c,ne⟩
  have dep := (h.pair C c R r ne).pin R
  have eq : (C ∪ R) \ R = C := by
    refine Set.Subset.antisymm (fun _ m ↦ m.1.resolve_right m.2) ?_
    exact fun _ m ↦ ⟨.inl m,Set.disjoint_left.mp (h.apart C c R r ne) m⟩
  rwa [eq] at dep

theorem pinDirect : PinDirect 𝕜 := by
  intro E _ U P dir
  refine ⟨dir.bundle,fun Q sub ↦ Reserve.direct (Reserve.pin dir.bundle sub) ?_⟩
  intro C c
  have dep := (dir.circuit C c.1).dependency.pin (⋃₀ Q)
  rwa [Reserve.avoid dir.toPieces sub c] at dep

end

section

private theorem restrict_common {E : Type} [Fintype E] {U : Space 𝕜 E}
    {A B : Set E} {P Q : Set (Set E)} (links : CommonLinks U P A)
    (sub : Q ⊆ P) (inside : B ⊆ A) : CommonLinks U Q B := by
  refine ⟨links.1.mono (Set.sUnion_mono sub) inside,fun C c ↦ ?_⟩
  exact (links.2 C (sub c)).restrict_full
    (links.1.mono_left (Set.subset_sUnion_of_mem (sub c))) inside

variable [Fintype 𝕜]

theorem firstPass_of_step (step : SelectionStep 𝕜) : FirstPass 𝕜 := by
  intro n b l hn hb
  induction l with
  | zero =>
    refine ⟨b,3,le_rfl,le_rfl,?_⟩
    intro E _ U A P _ size p many _
    obtain ⟨R,r⟩ := (Set.ncard_pos P.toFinite).mp (by omega)
    refine ⟨R,r,∅,Set.empty_subset _,A,Set.Subset.rfl,Set.ncard_empty _,size,
      (oneReserve U P R p r).subset (Set.empty_subset _),?_⟩
    exact ⟨by simp,fun _ ↦ 0,by simp,by simp⟩
  | succ l ih =>
    obtain ⟨a,d,ba,hd,prev⟩ := ih
    obtain ⟨t,r,at',dr,choose⟩ := step n a d hn (hb.trans ba) hd
    refine ⟨t,r+1,ba.trans at',by omega,?_⟩
    intro E _ U A P exc size p many links
    obtain ⟨C,c⟩ := (Set.ncard_pos P.toFinite).mp (by omega)
    have off := links.1.mono_left (Set.subset_sUnion_of_mem c)
    have rest : Disjoint (C ∪ A) (⋃₀ (P \ {C})) :=
      Set.disjoint_union_left.mpr ⟨p.toPieces.rest c,
        links.1.symm.mono_right (Set.sUnion_mono Set.sdiff_subset)⟩
    have left : r ≤ (P \ {C}).ncard := by
      rw [Set.ncard_sdiff_singleton_of_mem c]
      omega
    obtain ⟨T,ts,H,ha,num,numH,survive⟩ := choose U C A (P \ {C}) exc off size
      (by rw [← size]; exact links.2 C c) (p.subset Set.sdiff_subset) rest left
    have tp := ts.trans Set.sdiff_subset
    obtain ⟨R,res,Q,sub,B,bh,count,term,_,serial⟩ := prev U H T exc numH
      (p.subset tp) num.ge (restrict_common links tp ha)
    have fresh : C ∉ Q := fun cq ↦ (ts (sub cq).1).2 rfl
    have inc : insert C Q ⊆ P \ {R} := by
      refine Set.insert_subset ⟨c,?_⟩ fun _ m ↦ ⟨tp (sub m).1,(sub m).2⟩
      exact fun eq ↦ (ts res).2 (Eq.symm eq)
    refine ⟨R,tp res,insert C Q,inc,B,bh.trans ha,?_,term,
      (oneReserve U P R p (tp res)).subset inc,
      serial.append fresh (off.mono_right (bh.trans ha)) ?_⟩
    · rw [Set.ncard_insert_of_notMem fresh,count]
    rw [← center_union]
    exact (survive.restrict_full (off.mono_right ha) bh).fewer
      (Set.union_subset (Set.subset_sUnion_of_mem res) (Set.sUnion_mono (sub.trans Set.sdiff_subset)))

end

section

variable {E : Type} [Fintype E] {U : Space 𝕜 E} {A B C : Set E} {P Q : Set (Set E)}

/-- The first strand can be pinned before any later test. When restricting
the family, unpin the other predecessors that are no longer needed. -/
theorem SerialLinks.first (s : SerialLinks U P A) (ne : P.Nonempty) :
    ∃ C ∈ P, Connects U C A A.ncard ∧
      ∀ Q ⊆ P \ {C}, ∀ B ⊆ A, SerialLinks (center U C) Q B := by
  obtain ⟨off,f,inj,links⟩ := s
  obtain ⟨C,c,first⟩ := Set.exists_min_image P f P.toFinite ne
  refine ⟨C,c,(links C c).unpin,?_⟩
  intro Q sub B small
  have qp : Q ⊆ P := sub.trans Set.sdiff_subset
  refine ⟨off.mono (Set.sUnion_mono qp) small,f,inj.mono qp,?_⟩
  intro D d
  have dp := qp d
  have lt : f C < f D :=
    lt_of_le_of_ne (first D dp) fun eq ↦ (sub d).2 (inj dp c eq.symm)
  have inc : C ∪ ⋃₀ {R ∈ Q | f R < f D} ⊆ ⋃₀ {R ∈ P | f R < f D} :=
    Set.union_subset (Set.subset_sUnion_of_mem ⟨c,lt⟩)
      (Set.sUnion_mono fun _ h ↦ ⟨qp h.1,h.2⟩)
  rw [← center_union]
  exact ((links D dp).fewer inc).restrict_full
    (off.mono_left (Set.subset_sUnion_of_mem dp)) small

theorem AllLinks.prepend (h : AllLinks (center U C) Q B) (dis : Disjoint C B)
    (ready : Connects (center U (⋃₀ Q)) C B B.ncard) :
    AllLinks U (insert C Q) B := by
  refine ⟨by rw [Set.sUnion_insert]; exact Set.disjoint_union_left.mpr ⟨dis,h.1⟩,?_⟩
  rintro D (rfl|d)
  · apply ready.fewer (Set.sUnion_mono _)
    rintro R ⟨mem,ne⟩
    exact mem.resolve_left ne
  have old := h.2 D d
  rw [← center_union] at old
  apply old.fewer
  rintro i ⟨R,⟨(rfl|r),ne⟩,hi⟩
  · exact .inl hi
  exact .inr ⟨R,⟨r,ne⟩,hi⟩

variable [Fintype 𝕜]

theorem secondPass_of_step (step : SelectionStep 𝕜) : SecondPass 𝕜 := by
  intro n b l hn hb
  induction l with
  | zero =>
    refine ⟨b,3,le_rfl,le_rfl,?_⟩
    intro E _ U A P _ size dir _ _
    exact ⟨∅,Set.empty_subset _,A,Set.Subset.rfl,Set.ncard_empty _,size,
      dir.subset (Set.empty_subset _),by simp [AllLinks]⟩
  | succ l ih =>
    obtain ⟨t,r,bt,hr,finish⟩ := ih
    obtain ⟨t',r',tt,rr,choose⟩ := step n t r hn (hb.trans bt) hr
    refine ⟨t',r'+1,bt.trans tt,by omega,?_⟩
    intro E _ U A P exc size dir many serial
    obtain ⟨C,c,linked,keep⟩ := serial.first ((Set.ncard_pos P.toFinite).mp (by omega))
    have dis := serial.1.mono_left (Set.subset_sUnion_of_mem c)
    have off : Disjoint (C ∪ A) (⋃₀ (P \ {C})) :=
      Set.disjoint_union_left.mpr ⟨dir.toPieces.rest c,
        serial.1.symm.mono_right (Set.sUnion_mono Set.sdiff_subset)⟩
    have enough : r' ≤ (P \ {C}).ncard := by
      rw [Set.ncard_sdiff_singleton_of_mem c]
      omega
    rw [size] at linked
    obtain ⟨R,sub,B,small,num,len,ready⟩ := choose U C A (P \ {C}) exc dis size linked
      (dir.bundle.subset Set.sdiff_subset) off enough
    have after : Direct (center U C) R := (oneReserve U P C dir.bundle c).subset sub
    obtain ⟨Q,qr,Y,yb,count,card,_,all⟩ := finish (center U C) B R
      (paddedExclusion n U C exc).1 len after num.ge (keep R sub B small)
    have left := qr.trans sub
    have inside := Set.insert_subset c (left.trans Set.sdiff_subset)
    have fresh : C ∉ Q := fun hit ↦ (left hit).2 rfl
    refine ⟨insert C Q,inside,Y,yb.trans small,by rw [Set.ncard_insert_of_notMem fresh,count],
      card,dir.subset inside,all.prepend (dis.mono_right (yb.trans small)) ?_⟩
    exact (ready.fewer (Set.sUnion_mono qr)).restrict_full (dis.mono_right small) yb

end

section

variable [Fintype 𝕜]

theorem passReduction : PassReduction 𝕜 := fun whole ↦
  ⟨firstPass_of_step (selectionStep_of_whole whole),
   secondPass_of_step (selectionStep_of_whole whole)⟩

theorem circuitReduction : CircuitReduction 𝕜 := circuitReduction_of_pass passReduction

end

section

namespace Reserve

variable {E : Type} [Fintype E] {U : Space 𝕜 E} {J C X : Set E}

/-- Independent labels on both sides of the contraction of J keep J independent. -/
theorem ind (hj : rk U J = J.ncard) (a : rk U C = C.ncard)
    (b : rk (center U J) C = C.ncard) : rk (center U C) J = J.ncard := by
  have left := Outside.pin_rank U C J
  rw [Set.union_comm] at left
  have right := Outside.pin_rank U J C
  omega

theorem skew (hj : rk U J = J.ncard) (a : rk U (X ∪ C) = (X ∪ C).ncard)
    (b : rk (center U J) (X ∪ C) = (X ∪ C).ncard) :
    rk (center U C) (X ∪ J) = rk (center U C) X + J.ncard := by
  have left := Outside.pin_rank U C (X ∪ J)
  rw [Set.union_right_comm] at left
  have right := Outside.pin_rank U J (X ∪ C)
  have := Outside.pin_rank U C X
  omega

theorem twice (U : Space 𝕜 E) (C J X : Set E) :
    rk (center (center U C) J) X + rk (center U J) C = rk (center U J) (X ∪ C) := by
  have a := Outside.pin_rank (center U C) J X
  have b := Outside.pin_rank U C (X ∪ J)
  have c := Outside.pin_rank U C J
  have d := Outside.pin_rank U J C
  have e := Outside.pin_rank U J (X ∪ C)
  rw [Set.union_right_comm] at b
  rw [Set.union_comm] at c
  omega

end Reserve

variable [Fintype 𝕜]

theorem keepLink : KeepLink 𝕜 := by
  intro E _ U S T J k dis ind link cap
  let L := center U J
  have ls : rk L S = S.ncard := by
    have := Capacity.sub_ind ind (Set.subset_union_left (s := S) (t := T))
    have eq := Outside.pin_rank U J S
    rw [link.left,link.ind] at eq
    exact (Nat.add_right_cancel eq).trans this
  have lt : rk L T = T.ncard := by
    have := Capacity.sub_ind ind (Set.subset_union_right (s := S) (t := T))
    have eq := Outside.pin_rank U J T
    rw [link.right,link.ind] at eq
    exact (Nat.add_right_cancel eq).trans this
  obtain ⟨A,asub,ta,afull,aadd⟩ := rank_extend L T S
  obtain ⟨B,bsub,sb,bfull,badd⟩ := rank_extend L S T
  rw [Set.union_comm T S] at afull
  have ia : rk L (T ∪ A) = (T ∪ A).ncard := by rw [aadd,lt,Set.ncard_union_eq ta]
  have ib : rk L (S ∪ B) = (S ∪ B).ncard := by rw [badd,ls,Set.ncard_union_eq sb]
  let C := A ∪ B
  have cl : rk L C = C.ncard :=
    Capacity.sub_ind ib (Set.union_subset_union asub (Set.Subset.refl _))
  have cu : rk U C = C.ncard := Capacity.sub_ind ind (Set.union_subset_union asub bsub)
  have xc : (S \ A) ∪ C = S ∪ B := by
    rw [show C = A ∪ B from rfl,← Set.union_assoc,Set.sdiff_union_of_subset asub]
  have yc : (T \ B) ∪ C = T ∪ A := by
    rw [show C = A ∪ B from rfl,Set.union_comm A B,← Set.union_assoc,Set.sdiff_union_of_subset bsub]
  have xy : ((S \ A) ∪ (T \ B)) ∪ C = S ∪ T := by
    ext i
    have a := @asub i
    have b := @bsub i
    simp only [C,Set.mem_union,Set.mem_sdiff]
    tauto
  have link' : LinkingSet (center U C) (S \ A) (T \ B) J := by
    refine ⟨link.off.mono_left (Set.union_subset_union Set.sdiff_subset Set.sdiff_subset),
      Reserve.ind link.ind cu cl,Reserve.skew link.ind ?_ ?_,Reserve.skew link.ind ?_ ?_⟩
    · rw [xc]
      exact Capacity.sub_ind ind (Set.union_subset_union (Set.Subset.refl _) bsub)
    · rw [xc]
      exact ib
    · rw [yc,Set.union_comm T A]
      exact Capacity.sub_ind ind (Set.union_subset_union asub (Set.Subset.refl _))
    · rw [yc]
      exact ia
  change rk L S + rk L T - rk L (S ∪ T) = k at cap
  have cx := Set.ncard_inter_add_ncard_sdiff_eq_ncard S A
  have cy := Set.ncard_inter_add_ncard_sdiff_eq_ncard T B
  rw [Set.inter_eq_right.mpr asub] at cx
  rw [Set.inter_eq_right.mpr bsub] at cy
  have cap' : capacity (center U C) (S \ A) (T \ B) J = k := by
    have x := Reserve.twice U C J (S \ A)
    have y := Reserve.twice U C J (T \ B)
    have z := Reserve.twice U C J ((S \ A) ∪ (T \ B))
    rw [xc,← show L = center U J from rfl,bfull] at x
    rw [yc,← show L = center U J from rfl,afull] at y
    rw [xy,← show L = center U J from rfl] at z
    have cc : C.ncard = A.ncard + B.ncard :=
      Set.ncard_union_eq ((dis.mono_left asub).mono_right bsub)
    unfold capacity overlap
    omega
  refine ⟨S \ A,Set.sdiff_subset,T \ B,Set.sdiff_subset,by omega,by omega,?_⟩
  rw [Set.sdiff_sdiff_cancel_left asub,Set.sdiff_sdiff_cancel_left bsub]
  exact ⟨link',cap',cap' ▸ connects_capacity (center U C) (S \ A) (T \ B) J⟩

end

section

variable [Fintype 𝕜]

variable {E : Type} [Fintype E] {U : Space 𝕜 E} {S T X Y J C A B : Set E}
    {g h k n : ℕ}

theorem exactLink : ExactLink 𝕜 := by
  intro E _ U S T k sep low high
  obtain ⟨J,link,big⟩ := maximumLink U S T k sep high
  let choices := {H : Set E | H ⊆ J ∧ k ≤ capacity U S T H}
  obtain ⟨H,⟨sub,enough⟩,best⟩ :=
    Set.exists_min_image choices Set.ncard choices.toFinite ⟨J,Set.Subset.rfl,big⟩
  have good := link.subset sub
  refine ⟨H,good,le_antisymm ?_ enough⟩
  rw [good.formula]
  rcases H.eq_empty_or_nonempty with empty|⟨e,he⟩
  · rw [empty]
    simpa [nullity] using low
  let L := H \ {e}
  have lt : L.ncard < H.ncard :=
    Set.ncard_lt_ncard ⟨Set.sdiff_subset,fun h ↦ (h he).2 rfl⟩
  have sl : L ⊆ H := Set.sdiff_subset
  have small : capacity U S T L < k :=
    lt_of_not_ge fun h ↦ lt.not_ge (best L ⟨sl.trans sub,h⟩)
  rw [(good.subset sl).formula] at small
  have cover : H ⊆ insert e L := by
    intro i hi
    by_cases eq : i = e
    · exact .inl eq
    exact .inr ⟨hi,eq⟩
  have count := (Set.ncard_le_ncard cover).trans (Set.ncard_insert_le _ _)
  have rank := Linking.mono (center U (S ∪ T)) sl
  unfold nullity at *
  omega

theorem pinShrink : PinShrink 𝕜 := by
  intro E _ U S T k sep ind high
  have low : overlap U S T ≤ k := by
    have := Capacity.card U S
    have := Capacity.card U T
    rw [Set.ncard_union_eq sep] at ind
    unfold overlap
    omega
  obtain ⟨J,link,eq⟩ := exactLink U S T k sep low high
  exact ⟨J,link,eq,keepLink U S T J k sep ind link eq⟩

end
end GroupOptimization.DeltaModularIP.Shared.geelenGerardsWhittle_aux_GGW
end
