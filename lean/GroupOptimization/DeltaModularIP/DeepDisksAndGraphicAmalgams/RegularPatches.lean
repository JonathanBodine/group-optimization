import GroupOptimization.DeltaModularIP.DeepDisksAndGraphicAmalgams.RegularPatchesHelpers

noncomputable section

namespace GroupOptimization.DeltaModularIP.Disk

open Module Function Filter GroupSFM.Machine
open scoped Classical

variable {K U E F I J O R C : Type} [Field K] {n r h : ℕ}

variable {G : Graph U E}

open PlaneWall (Sphere)

section

open Shared.Subdivision (Nodes source target Steps diff)
open Shared.Wall (Site Link lo hi)
open Shared.Tracks (col wallPoints wallSteps Mark owner)
open Shared

variable {d : Link r → ℕ}

open Shared.PathExchange

-- After shortening the remote path the selected marks still have the same
-- owners. Their distance from the boundary suffices to move them.
private theorem regularPatches_aux_reposition (l : Link r) (Y : Set (Mark d)) (h : ℕ)
    (size : 2 * Tracks.guarding h 0 ≤ r)
    (pos : ∀ v ∈ Y, Tracks.inside (owner d v) (Tracks.guarding h 0) ∧
      owner d v ≠ lo r l ∧ owner d v ≠ hi r l)
    (apart : Switch.Apart (owner d) (Tracks.far (Tracks.guarding h 0)) Y) :
    ∃ S : Set (Mark (shorten d l)), nodes (Site r) d l '' S = Y ∧
      Sum.inl (lo r l) ∉ S ∧ Sum.inl (hi r l) ∉ S ∧
      Switch.Mobile (source (lo r) (shorten d l)) (target (hi r) (shorten d l)) S h := by
  let S := nodes (Site r) d l ⁻¹' Y
  have bij := (labels (V := Site r) d l).1
  have deep (v) (hv : v ∈ S) : Tracks.inside (owner (shorten d l) v) (Tracks.guarding h 0) := by
    rw [← owners r d l v]
    exact (pos _ hv).1
  have sep : Switch.Apart (owner (shorten d l)) (Tracks.far (Tracks.guarding h 0)) S := by
    intro u hu v hv near
    rw [← owners r d l u,← owners r d l v] at near
    exact Sum.inl.inj (bij.1 (a₁ := .inl u) (a₂ := .inl v) (apart _ hu _ hv near))
  refine ⟨S,?_,fun hv ↦ (pos _ hv).2.1 rfl,fun hv ↦ (pos _ hv).2.2 rfl,?_⟩
  · apply Set.Subset.antisymm (Set.image_preimage_subset _ _)
    intro x hx
    obtain ⟨v|i,rfl⟩ := bij.2 x
    · exact ⟨v,hx,rfl⟩
    exact ((pos _ hx).2.1 rfl).elim
  intro R J _ _ small x g inj sub
  obtain ⟨t,route⟩ := Tracks.wallGuard r h 0 _ S size deep sep small x g inj sub
  refine ⟨t,fun b ↦ ?_⟩
  obtain ⟨t',star,_,hold,hit⟩ := route b
  exact ⟨t',star,hold,hit⟩

private theorem regularPatches_aux_test (D p b : ℕ) :
    ∃ δ k : ℕ, 10 ≤ δ ∧ ∀ {F : Type} [Fintype F] {r : ℕ} (d : Link r → ℕ)
      (L : RationalSpace (F ⊕ Subdivision.Steps d)) (T : Relations.Rel F (Mark d)),
      2 * δ ≤ r → RationalWall.Input D p d L → Relations.Faithful T → Relations.EvenMarks T →
      dist (bin L) (Perimeter.wallSpace d T) ≤ b →
      ∀ (X : Set (Site r)) (l : Link r), (∀ i ∈ X, Tracks.inside i δ) →
        lo r l ∉ X → hi r l ∉ X → PortCut.RankTest T (owner d) X (PortCut.internalMarks d l) k := by
  obtain ⟨h,k,bound⟩ := pathCount D p b
  let δ := Tracks.guarding h 0
  refine ⟨max 10 δ,Fintype.card (Perimeter.Shade δ) * k,le_max_left _ _,?_⟩
  intro F _ r d L T tall hyp faith ev cost X l deep left right
  have proper := Perimeter.colors r δ
  refine colorTrials T (owner d) X (PortCut.internalMarks d l) (Tracks.far δ)
    (Perimeter.shade δ) k faith (fun P _ near ↦ proper.unique (proper.self P) near) ?_
  intro Y sub apart tr
  obtain ⟨S,eq,hl,hr,moves⟩ := regularPatches_aux_reposition l Y h (by omega) (by
    intro v hv
    have hx : owner d v ∈ X := sub hv
    refine ⟨?_,fun e ↦ left (e ▸ hx),fun e ↦ right (e ▸ hx)⟩
    have := deep _ hx
    unfold Tracks.inside at this ⊢
    omega) apart
  rw [← eq] at tr ⊢
  exact (Set.ncard_image_le).trans (bound (lo r) (hi r) d l L T S hyp.1 hyp.2.1 hyp.2.2
    (Detour.wallBypass r l (by omega)) (wallBalance r d l T (by omega) ev) cost hl hr moves tr)

private def regularPatches_aux_table [Fintype U] (v : Mark d ≃ U) (A : Readings (ZMod 2) U F) :
    A.T →ₗ[ZMod 2] Bits (F ⊕ Mark d) where
  toFun z := Sum.elim z.val (A.P z ∘ v)
  map_add' x y := by ext (i|i) <;> simp
  map_smul' c x := by ext (i|i) <;> simp

private theorem regularPatches_aux_faith [Fintype U] (v : Mark d ≃ U) (A : Readings (ZMod 2) U F) :
    Relations.Faithful (LinearMap.range (regularPatches_aux_table v A)) ∧
    Relations.EvenMarks (LinearMap.range (regularPatches_aux_table v A)) := by
  constructor
  · rintro _ ⟨x,rfl⟩ _ ⟨y,rfl⟩ h
    exact congrArg _ (show x = y from Subtype.ext h)
  rintro _ ⟨x,rfl⟩
  exact (Equiv.sum_comp v (A.P x)).trans (A.zeroSum x)

private theorem regularPatches_aux_lower [Fintype E] (V : BinarySpace E) (P H A B : Set E)
    (sub : H ⊆ P) (m : ℕ) (rank : finrank (ZMod 2) (pins V H) = m)
    (sa : ∀ x ∈ pins V H, (∀ i ∈ A, x i = 0) → x = 0)
    (sb : ∀ x ∈ pins V H, (∀ i ∈ B, x i = 0) → x = 0) :
    TableCut.Lower V P A B m := by
  obtain ⟨J,hj,same,ind⟩ := Grid.Maximum.basis V ∅ H
  have zero : Shared.Mark.rk V ∅ = 0 :=
    Nat.eq_zero_of_le_zero ((Grid.Capacity.card V ∅).trans_eq (Set.ncard_empty _))
  rw [Set.empty_union,Set.empty_union] at same
  rw [Set.empty_union,zero,zero_add] at ind
  have eq : pins V J = pins V H := Grid.center_eq_of_rank hj same
  have span (C : Set E) (s : ∀ x ∈ pins V H, (∀ i ∈ C, x i = 0) → x = 0) :
      TableCut.Spans V (C ∪ J) := by
    have bot : pins V (C ∪ J) = ⊥ := by
      apply eq_bot_iff.mpr
      intro x hx
      apply s
      · rw [← eq]
        exact ⟨hx.1,LinearMap.mem_ker.mpr (funext fun i ↦
          congrFun (LinearMap.mem_ker.mp hx.2) ⟨i,.inr i.2⟩)⟩
      exact fun i hi ↦ congrFun (LinearMap.mem_ker.mp hx.2) ⟨i,.inl hi⟩
    have dim := Binary.finrank_map_add_finrank_inf_ker V
      (read (ZMod 2) (Subtype.val : ↥(C ∪ J) → E))
    unfold pins at bot
    rw [bot,finrank_bot,add_zero] at dim
    exact dim
  refine TableCut.converse V P A B J m ⟨hj.trans sub,ind,?_,span _ sa,span _ sb⟩
  rw [same,← rank]
  exact Binary.finrank_map_add_finrank_inf_ker V (read (ZMod 2) (Subtype.val : H → E))

private theorem regularPatches_aux_pins [Fintype F] [Fintype U] (v : Mark d ≃ U)
    (A : Readings (ZMod 2) U F) (Y : Set F) :
    finrank (ZMod 2) (pins (LinearMap.range (regularPatches_aux_table v A)) (Sum.inl '' Y)) =
      finrank (ZMod 2) (pins A.T Y) := by
  let T := pins (LinearMap.range (regularPatches_aux_table v A)) (Sum.inl '' Y)
  let g := Relations.phys F (Mark d)
  have eq : T.map g = pins A.T Y := by
    ext x
    constructor
    · rintro ⟨_,⟨⟨z,rfl⟩,hz⟩,rfl⟩
      exact ⟨z.property,LinearMap.mem_ker.mpr (funext fun i ↦
        congrFun (LinearMap.mem_ker.mp hz) ⟨_,i.val,i.property,rfl⟩)⟩
    intro hx
    refine ⟨_,⟨⟨⟨x,hx.1⟩,rfl⟩,LinearMap.mem_ker.mpr ?_⟩,rfl⟩
    funext j
    obtain ⟨_,i,hi,rfl⟩ := j
    exact congrFun (LinearMap.mem_ker.mp hx.2) ⟨i,hi⟩
  have ker : T ⊓ LinearMap.ker g = ⊥ := by
    apply eq_bot_iff.mpr
    intro x hx
    exact (regularPatches_aux_faith v A).1 hx.1.1 (Submodule.zero_mem _) ((LinearMap.mem_ker.mp hx.2).trans
      (map_zero g).symm)
  have dim := Binary.finrank_map_add_finrank_inf_ker T g
  rw [ker,eq,finrank_bot,add_zero] at dim
  exact dim.symm

private theorem regularPatches_aux_lowerTest [Fintype F] [Fintype U] (v : Mark d ≃ U)
    (A : Readings (ZMod 2) U F) (Y : Set F) (m : ℕ) (rank : finrank (ZMod 2) (pins A.T Y) = m)
    (X Z : Set (Mark d))
    (test : ∀ z : A.T, z.val ∈ pins A.T Y →
      ((∀ i ∈ X, A.P z (v i) = 0) → z = 0) ∧ ((∀ i ∈ Z, A.P z (v i) = 0) → z = 0)) :
    TableCut.Lower (LinearMap.range (regularPatches_aux_table v A)) (PotentialTable.physical F (Mark d))
      (Sum.inr '' X) (Sum.inr '' Z) m := by
  refine regularPatches_aux_lower _ _ (Sum.inl '' Y) _ _ (Set.image_subset_range _ _) _
    ((regularPatches_aux_pins v A Y).trans rank) ?_ ?_ <;>
    rintro _ ⟨⟨z,rfl⟩,hz⟩ zero
  all_goals
    have mem : z.val ∈ pins A.T Y := ⟨z.property,LinearMap.mem_ker.mpr (funext fun i ↦
      congrFun (LinearMap.mem_ker.mp hz) ⟨_,i.val,i.property,rfl⟩)⟩
    suffices z = 0 by rw [this,map_zero]
  · exact (test z mem).1 fun i hi ↦ zero _ ⟨i,hi,rfl⟩
  · exact (test z mem).2 fun i hi ↦ zero _ ⟨i,hi,rfl⟩

private theorem regularPatches_aux_cost [Fintype U] [Fintype E] [Fintype F]
    (v : Mark d ≃ U) (e : Subdivision.Steps d ≃ E)
    (h : ∀ i, G.tail (e i) = v (source (lo r) d i) ∧ G.head (e i) = v (target (hi r) d i))
    (A : Readings (ZMod 2) U F) (V : BinarySpace (E ⊕ F)) (att : Attached G A V)
    (L : RationalSpace (E ⊕ F)) :
    dist (bin (Replication.copies L (regularSquare_aux_switch F e)))
      (Perimeter.wallSpace d (LinearMap.range (regularPatches_aux_table v A))) ≤ dist (bin L) V := by
  let l := regularSquare_aux_switch F e
  let T := LinearMap.range (regularPatches_aux_table v A)
  have att' := regularSquare_aux_attached att.1 v e h T A
    (fun z ↦ ⟨z,rfl⟩) (by rintro _ ⟨z,rfl⟩; exact ⟨z,rfl⟩)
  have same : V = Replication.copies (Perimeter.wallSpace d T) l.symm :=
    Submodule.ext fun x ↦ (att.2 x).trans (att'.2 x).symm
  have eq : Replication.copies V l = Perimeter.wallSpace d T := by
    rw [same,Replication.copies_leftInverse _ l.symm_apply_apply]
  rw [bin_eq,Replication.modTwo_copies l.surjective,← eq]
  exact Binary.distance_map_le _ _ (Replication.read (ZMod 2) l)

private theorem regularPatches_aux_remote [Fintype U] [Fintype E] [Fintype F]
    {D p b δ k m : ℕ}
    (test : ∀ {r : ℕ} (d : Link r → ℕ)
      (L : RationalSpace (F ⊕ Subdivision.Steps d)) (T : Relations.Rel F (Mark d)),
      2 * δ ≤ r → RationalWall.Input D p d L → Relations.Faithful T → Relations.EvenMarks T →
      dist (bin L) (Perimeter.wallSpace d T) ≤ b →
      ∀ (X : Set (Site r)) (l : Link r), (∀ i ∈ X, Tracks.inside i δ) →
        lo r l ∉ X → hi r l ∉ X → PortCut.RankTest T (owner d) X (PortCut.internalMarks d l) k)
    (H : Wall G r) (L : RationalSpace (E ⊕ F))
    (A : Readings (ZMod 2) U F) (V : BinarySpace (E ⊕ F))
    (data : patchData D p b H L A V) (big : 2 * δ ≤ r)
    (f : ↥(H.omittedᶜ)) (x : Fin m ↪ Point r) (u : Fin m → U) (Y : Set F)
    (away : ∀ i, x i ≠ f.val.val.1 ∧ x i ≠ f.val.val.2)
    (deep : ∀ i, δ ≤ (x i).val.1 ∧ (x i).val.1 + δ ≤ 2*r ∧
      δ ≤ (x i).val.2 ∧ (x i).val.2 + δ ≤ r)
    (part : ∀ i, H.owns (x i) (u i))
    (rank : finrank (ZMod 2) (pins A.T Y) = m)
    (inj : ∀ z : A.T, z.val ∈ pins A.T Y →
      ((∀ i, A.P z (u i) = 0) → z = 0) ∧
      ((∀ a ∈ (H.route f).internal, A.P z a = 0) → z = 0)) : m ≤ k := by
  obtain ⟨whole,all,forward,cap,grad,none,att,cost⟩ := data
  obtain ⟨d,s,v,e,coords,owns,_,⟨t,path⟩,edges⟩ := regularSquare_aux_labels H whole all forward
  obtain ⟨l,rfl⟩ := t.surjective f
  let T := LinearMap.range (regularPatches_aux_table v A)
  let X := s ⁻¹' Set.range x
  have left : lo r l ∉ X := by
    rintro ⟨i,hi⟩
    apply (away i).1
    rw [(path l).1,hi]
  have right : hi r l ∉ X := by
    rintro ⟨i,he⟩
    apply (away i).2
    rw [(path l).1,he]
  obtain ⟨faith,ev⟩ := regularPatches_aux_faith v A
  have check := test d _ T big (regularSquare_aux_input v e edges L cap grad none) faith ev
    ((regularPatches_aux_cost v e edges A V att L).trans cost) X l (by
      rintro i ⟨j,hj⟩
      have a := deep j
      rw [hj,coords] at a
      exact a) left right
  let y := v.symm ∘ u
  have owner' (i) : s (owner d (y i)) = x i := by
    have a := owns (y i)
    rw [show v (y i) = u i from v.apply_symm_apply _] at a
    exact regularSquare_aux_owners H a (part i)
  refine (PortCut.lowerTest T _ X _ k (PortCut.spans faith)).mp check _ _ m
    ⟨⟨?_,?_⟩,Set.Subset.rfl⟩ (regularPatches_aux_lowerTest v A Y m rank (Set.range y) _ ?_)
  · rintro _ ⟨_,⟨i,rfl⟩,rfl⟩
    exact ⟨_,⟨i,(owner' i).symm⟩,rfl⟩
  · rintro a b ⟨_,⟨i,rfl⟩,h⟩ ⟨_,⟨j,rfl⟩,h'⟩ eq
    obtain rfl := Sum.inr.inj h
    obtain rfl := Sum.inr.inj h'
    exact congrArg y (x.injective ((owner' i).symm.trans ((congrArg s eq).trans (owner' j))))
  intro z hz
  refine ⟨fun h ↦ (inj z hz).1 fun i ↦ ?_,fun h ↦ (inj z hz).2 fun a ha ↦ ?_⟩
  · simpa only [y,comp_apply,v.apply_symm_apply] using h (y i) ⟨i,rfl⟩
  rw [← (path l).2.1] at ha
  obtain ⟨j,rfl⟩ := ha
  exact h _ ⟨j,rfl⟩

-- The two kernels give a large subspace on which the cut is an exact
-- splitting. The physical labels determine the two summands uniquely.
private theorem regularPatches_aux_cut [Fintype F] [Fintype U] (v : Mark d ≃ U)
    (A : Readings (ZMod 2) U F) (X Y : Set (Mark d)) (k : ℕ)
    (L R : Set (F ⊕ Mark d))
    (cover : PotentialTable.physical F (Mark d) ⊆ L ∪ R)
    (left : Sum.inr '' X ⊆ L) (right : Sum.inr '' Y ⊆ R)
    (budget : let T := LinearMap.range (regularPatches_aux_table v A)
              Shared.Mark.rk T L + Shared.Mark.rk T R ≤ finrank (ZMod 2) T + k) :
    ∃ (W : Submodule (ZMod 2) A.T) (Z : Set F),
      finrank (ZMod 2) A.T ≤ finrank (ZMod 2) W + k ∧
      ∀ w ∈ W, ∃ a b : A.T, a.val = Z.indicator w.val ∧ b.val = Zᶜ.indicator w.val ∧
        (∀ i ∈ Y, A.P a (v i) = 0) ∧ (∀ i ∈ X, A.P b (v i) = 0) := by
  let f := regularPatches_aux_table v A
  let g (M : Set (F ⊕ Mark d)) := (Binary.restrictCoords (ZMod 2) M).comp f
  let K (M) := LinearMap.ker (g M)
  have van {M} {z : A.T} (h : z ∈ K M) (i) (hi : i ∈ M) : f z i = 0 :=
    congrFun (LinearMap.mem_ker.mp h) ⟨i,hi⟩
  let Z := Sum.inl ⁻¹' L
  have other (i : F) (h : i ∉ Z) : Sum.inl i ∈ R := (cover ⟨i,rfl⟩).resolve_left h
  have ker : K R ⊓ K L = ⊥ := by
    apply eq_bot_iff.mpr
    intro z hz
    refine Subtype.ext (funext fun i ↦ ?_)
    rcases cover (show Sum.inl i ∈ PotentialTable.physical F (Mark d) from ⟨i,rfl⟩) with h|h
    · exact van hz.2 _ h
    exact van hz.1 _ h
  refine ⟨K R ⊔ K L,Z,?_,?_⟩
  · have dim (M) : Shared.Mark.rk (LinearMap.range f) M + finrank (ZMod 2) (K M) =
        finrank (ZMod 2) A.T := by
      have h := (g M).finrank_range_add_finrank_ker
      unfold g at h
      rw [LinearMap.range_comp] at h
      exact h
    have sum := Submodule.finrank_sup_add_finrank_inf_eq (K R) (K L)
    rw [ker,finrank_bot] at sum
    have cap := f.finrank_range_le
    have := dim R
    have := dim L
    dsimp only at budget
    change Shared.Mark.rk (LinearMap.range f) L + Shared.Mark.rk
      (LinearMap.range f) R ≤ finrank (ZMod 2) (LinearMap.range f) + k at budget
    omega
  intro w hw
  obtain ⟨a,ha,b,hb,rfl⟩ := Submodule.mem_sup.mp hw
  refine ⟨a,b,?_,?_,fun i hi ↦ van ha _ (right ⟨i,hi,rfl⟩),
    fun i hi ↦ van hb _ (left ⟨i,hi,rfl⟩)⟩
  all_goals
    funext i
    by_cases h : i ∈ Z
    · have hz : b.val i = 0 := van hb _ h
      simp [h,hz]
    · have hz : a.val i = 0 := van ha _ (other i h)
      simp [h,hz]

private theorem regularPatches_aux_sum [Fintype F] {T : BinarySpace F} {Q : Set (Set F)}
    (parts : Parts T Q) (x : T) (J : Set (Set F)) (hj : J ⊆ Q) :
    (⋃₀ J).indicator x.val ∈ T ∧
    ∀ (P : T →ₗ[ZMod 2] Bits U) (u : U),
      (∀ q ∈ J, ∀ z : T, support z.val ⊆ q → P z u = 0) →
      ∀ z : T, support z.val ⊆ ⋃₀ J → P z u = 0 := by
  have split (z : T) :
      (⋃₀ J).indicator z.val = ∑ q : J, q.val.indicator z.val := by
    funext i
    rw [Finset.sum_apply]
    by_cases h : i ∈ ⋃₀ J
    · obtain ⟨q,hq,hi⟩ := h
      rw [Finset.sum_eq_single_of_mem (⟨q,hq⟩ : J) (Finset.mem_univ _) ?_]
      · rw [Set.indicator_of_mem (show i ∈ ⋃₀ J from ⟨q,hq,hi⟩),Set.indicator_of_mem hi]
      intro p _ ne
      exact Set.indicator_of_notMem (fun h ↦ ne (Subtype.ext
        ((parts.2.1 i).unique ⟨hj p.property,h⟩ ⟨hj hq,hi⟩))) _
    rw [Set.indicator_of_notMem h]
    exact (Finset.sum_eq_zero fun q _ ↦
      Set.indicator_of_notMem (fun h' ↦ h ⟨_,q.property,h'⟩) _).symm
  constructor
  · rw [split]
    exact Submodule.sum_mem _ fun q _ ↦ parts.2.2 _ (hj q.property) _ x.property
  intro P u zero z sub
  let f (q : J) : T := ⟨q.val.indicator z.val,parts.2.2 _ (hj q.property) _ z.property⟩
  have eq : z = ∑ q, f q := by
    apply Subtype.ext
    rw [Submodule.coe_sum]
    exact (Set.indicator_eq_self.2 sub).symm.trans (split z)
  rw [eq,map_sum,Finset.sum_apply]
  exact Finset.sum_eq_zero fun q _ ↦ zero _ q.property _ (fun _ h ↦
    Classical.byContradiction fun hn ↦ h (Set.indicator_of_notMem hn _))

private theorem regularPatches_aux_cover [Fintype F] {T : BinarySpace F} {Q : Set (Set F)}
    (parts : Parts T Q) (W : Submodule (ZMod 2) T) {k : ℕ}
    (bound : finrank (ZMod 2) T ≤ finrank (ZMod 2) W + k) :
    ∃ J ⊆ Q, J.ncard ≤ k ∧
      ∀ z : T, ∃ w ∈ W, ∃ u : T, support u.val ⊆ ⋃₀ J ∧ w + u = z := by
  let H (J : Set (Set F)) : Submodule (ZMod 2) T := {
    carrier := {z | ∀ i, i ∉ ⋃₀ J → z.val i = 0}
    zero_mem' := fun _ _ ↦ rfl
    add_mem' := fun {x y} hx hy i hi ↦ by
      change x.val i + y.val i = 0
      rw [hx _ hi,hy _ hi,zero_add]
    smul_mem' := fun c x hx i hi ↦ by
      change c • x.val i = 0
      rw [hx _ hi,smul_zero] }
  let ok := {J : Set (Set F) | J ⊆ Q ∧
    finrank (ZMod 2) W + J.ncard ≤ finrank (ZMod 2) (W ⊔ H J : Submodule (ZMod 2) T)}
  obtain ⟨J,hJ,best⟩ := Set.exists_max_image ok Set.ncard ok.toFinite
    ⟨∅,Set.empty_subset _,by rw [Set.ncard_empty,add_zero]; exact Submodule.finrank_mono le_sup_left⟩
  have low := hJ.2
  have high := (W ⊔ H J : Submodule (ZMod 2) T).finrank_le
  refine ⟨J,hJ.1,by omega,fun z ↦ ?_⟩
  have all : z ∈ W ⊔ H J := by
    have split : z = ∑ q : Q, (⟨q.val.indicator z.val,
        parts.2.2 _ q.property _ z.property⟩ : T) := by
      apply Subtype.ext
      rw [Submodule.coe_sum]
      funext i
      rw [Finset.sum_apply]
      obtain ⟨q,⟨hq,hi⟩,unique⟩ := parts.2.1 i
      rw [Finset.sum_eq_single_of_mem (⟨q,hq⟩ : Q) (Finset.mem_univ _) ?_]
      · exact (Set.indicator_of_mem hi _).symm
      intro p _ ne
      exact Set.indicator_of_notMem (fun h ↦ ne (Subtype.ext (unique _ ⟨p.property,h⟩))) _
    rw [split]
    refine Submodule.sum_mem _ fun q _ ↦ ?_
    let K := insert q.val J
    have grow : W ⊔ H J ≤ W ⊔ H K := by
      refine sup_le_sup_left ?_ _
      intro x hx i hi
      exact hx i (fun h ↦ hi (Set.sUnion_mono (Set.subset_insert _ _) h))
    have eq : W ⊔ H J = W ⊔ H K := by
      by_cases h : q.val ∈ J
      · rw [show K = J from Set.insert_eq_of_mem h]
      apply Submodule.eq_of_le_of_finrank_le grow
      by_contra! large
      have hk : K.ncard = J.ncard + 1 := Set.ncard_insert_of_notMem h
      have := best K ⟨Set.insert_subset q.property hJ.1,by omega⟩
      omega
    rw [eq]
    apply Submodule.mem_sup_right
    intro i hi
    exact Set.indicator_of_notMem (fun h ↦ hi ⟨_,Set.mem_insert _ _,h⟩) _
  obtain ⟨w,hw,u,hu,e⟩ := Submodule.mem_sup.mp all
  exact ⟨w,hw,u,fun i hi ↦ Classical.byContradiction fun hn ↦ hi (hu i hn),e⟩

private theorem regularPatches_aux_mask [Fintype F] [Fintype U] (A : Readings (ZMod 2) U F)
    {Q J : Set (Set F)} (parts : Parts A.T Q) (hj : J ⊆ Q)
    (W : Submodule (ZMod 2) A.T) (Z X : Set F) (Y : Set U)
    (avoid : ∀ u ∈ Y, ∀ q ∈ J, ∀ z : A.T, support z.val ⊆ q → A.P z u = 0)
    (cover : ∀ z : A.T, ∃ w ∈ W, ∃ u : A.T, support u.val ⊆ ⋃₀ J ∧ w + u = z)
    (split : ∀ w ∈ W, ∃ a : A.T, a.val = Z.indicator w.val ∧
      ∀ u ∈ Y, A.P (w-a) u = 0)
    (defX : X = Z \ ⋃₀ J) :
    ∃ f : A.T →ₗ[ZMod 2] A.T, (∀ z, (f z).val = X.indicator z.val) ∧
      ∀ z, ∀ u ∈ Y, A.P (z-f z) u = 0 := by
  let B := ⋃₀ J
  have each (z : A.T) : ∃ t : A.T, t.val = X.indicator z.val ∧ ∀ u ∈ Y, A.P (z-t) u = 0 := by
    obtain ⟨w,hw,c,hc,rfl⟩ := cover z
    obtain ⟨a,ha,zero⟩ := split w hw
    let b : A.T := ⟨B.indicator a.val,(regularPatches_aux_sum (U := U) parts a J hj).1⟩
    refine ⟨a-b,?_,fun u hu ↦ ?_⟩
    · funext i
      change a.val i - B.indicator a.val i = X.indicator (w.val + c.val) i
      rw [show X = Z \ B from defX]
      by_cases hi : i ∈ B
      · simp [hi]
      have ci : c.val i = 0 := Classical.byContradiction fun nz ↦ hi (hc nz)
      by_cases hz : i ∈ Z <;> simp [ha,hz,hi,ci]
    have off := (regularPatches_aux_sum parts a J hj).2 A.P u (avoid u hu)
    have hb : support b.val ⊆ B := fun i hi ↦
      Classical.byContradiction fun hn ↦ hi (Set.indicator_of_notMem hn _)
    rw [show w + c - (a - b) = w - a + c + b by abel,map_add,map_add,Pi.add_apply,
      Pi.add_apply,zero u hu,off c hc,off b hb,zero_add,zero_add]
  choose f hf vanish using each
  refine ⟨⟨⟨f,?_⟩,?_⟩,hf,vanish⟩
  · intro x y
    apply Subtype.ext
    funext i
    change (f (x+y)).val i = (f x).val i + (f y).val i
    by_cases h : i ∈ X <;> simp [hf,h]
  intro a x
  apply Subtype.ext
  funext i
  change (f (a • x)).val i = a • (f x).val i
  by_cases h : i ∈ X <;> simp [hf,h]

-- Erase on the exceptional set and put the entire lost sum at the corner.
private def regularPatches_aux_repair [Fintype U] (Y : Set U) (o : U) : Bits U →ₗ[ZMod 2] Bits U where
  toFun x := Pi.single o (∑ i, Y.indicator x i) - Y.indicator x
  map_add' x y := by
    have h : Y.indicator (x+y) = Y.indicator x + Y.indicator y := by
      ext i
      by_cases h : i ∈ Y <;> simp [h]
    ext i
    by_cases eq : i = o <;> simp [h,Finset.sum_add_distrib,eq] <;> abel
  map_smul' c x := by
    have h : Y.indicator (c • x) = c • Y.indicator x := by
      ext i
      by_cases h : i ∈ Y <;> simp [h]
    rw [h]
    simp only [Pi.smul_apply,← Finset.smul_sum,smul_sub]
    ext i
    by_cases eq : i = o <;> simp [eq]

private theorem regularPatches_aux_change [Fintype U] [Fintype F] (A : Readings (ZMod 2) U F)
    (f : A.T →ₗ[ZMod 2] A.T) (Y : Set U) (o : U)
    (W : Submodule (ZMod 2) A.T) (k : ℕ) (cost : finrank (ZMod 2) A.T ≤ finrank (ZMod 2) W + k)
    (van : ∀ w ∈ W, w ∈ LinearMap.range f → ∀ u ∈ Y, A.P w u = 0) :
    ∃ P : A.T →ₗ[ZMod 2] Bits U,
      (∀ z, ∑ u, P z u = 0) ∧ finrank (ZMod 2) (LinearMap.range (P-A.P)) ≤ k ∧
      (∀ z u, P z u ≠ A.P z u → u = o ∨ u ∈ Y) ∧
      ∀ z u, u ≠ o → u ∈ Y → P z u = A.P (z-f z) u := by
  let g := (regularPatches_aux_repair Y o).comp A.P
  refine ⟨A.P + g.comp f,?_,?_,?_,?_⟩
  · intro z
    simp [g,regularPatches_aux_repair,Finset.sum_add_distrib,A.zeroSum,Finset.sum_sub_distrib,Pi.single_apply]
  · have ker : W ⊓ LinearMap.range f ≤ LinearMap.range f ⊓ LinearMap.ker g := by
      intro w hw
      refine ⟨hw.2,LinearMap.mem_ker.mpr ?_⟩
      have eq : Y.indicator (A.P w) = 0 := by
        funext u
        by_cases h : u ∈ Y
        · exact (Set.indicator_of_mem h _).trans (van w hw.1 hw.2 u h)
        exact Set.indicator_of_notMem h _
      simp [g,regularPatches_aux_repair,eq]
    have := Submodule.finrank_mono ker
    have := Submodule.finrank_sup_add_finrank_inf_eq W (LinearMap.range f)
    have := (W ⊔ LinearMap.range f : Submodule (ZMod 2) A.T).finrank_le
    have := Binary.finrank_map_add_finrank_inf_ker (LinearMap.range f) g
    rw [add_sub_cancel_left,LinearMap.range_comp]
    omega
  · intro z u ne
    by_cases h : u = o
    · exact Or.inl h
    exact Or.inr (Classical.byContradiction fun hn ↦ ne (by
      simp [g,regularPatches_aux_repair,Pi.single_eq_of_ne h,Set.indicator_of_notMem hn]))
  intro z u ne hy
  simp [g,regularPatches_aux_repair,Pi.single_eq_of_ne ne,Set.indicator_of_mem hy,sub_eq_add_neg]

private theorem regularPatches_aux_refine {T : BinarySpace F} {Q : Set (Set F)} (parts : Parts T Q)
    (X : Set F) (f : T →ₗ[ZMod 2] T) (hf : ∀ z, (f z).val = X.indicator z.val) :
    ∃ Q', Parts T Q' ∧ (∀ p ∈ Q', ∃ q ∈ Q, p ⊆ q) ∧ ∀ p ∈ Q', p ⊆ X ∨ p ⊆ Xᶜ := by
  let Q' := {p : Set F | p.Nonempty ∧ ∃ q ∈ Q, p = q ∩ X ∨ p = q ∩ Xᶜ}
  refine ⟨Q',⟨fun p h ↦ h.1,fun i ↦ ?_,?_⟩,?_,?_⟩
  · obtain ⟨q,⟨hq,hi⟩,uniq⟩ := parts.2.1 i
    by_cases h : i ∈ X
    · refine ⟨q ∩ X,⟨⟨⟨i,hi,h⟩,q,hq,.inl rfl⟩,hi,h⟩,?_⟩
      rintro _ ⟨⟨_,p,hp,rfl|rfl⟩,a,b⟩
      · rw [uniq p ⟨hp,a⟩]
      exact (b h).elim
    refine ⟨q ∩ Xᶜ,⟨⟨⟨i,hi,h⟩,q,hq,.inr rfl⟩,hi,h⟩,?_⟩
    rintro _ ⟨⟨_,p,hp,rfl|rfl⟩,a,b⟩
    · exact (h b).elim
    rw [uniq p ⟨hp,a⟩]
  · rintro _ ⟨_,q,hq,rfl|rfl⟩ z hz
    · let w : T := ⟨_,parts.2.2 q hq z hz⟩
      have eq : (q ∩ X).indicator z = (f w).val := by
        rw [hf]
        funext i
        by_cases h : i ∈ X <;> by_cases hi : i ∈ q <;> simp [w,h,hi]
      rw [eq]
      exact (f w).property
    let w : T := ⟨_,parts.2.2 q hq z hz⟩
    have eq : (q ∩ Xᶜ).indicator z = (w-f w).val := by
      change _ = w.val - (f w).val
      rw [hf]
      funext i
      by_cases h : i ∈ X <;> by_cases hi : i ∈ q <;> simp [w,h,hi]
    rw [eq]
    exact (w-f w).property
  · rintro p ⟨_,q,hq,rfl|rfl⟩ <;> exact ⟨q,hq,Set.inter_subset_left⟩
  rintro p ⟨_,q,hq,rfl|rfl⟩
  · exact Or.inl Set.inter_subset_right
  exact Or.inr Set.inter_subset_right

private theorem regularPatches_aux_avoid [Fintype F] {Q J : Set (Set F)}
    (H : Wall G r) {T : BinarySpace F} (P : T →ₗ[ZMod 2] Bits U)
    (s : Site r ≃ Point r) (coords : ∀ i, (s i).val = (col i,Tracks.row i))
    (X : Set (Point r)) (Z : Set (Site r)) (a k : ℕ) (loc : localParts H P Q X a)
    (hj : J ⊆ Q) (few : J.ncard ≤ k)
    (inside : ∀ i ∈ Z, s i ∈ central r 1000 ∧ s i ∉ X) :
    ∃ C : Set (Site r), C.ncard ≤ k * Fintype.card (Perimeter.Shade a) ∧
      ∀ i ∈ Z, i ∉ C → ∀ q ∈ J, s i ∉ active H P q ∅ := by
  let C := {i ∈ Z | ∃ q ∈ J, s i ∈ active H P q ∅}
  choose q hq live using fun i : C ↦ i.property.2
  let key (i : C) : J × Perimeter.Shade a := (⟨q i,hq i⟩,Perimeter.shade a i.val)
  have inj : Injective key := by
    intro i j h
    have eq : q i = q j := congrArg Subtype.val (congrArg Prod.fst h)
    obtain ⟨ci,oi⟩ := inside _ i.property.1
    have hi : s i.val ∈ active H P (q i) ∅ \ X := ⟨live i,oi⟩
    have hj' : s j.val ∈ active H P (q i) ∅ \ X :=
      ⟨eq.symm ▸ live j,(inside _ j.property.1).2⟩
    have near := loc _ (hj (hq i)) ⟨_,hi,ci⟩ _ hi _ hj'
    apply Subtype.ext
    have color := Perimeter.colors r a
    refine color.unique (color.self _) ?_ (congrArg Prod.snd h)
    simp only [wallDist,coords,Nat.dist] at near
    unfold Tracks.far Tracks.within Tracks.close
    omega
  refine ⟨C,?_,fun i hi hn u hu h ↦ hn ⟨hi,u,hu,h⟩⟩
  have b := Fintype.card_le_of_injective key inj
  rw [Fintype.card_prod,disjointNonsingularBlocks_aux_card,disjointNonsingularBlocks_aux_card] at b
  exact b.trans (Nat.mul_le_mul_right _ few)

private theorem regularPatches_aux_active (H : Wall G r) {T : BinarySpace F} {P P' : T →ₗ[ZMod 2] Bits U}
    {Q Q' : Set (Set F)} {B S : Set (Point r)} {o : Point r} {a : ℕ}
    (loc : localParts H P Q B a)
    (inside : S ⊆ central r 1000) (away : o ∉ S)
    (refineQ : ∀ q' ∈ Q', ∃ q ∈ Q, q' ⊆ q)
    (edit : ∀ z u, P' z u ≠ P z u → u = H.vertex o ∨ ∃ i ∈ B, H.owns i u)
    (clear : ∀ q ∈ Q', (active H P' q ∅ ∩ S).Nonempty →
      ∀ z : T, support z.val ⊆ q →
      ∀ u, u ≠ H.vertex o → (∃ i ∈ B, H.owns i u) → P' z u = 0) :
    ∀ q ∈ Q', (active H P' q ∅ ∩ S).Nonempty →
      diameterAtMost (active H P' q {H.vertex o}) a := by
  rintro q hq hit
  obtain ⟨q₀,h₀,sub⟩ := refineQ q hq
  have inc : active H P' q {H.vertex o} ⊆ active H P q₀ ∅ \ B := by
    rintro p ⟨u,hu,own,z,hz,ne⟩
    have miss : ¬ ∃ i ∈ B, H.owns i u := fun h ↦ ne (clear q hq hit z hz u hu h)
    refine ⟨⟨u,by simp,own,z,hz.trans sub,?_⟩,fun h ↦ miss ⟨p,h,own⟩⟩
    exact fun eq ↦ (edit z u fun e ↦ ne (e.trans eq)).elim hu miss
  obtain ⟨p,⟨u,_,own,z,hz,ne⟩,hp⟩ := hit
  have hu : u ≠ H.vertex o := by
    rintro rfl
    exact away ((regularSquare_aux_owners H own (.inl rfl)) ▸ hp)
  have bound := loc _ h₀ ⟨p,inc ⟨u,hu,own,z,hz,ne⟩,inside hp⟩
  exact fun x hx y hy ↦ bound _ (inc hx) _ (inc hy)

private theorem regularPatches_aux_modify [Fintype U] [Fintype F] (H : Wall G r)
    (A : Readings (ZMod 2) U F) (Q : Set (Set F)) (B S : Set (Point r))
    (o : Point r) (a k : ℕ) (parts : Parts A.T Q) (loc : localParts H A.P Q B a)
    (inside : S ⊆ central r 1000) (off : Disjoint S B) (away : o ∉ S)
    (W : Submodule (ZMod 2) A.T) (Z : Set F) (J : Set (Set F)) (hj : J ⊆ Q)
    (cost : finrank (ZMod 2) A.T ≤ finrank (ZMod 2) W + k)
    (cover : ∀ z : A.T, ∃ w ∈ W, ∃ u : A.T, support u.val ⊆ ⋃₀ J ∧ w + u = z)
    (avoid : ∀ i ∈ S, ∀ q ∈ J, i ∉ active H A.P q ∅)
    (split : ∀ w ∈ W, ∃ x y : A.T, x.val = Z.indicator w.val ∧ y.val = Zᶜ.indicator w.val ∧
      (∀ u, (∃ i ∈ B, H.owns i u) → A.P x u = 0) ∧ (∀ u, (∃ i ∈ S, H.owns i u) → A.P y u = 0)) :
    ∃ (Q' : Set (Set F)) (P : A.T →ₗ[ZMod 2] Bits U),
      (∀ z, ∑ u, P z u = 0) ∧ Parts A.T Q' ∧ (∀ q' ∈ Q', ∃ q ∈ Q, q' ⊆ q) ∧
      finrank (ZMod 2) (LinearMap.range (P-A.P)) ≤ k ∧
      (∀ z u, P z u ≠ A.P z u → u = H.vertex o ∨ ∃ v ∈ B, H.owns v u) ∧
      ∀ q ∈ Q', (active H P q ∅ ∩ S).Nonempty →
        diameterAtMost (active H P q {H.vertex o}) a := by
  let X := Z \ ⋃₀ J
  let U₀ := {u | ∃ i ∈ S, H.owns i u}
  let U₁ := {u | ∃ i ∈ B, H.owns i u}
  obtain ⟨f,hf,zero⟩ := regularPatches_aux_mask A parts hj W Z X U₀ (by
    rintro u ⟨i,hi,own⟩ q hq z hz
    exact Classical.byContradiction fun ne ↦ avoid _ hi _ hq ⟨u,by simp,own,z,hz,ne⟩)
    cover (by
      intro w hw
      obtain ⟨x,y,hx,hy,_,van⟩ := split w hw
      refine ⟨x,hx,?_⟩
      have eq : w-x = y := by
        apply Subtype.ext
        change w.val - x.val = y.val
        rw [hx,hy]
        ext i
        by_cases h : i ∈ Z <;> simp [h]
      rw [eq]
      exact van) rfl
  obtain ⟨P,hz,rank,edit,erase⟩ := regularPatches_aux_change A f U₁ (H.vertex o) W k cost (by
    rintro w hw ⟨z,rfl⟩
    obtain ⟨x,_,hx,_,van,_⟩ := split _ hw
    have eq : x = f z := by
      apply Subtype.ext
      rw [hx,hf]
      ext i
      by_cases h : i ∈ Z
      · exact Set.indicator_of_mem h _
      simp [h,X]
    exact eq ▸ van)
  obtain ⟨Q',dec,refines,sides⟩ := regularPatches_aux_refine parts X f hf
  refine ⟨Q',P,hz,dec,refines,rank,edit,regularPatches_aux_active H loc inside away refines edit ?_⟩
  rintro q hq ⟨i,⟨u,_,own,t,ht,ne⟩,hi⟩ z hz' w nw hw
  rw [erase z w nw hw]
  rcases sides _ hq with l|r
  · have eq : f z = z := Subtype.ext ((hf z).trans (Set.indicator_eq_self.mpr (hz'.trans l)))
    rw [eq,sub_self,map_zero]
    rfl
  have eq : f t = 0 := by
    apply Subtype.ext
    rw [hf]
    funext j
    by_cases h : j ∈ X
    · rw [Set.indicator_of_mem h]
      exact Classical.byContradiction fun hn ↦ r (ht hn) h
    exact Set.indicator_of_notMem h _
  have vanish := zero t u ⟨i,hi,own⟩
  rw [eq,sub_zero] at vanish
  rcases edit t u (fun e ↦ ne (e.trans vanish)) with e|⟨j,hj',own'⟩
  · exact (away ((regularSquare_aux_owners H own (.inl e)) ▸ hi)).elim
  exact (Set.disjoint_left.mp off hi ((regularSquare_aux_owners H own own').symm ▸ hj')).elim

private theorem regularPatches_aux_price [Fintype U] [Fintype F] (v : Mark d ≃ U)
    (A : Readings (ZMod 2) U F) (P : A.T →ₗ[ZMod 2] Bits U)
    (hz : ∀ z, ∑ i, P z i = 0) :
    dist (Perimeter.wallSpace d (LinearMap.range (regularPatches_aux_table v A)))
      (Perimeter.wallSpace d (LinearMap.range (regularPatches_aux_table v ⟨A.T,P,hz⟩))) ≤
      finrank (ZMod 2) (LinearMap.range (P-A.P)) := by
  let g := regularPatches_aux_table v A
  let f := regularPatches_aux_table v ⟨A.T,P,hz⟩
  let c : Bits U →ₗ[ZMod 2] Bits (F ⊕ Mark d) :=
    { toFun x := Sum.elim 0 (x ∘ v)
      map_add' := by intro x y; ext (i|i) <;> simp
      map_smul' := by intro a x; ext (i|i) <;> simp }
  let i := (Module.finBasis (ZMod 2) A.T).equivFun.symm
  have range (a : A.T →ₗ[ZMod 2] Bits (F ⊕ Mark d)) :
      LinearMap.range (a.comp i.toLinearMap) = LinearMap.range a := by
    rw [LinearMap.range_comp,LinearMap.range_eq_top.mpr i.surjective,Submodule.map_top]
  have eq : f - g = c.comp (P-A.P) := by
    apply LinearMap.ext
    intro x
    funext j
    cases j with
    | inl j => exact sub_self _
    | inr j => rfl
  have cost := TableEdit.spaceCost (f.comp i.toLinearMap) (g.comp i.toLinearMap)
  rw [range,range,Binary.distance_comm,TableEdit.loss,← LinearMap.sub_comp,range,eq,
    LinearMap.range_comp] at cost
  exact (PotentialTable.stability _ _ _ _).trans (cost.trans (Submodule.finrank_map_le _ _))

private theorem regularPatches_aux_window (s : Site r ≃ Point r)
    (coords : ∀ i, (s i).val = (col i,Tracks.row i)) (i : Site r) (hi : i ∈ Perimeter.window r) :
    s i ∈ central r 1000 := by
  simp only [central,Set.mem_ofPred_eq,coords,Nat.dist]
  simp only [Perimeter.window,Set.mem_ofPred_eq,Tracks.close] at hi
  omega

private theorem regularPatches_aux_tags [Fintype U] {T : BinarySpace F} {Q : Set (Set F)}
    (parts : Parts T Q) (v : Mark d ≃ U)
    (P : T →ₗ[ZMod 2] Bits U) (hz : ∀ z, ∑ u, P z u = 0) :
    ∃ q : F → Q,
      (∀ x, x ∈ (q x).val) ∧
      TableRegion.Supports (LinearMap.range (regularPatches_aux_table v ⟨T,P,hz⟩)) q ∧
      ∀ j i, TableRegion.meets (LinearMap.range (regularPatches_aux_table v ⟨T,P,hz⟩)) q j i ↔
        ∃ z : T, support z.val ⊆ j.val ∧ P z (v i) ≠ 0 := by
  choose q hq using fun x ↦ (parts.2.1 x).exists
  let t (x : F) : Q := ⟨q x,(hq x).1⟩
  have mem (x : F) (j : Q) : t x = j ↔ x ∈ j.val :=
    ⟨fun h ↦ h ▸ (show x ∈ (t x).val from (hq x).2),
      fun h ↦ Subtype.ext ((parts.2.1 x).unique (hq x) ⟨j.property,h⟩)⟩
  refine ⟨t,fun x ↦ (hq x).2,?_,?_⟩
  · rintro j _ ⟨z,rfl⟩
    have eq : t ⁻¹' {j} = j.val := Set.ext (fun x ↦ mem x j)
    rw [eq]
    exact ⟨_,⟨⟨_,parts.2.2 _ j.property _ z.property⟩,rfl⟩,rfl⟩
  intro j i
  constructor
  · rintro ⟨_,⟨z,rfl⟩,zero,ne⟩
    exact ⟨z,fun x h ↦ (mem x j).mp (Classical.byContradiction fun n ↦ h (zero x n)),ne⟩
  rintro ⟨z,hz',live⟩
  exact ⟨_,⟨z,rfl⟩,fun x h ↦ Classical.byContradiction fun n ↦ h ((mem x j).mpr (hz' n)),live⟩

private theorem regularPatches_aux_region [Fintype U] (H : Wall G r)
    (s : Site r ≃ Point r) (v : Mark d ≃ U) (e : Subdivision.Steps d ≃ E)
    (t : Link r ≃ ↥(H.omittedᶜ)) (owns : ∀ u, H.owns (s (owner d u)) (v u))
    (ends : ∀ i, (t i).val.val = (s (lo r i),s (hi r i)))
    (used : ∀ i, Set.range (fun j : Fin (d i+1) ↦ e ⟨i,j⟩) = Set.range (H.route (t i)).e)
    (A : Readings (ZMod 2) U F) (Q : Set (Set F)) (parts : Parts A.T Q) (q : F → Q)
    (tag : ∀ x, x ∈ (q x).val)
    (meet : ∀ j i, TableRegion.meets (LinearMap.range (regularPatches_aux_table v A)) q j i ↔
        ∃ z : A.T, support z.val ⊆ j.val ∧ A.P z (v i) ≠ 0)
    (S : Square r) (Z : Set (Site r)) (box : ∀ i, s i ∈ S.points ↔ i ∈ Z) :
    (regularSquare_aux_switch F e).symm ⁻¹' Patchwork.region d (LinearMap.range (regularPatches_aux_table v A)) q Z =
      patchElements H A.P Q S := by
  let T := LinearMap.range (regularPatches_aux_table v A)
  have hit (j : Q) : j ∈ Patchwork.touched d T q Z ↔ (active H A.P j.val ∅ ∩ S.points).Nonempty := by
    constructor
    · rintro ⟨_,hp,i,rfl,h⟩
      obtain ⟨z,hz,nz⟩ := (meet j i).mp h
      exact ⟨_,⟨_,by simp,owns i,z,hz,nz⟩,(box _).mpr hp⟩
    rintro ⟨p,⟨u,_,own,z,hz,nz⟩,hp⟩
    obtain ⟨i,rfl⟩ := v.surjective u
    obtain rfl := regularSquare_aux_owners H own (owns i)
    exact ⟨_,(box _).mp hp,i,rfl,(meet j i).mpr ⟨z,hz,nz⟩⟩
  ext x
  obtain ⟨f | ⟨i,j⟩,rfl⟩ := (regularSquare_aux_switch F e).surjective x
  · rw [Set.mem_preimage,Equiv.symm_apply_apply]
    change Sum.inl f ∈ Patchwork.region d T q Z ↔ Sum.inr f ∈ patchElements H A.P Q S
    simp only [Patchwork.region,patchElements,Set.mem_ofPred_eq,Set.mem_union,Set.mem_image,
      Set.mem_preimage,Sum.inl.injEq,Sum.inr.injEq,reduceCtorEq,and_false,exists_false,
      false_or,or_false,exists_eq_right,hit]
    constructor
    · exact fun h ↦ ⟨_,(q f).property,h,tag f⟩
    rintro ⟨p,hp,h,hf⟩
    rwa [(parts.2.1 f).unique ⟨(q f).property,tag f⟩ ⟨hp,hf⟩]
  rw [Set.mem_preimage,Equiv.symm_apply_apply]
  change Sum.inr ⟨i,j⟩ ∈ Patchwork.region d T q Z ↔ Sum.inl (e ⟨i,j⟩) ∈ patchElements H A.P Q S
  simp only [Patchwork.region,patchElements,Set.mem_ofPred_eq,Set.mem_union,Set.mem_image,
    Sum.inl.injEq,Sum.inr.injEq,reduceCtorEq,and_false,exists_false,false_or,or_false,exists_eq_right]
  constructor
  · intro h
    exact ⟨t i,by rw [ends]; exact (box _).mpr h,by rw [← used]; exact ⟨j,rfl⟩⟩
  rintro ⟨a,ha,mem⟩
  obtain ⟨l,rfl⟩ := t.surjective a
  rw [← used] at mem
  obtain ⟨k,eq⟩ := mem
  have same : l = i := congrArg Sigma.fst (e.injective eq)
  subst l
  rw [ends] at ha
  exact (box _).mp ha

private theorem regularPatches_aux_good [Fintype U] (H : Wall G r)
    (s : Site r ≃ Point r) (v : Mark d ≃ U)
    (coords : ∀ i, (s i).val = (col i,Tracks.row i)) (owns : ∀ u, H.owns (s (owner d u)) (v u))
    (branch : ∀ i, v (.inl i) = H.vertex (s i))
    (A : Readings (ZMod 2) U F) (Q : Set (Set F)) (q : F → Q)
    (parts : TableRegion.Supports (LinearMap.range (regularPatches_aux_table v A)) q)
    (meet : ∀ j i, TableRegion.meets (LinearMap.range (regularPatches_aux_table v A)) q j i ↔
        ∃ z : A.T, support z.val ⊆ j.val ∧ A.P z (v i) ≠ 0)
    (a x y n : ℕ) (o : Site r) (remote : PortCut.remote o) (pos : 1 ≤ n)
    (room : PortCut.room r x y n) (win : PortCut.square r x y n ⊆ Perimeter.window r)
    (reg : ∀ j ∈ Q, (active H A.P j ∅ ∩ s '' PortCut.square r x y n).Nonempty →
      diameterAtMost (active H A.P j {H.vertex (s o)}) a) :
    PortCut.Good d (LinearMap.range (regularPatches_aux_table v A)) q (PortCut.square r x y n)ᶜ o a x y n := by
  let T := LinearMap.range (regularPatches_aux_table v A)
  let S := PortCut.square r x y n
  have patch : PortCut.Patch d T q S o a := by
    rintro j ⟨p,hp,i,rfl,hi⟩ u w ⟨l,nl,rfl,hl⟩ ⟨m,nm,rfl,hm⟩
    have live (b) (hb : TableRegion.meets T q j b) (ne : b ≠ Sum.inl o) :
        s (owner d b) ∈ active H A.P j.val {H.vertex (s o)} := by
      obtain ⟨z,hz,nz⟩ := (meet j b).mp hb
      exact ⟨v b,fun e ↦ ne (v.injective (e.trans (branch _).symm)),owns b,z,hz,nz⟩
    obtain ⟨z,hz,nz⟩ := (meet j i).mp hi
    have near := reg _ j.property ⟨_,⟨_,by simp,owns i,z,hz,nz⟩,_,hp,rfl⟩ _ (live l hl nl) _ (live m hm nm)
    simp only [wallDist,coords,Nat.dist] at near
    unfold Tracks.far Tracks.within Tracks.close
    omega
  have used (j : Q) (p : Site r) (h : p ∉ Sᶜ) (act : Perimeter.Active d T q j p) :
      PortCut.used d T q j o p := by
    obtain ⟨i,rfl,hi⟩ := act
    refine ⟨i,?_,rfl,hi⟩
    rintro rfl
    exact remote.2.2 (win (Set.notMem_compl_iff.mp h))
  obtain ⟨faith,ev⟩ := regularPatches_aux_faith v A
  refine ⟨faith,ev,⟨parts,?_⟩,remote,pos,room,win,disjoint_compl_right,patch⟩
  rintro j ⟨p,_,hp,act⟩ u w hu hw lu lw
  exact patch j ⟨p,Set.notMem_compl_iff.mp hp,act⟩ _ _ (used j u hu lu) (used j w hw lw)

private theorem regularPatches_aux_square (s : Site r ≃ Point r)
    (coords : ∀ i, (s i).val = (col i,Tracks.row i))
    {x y n : ℕ} (pos : 1 ≤ n) (room : PortCut.room r x y n) :
    ∃ S : Square r, S.side = n ∧ S.points.ncard = S.side^2 ∧
      ∀ i, s i ∈ S.points ↔ i ∈ PortCut.square r x y n := by
  unfold PortCut.room at room
  let S : Square r := ⟨x,y,n,pos,by omega⟩
  refine ⟨S,rfl,?_,fun i ↦ ?_⟩
  · have full : Subtype.val '' S.points = Set.Ico x (x+n) ×ˢ Set.Ico y (y+n) := by
      apply Set.Subset.antisymm
      · rintro _ ⟨p,hp,rfl⟩
        exact ⟨⟨hp.1,hp.2.1⟩,hp.2.2⟩
      rintro ⟨i,j⟩ ⟨⟨hi,hi'⟩,hj,hj'⟩
      let p : Point r := ⟨(i,j),by simp only [ne_eq,Prod.mk.injEq]; omega⟩
      exact ⟨p,⟨hi,hi',hj,hj'⟩,rfl⟩
    rw [← Set.ncard_image_of_injective S.points Subtype.coe_injective, full, Set.ncard_prod]
    simp [S, pow_two]
  simp [S,Square.points,PortCut.square,coords]

private def regularPatches_aux_scale (a k : ℕ) :=
  PortCut.scale a (k + k * Fintype.card (Perimeter.Shade a))

private theorem regularPatches_aux_choose [Fintype U] [Fintype F]
    (H : Wall G r) (s : Site r ≃ Point r) (v : Mark d ≃ U)
    (coords : ∀ i, (s i).val = (col i,Tracks.row i)) (owns : ∀ u, H.owns (s (owner d u)) (v u))
    (A : Readings (ZMod 2) U F) (Q : Set (Set F)) (B : Set (Point r))
    (a h δ : ℕ) (parts : Parts A.T Q) (few : B.ncard ≤ a) (loc : localParts H A.P Q B a)
    (test : ∀ (X : Set (Site r)) (l : Link r), (∀ i ∈ X, Tracks.inside i δ) →
        lo r l ∉ X → hi r l ∉ X → PortCut.RankTest (LinearMap.range (regularPatches_aux_table v A))
          (owner d) X (PortCut.internalMarks d l) h)
    (tall : 4 * δ ≤ r) (large : regularPatches_aux_scale a (PortCut.joint a h) ≤ r)
    (o : Site r) (remote : PortCut.remote o) :
    ∃ (Q' : Set (Set F)) (P : A.T →ₗ[ZMod 2] Bits U) (x y n : ℕ),
      1 ≤ n ∧ r ≤ regularPatches_aux_scale a (PortCut.joint a h) * n ∧ PortCut.room r x y n ∧
      PortCut.square r x y n ⊆ Perimeter.window r ∧ Disjoint (s '' PortCut.square r x y n) B ∧
      (∀ z, ∑ u, P z u = 0) ∧ Parts A.T Q' ∧ (∀ q' ∈ Q', ∃ q ∈ Q, q' ⊆ q) ∧
      finrank (ZMod 2) (LinearMap.range (P-A.P)) ≤ PortCut.joint a h ∧
      (∀ z u, P z u ≠ A.P z u → u = H.vertex (s o) ∨ ∃ w ∈ B, H.owns w u) ∧
      ∀ q ∈ Q', (active H P q ∅ ∩ s '' PortCut.square r x y n).Nonempty →
        diameterAtMost (active H P q {H.vertex (s o)}) a := by
  let k := PortCut.joint a h
  let D := s ⁻¹' B
  let := Fintype.ofEquiv _ s
  let T := LinearMap.range (regularPatches_aux_table v A)
  have small : D.ncard ≤ a := by
    have eq : D = s.symm '' B := Set.ext fun i ↦ by simp [D]
    rw [eq]
    exact (Set.ncard_image_le).trans few
  obtain ⟨x,y,n,_,_,win,clear,next⟩ :=
    PortCut.twoSquares r a (k + k * Fintype.card (Perimeter.Shade a)) large D small
  let X := PortCut.square r (x+n) (y+n) (2*n)
  have inner : X ⊆ PortCut.square r x y (4*n) := by
    intro i hi
    simp only [X,PortCut.square,Set.mem_ofPred_eq] at hi ⊢
    omega
  have apart (i) (hi : i ∈ X) : i ∉ D := fun hd ↦
    clear _ hd _ (inner hi) (by unfold Tracks.far Tracks.within Tracks.close; omega)
  have depth (i) (hi : i ∈ X) : Tracks.inside i δ := by
    have := win (inner hi)
    simp only [Perimeter.window,Set.mem_ofPred_eq,Tracks.close] at this
    unfold Tracks.inside
    omega
  have full := PortCut.spans (regularPatches_aux_faith v A).1
  have rank : PortCut.RankTest T (owner d) X (owner d ⁻¹' D) k := by
    apply PortCut.joinPaths r a h d T D X full small
    intro l hl
    refine test X l depth (fun h ↦ apart _ h hl) ?_
    intro hit
    have step := (wallSteps r _ _).mp ⟨l,rfl,rfl⟩
    exact clear _ hl _ (inner hit) (by unfold Tracks.far Tracks.within Tracks.close; omega)
  obtain ⟨C,L,R,_,cost,_,cov,left,right,dim⟩ :=
    PortCut.findCut T (owner d) X (owner d ⁻¹' D) k full
      (Set.disjoint_left.mpr fun _ hi ↦ apart _ hi) rank
  obtain ⟨W,Z,price,split⟩ := regularPatches_aux_cut v A _ _ k L R cov left right dim
  obtain ⟨J,hj,bound,cover⟩ := regularPatches_aux_cover parts W price
  obtain ⟨C',small',avoid⟩ := regularPatches_aux_avoid H A.P s coords B X a k loc hj bound fun i hi ↦
    ⟨regularPatches_aux_window s coords _ (win (inner hi)),apart i hi⟩
  obtain ⟨x',y',n',pos,size,room,sub,dis⟩ :=
    next (C ∪ C') ((Set.ncard_union_le _ _).trans (Nat.add_le_add cost small'))
  let S := PortCut.square r x' y' n'
  have inside : S ⊆ Perimeter.window r := sub.trans (inner.trans win)
  have off : Disjoint (s '' S) B := Set.disjoint_left.mpr (by
    rintro _ ⟨i,hi,rfl⟩
    exact apart _ (sub hi))
  have away : s o ∉ s '' S := by
    rintro ⟨i,hi,e⟩
    exact remote.2.2 (s.injective e ▸ inside hi)
  have good := regularPatches_aux_modify H A Q B (s '' S) (s o) a k parts loc (by
    rintro _ ⟨i,hi,rfl⟩
    exact regularPatches_aux_window s coords _ (inside hi)) off away W Z J hj price cover (by
      rintro _ ⟨i,hi,rfl⟩
      exact avoid i (sub hi) (fun h ↦ Set.disjoint_left.mp dis hi (.inr h))) (by
      intro w hw
      obtain ⟨u,z,hu,hz,van,held⟩ := split w hw
      refine ⟨u,z,hu,hz,?_,?_⟩
      · rintro a ⟨i,hi,own⟩
        obtain ⟨j,rfl⟩ := v.surjective a
        exact van j (show s (owner d j) ∈ B from (regularSquare_aux_owners H own (owns j)) ▸ hi)
      rintro a ⟨_,⟨i,hi,rfl⟩,own⟩
      obtain ⟨j,rfl⟩ := v.surjective a
      have eq : owner d j = i := s.injective (regularSquare_aux_owners H (owns j) own)
      apply held
      change owner d j ∈ X \ C
      rw [eq]
      exact ⟨sub hi,fun h ↦ Set.disjoint_left.mp dis hi (.inl h)⟩)
  obtain ⟨Q',P,rest⟩ := good
  exact ⟨Q',P,x',y',n',pos,size,room,inside,off,rest⟩

private theorem regularPatches_aux_finish (D p b a : ℕ) :
    ∃ (η : ℝ) (B r₁ : ℕ), 0 < η ∧
      ∀ {U E F : Type} [Fintype U] [Fintype E] [Fintype F]
      {r : ℕ} {G : Graph U E} (H : Wall G r) (L : RationalSpace (E ⊕ F))
      (A : Readings (ZMod 2) U F) (V : BinarySpace (E ⊕ F)),
      r₁ ≤ r → patchData D p b H L A V →
      ∀ Q X, Parts A.T Q → X.ncard ≤ a → localParts H A.P Q X a →
      changedPatch H L A Q X a B η := by
  obtain ⟨δ,h,hδ,test⟩ := regularPatches_aux_test D p b
  let k := PortCut.joint a h
  let m := 2 * (2*D + 2*(b+k)) + 1
  let c := regularPatches_aux_scale a k
  let l := 2 * Patchwork.units a m
  have hc : 0 < c := by unfold c regularPatches_aux_scale PortCut.scale; positivity
  have hl : 0 < l := by unfold l Patchwork.units; positivity
  refine ⟨(↑(c*l) : ℝ)⁻¹,b+k,max (4*δ) (c*l),by positivity,?_⟩
  intro U E F _ _ _ r G H L A V big data Q X parts few loc
  obtain ⟨whole,all,forward,cap,grad,none,att,cost⟩ := data
  have tall : 10 ≤ r := by omega
  obtain ⟨d,s,v,e,coords,owns,branch,⟨t,path⟩,edges⟩ := regularSquare_aux_labels H whole all forward
  let π := regularSquare_aux_switch F e
  let M := Replication.copies L π
  have input := regularSquare_aux_input v e edges L cap grad none
  have near := (regularPatches_aux_cost v e edges A V att L).trans cost
  obtain ⟨faith,ev⟩ := regularPatches_aux_faith v A
  have rank := test d M _ (by omega) input faith ev near
  obtain ⟨o,co,ro,out⟩ := PortCut.corner r tall
  have far : PortCut.remote o := ⟨co,ro,out⟩
  have large : c ≤ r := (Nat.le_mul_of_pos_right _ hl).trans ((le_max_right _ _).trans big)
  obtain ⟨Q',P,x,y,n,pos,size,room,win,off,hz,dec,refines,price,edit,patch⟩ :=
    regularPatches_aux_choose H s v coords owns A Q X a h δ parts few loc rank (by omega) large o far
  let A' : Readings (ZMod 2) U F := ⟨A.T,P,hz⟩
  let T := LinearMap.range (regularPatches_aux_table v A')
  let W := Perimeter.wallSpace d T
  let := Fintype.ofEquiv _ s
  let := Fintype.ofFinite Q'
  obtain ⟨q,tag,supp,meet⟩ := regularPatches_aux_tags dec v P hz
  have good := regularPatches_aux_good H s v coords owns branch A' Q' q supp meet a x y n o far pos room win patch
  have cost' : dist (bin M) W ≤ b+k :=
    (Binary.distance_triangle _ _ _).trans (Nat.add_le_add near ((regularPatches_aux_price v A P hz).trans price))
  have limit : 2 * Flag.nonregularity W < m :=
    Nat.lt_succ_of_le (Nat.mul_le_mul_left 2 (RationalWall.flags M W D (b+k) input.1 cost'))
  have plenty : l ≤ n := Nat.le_of_mul_le_mul_left
    (((le_max_right _ _).trans big).trans size) hc
  obtain ⟨x',y',n',len,small,both⟩ := Patchwork.third r a x y n m d T q _ o tall plenty limit good
  obtain ⟨_,_,_,_,pos',room',win',dis,_⟩ := small
  obtain ⟨S,side,area,box⟩ := regularPatches_aux_square s coords pos' room'
  have incl : S.points ⊆ s '' PortCut.square r x y n := by
    intro u hu
    obtain ⟨i,rfl⟩ := s.surjective u
    exact ⟨i,Classical.byContradiction fun hn ↦ Set.disjoint_left.mp dis ((box i).mp hu) hn,rfl⟩
  let V' := Replication.copies W π.symm
  have att' : Attached G A' V' := regularSquare_aux_attached whole.2.2 v e edges T A'
    (fun z ↦ ⟨z,rfl⟩) (by rintro _ ⟨z,rfl⟩; exact ⟨z,rfl⟩)
  refine ⟨Q',P,hz,s o,S,V',dec,refines,price.trans (Nat.le_add_left _ _),edit,
    ⟨s o,.inl (by rw [coords,co,ro]),by simp [wallDist]⟩,?_,area,?_,off.mono_left incl,att',
    ⟨?_,?_⟩,?_⟩
  · have estimate : r ≤ c * l * n' :=
      size.trans ((Nat.mul_le_mul_left c len).trans_eq (Nat.mul_assoc c l n').symm)
    rw [side,inv_mul_le_iff₀ (by positivity : (0 : ℝ) < ↑(c*l))]
    exact_mod_cast estimate
  · intro u hu
    obtain ⟨i,rfl⟩ := s.surjective u
    exact regularPatches_aux_window s coords _ (win' ((box _).mp hu))
  · rintro j hj ⟨i,hi,hs⟩
    exact patch j hj ⟨_,hi,incl hs⟩
  · have region := regularPatches_aux_region H s v e t owns (fun i ↦ (path i).1) (fun i ↦ (path i).2.2)
      A' Q' dec q tag meet S _ box
    change Regular (proj V' (patchElements H A'.P Q' S))
    rw [← region]
    exact regularPatches_aux_regular π.symm W _ both.1
  have close := (Binary.distance_map_le _ _ (Replication.read (ZMod 2) π.symm)).trans cost'
  change Binary.distance (Replication.copies (bin M) π.symm) V' ≤ _ at close
  unfold M at close
  rw [bin_eq,Replication.modTwo_copies π.surjective,Replication.copies_leftInverse _ π.apply_symm_apply] at close
  exact close

end

/-- Lemma 8.6 (Regular patches). Bound simultaneous readings into a remote wall
path. Under locality, refine the parts and change only exceptional coordinates
and one vertex near a corner to obtain a large regular patch. -/
theorem regularPatches (D p b : ℕ) (hD : 2 ≤ D) (hp : 5 ≤ p) :
    (∃ h : ℕ, ∀ {U E F : Type} [Fintype U] [Fintype E] [Fintype F]
      {r : ℕ} {G : Graph U E} (H : Wall G r) (L : RationalSpace (E ⊕ F))
      (A : Readings (ZMod 2) U F) (V : BinarySpace (E ⊕ F)),
      patchData D p b H L A V → ∀ m, patchTest H A m → m ≤ h) ∧
    (∀ a₀ : ℕ, 1 ≤ a₀ → ∃ (η₀ : ℝ) (B₁ r₁ : ℕ), 0 < η₀ ∧
      ∀ {U E F : Type} [Fintype U] [Fintype E] [Fintype F]
      {r : ℕ} {G : Graph U E} (H : Wall G r) (L : RationalSpace (E ⊕ F))
      (A : Readings (ZMod 2) U F) (V : BinarySpace (E ⊕ F)),
      r₁ ≤ r → patchData D p b H L A V →
      ∀ Q X, Parts A.T Q → X.ncard ≤ a₀ → localParts H A.P Q X a₀ →
      changedPatch H L A Q X a₀ B₁ η₀) := by
  constructor
  · obtain ⟨δ,k,_,test⟩ := regularPatches_aux_test D p b
    refine ⟨max ((4*δ)^2) k,?_⟩
    intro U E F _ _ _ r G H L A V data m hm
    obtain ⟨S,f,x,u,Y,area,left,right,part,rank,inj⟩ := hm
    have fits := S.fits
    have mem (i : Fin m) : x i ∈ S.points := by
      have h := (part i).1
      simp only [Square.half,Square.points,Set.mem_ofPred_eq] at h ⊢
      omega
    by_cases small : S.side ≤ 4*δ
    · obtain ⟨s,_,_⟩ := regularSquare_aux_coords H data.2.1
      let := Fintype.ofEquiv _ s
      have h := Set.ncard_le_ncard (show Set.range x ⊆ S.points by
        rintro _ ⟨i,rfl⟩
        exact mem i)
      rw [Set.ncard_range_of_injective x.injective,Nat.card_eq_fintype_card,Fintype.card_fin,area] at h
      exact le_max_of_le_left (h.trans (Nat.pow_le_pow_left small _))
    apply le_max_of_le_right
    refine regularPatches_aux_remote (δ := δ) (fun d ↦ test d) H L A V data (by omega)
      f x u Y ?_ ?_ (fun i ↦ (part i).2) rank inj
    · exact fun i ↦ ⟨fun e ↦ left (e ▸ mem i),fun e ↦ right (e ▸ mem i)⟩
    intro i
    have h := (part i).1
    simp only [Square.half,Set.mem_ofPred_eq] at h
    omega
  exact fun a _ ↦ regularPatches_aux_finish D p b a

end GroupOptimization.DeltaModularIP.Disk
end
