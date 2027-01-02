import GroupOptimization.DeltaModularIP.Shared.Terminal.Pairs

/-! # The public shore avoids the enclosed vertices -/

namespace GroupOptimization.DeltaModularIP.Shared.Terminal.Squeezing

open Module Function Relations

variable {K : Type} [AddCommGroup K] [Module (ZMod 2) K] [Fintype K]
    {M V : Type} {S X : Set K} {Q H : Submodule (ZMod 2) K}
    {p : K →ₗ[ZMod 2] K} {e c : K} {t : K →ₗ[ZMod 2] Bits M}
    {h : K →ₗ[ZMod 2] Bits (M ⊕ V)} {U Z : Set (M ⊕ V)}

omit [Fintype K] in
theorem inside (enc : Encloses S H p h X U Z c) {x : K} (hx : x ∈ S \ X) : x ∈ H :=
  by_contra fun n ↦ hx.2 (enc.outer ⟨hx.1,n⟩)

theorem misses (fan : Fan S Q H e p) (d : Sketch (drop S e p) Q t h)
    (enc : Encloses S H p h X U Z c) (apart : Disjoint U (roots M V))
    {x : K} (hx : x ∈ whole (S \ X) Q) : Disjoint (support (h x)) U := by
  have sub : S \ X ⊆ drop S e p := fun _ hy ↦ fan.inside hy.1 (inside enc hy)
  apply Set.disjoint_left.mpr
  intro v hit hv
  rcases support_whole (d.restrict sub) hx hit with ⟨y,hy,mem⟩ | root
  · exact Set.disjoint_left.mp (enc.misses _ hy) mem hv
  exact Set.disjoint_left.mp apart hv root

theorem upper [Fintype M] [Fintype V] (fan : Fan S Q H e p)
    (d : Sketch (drop S e p) Q t h) (enc : Encloses S H p h X U Z c)
    (apart : Disjoint U (roots M V)) (le : whole (S \ X) Q ≤ H) :
    rk (boundary X (S \ X) Q) ≤ 3 := by
  let B := boundary X (S \ X) Q
  have inj : Injective (h.domRestrict B) := by
    have sub : B ≤ whole (drop S e p) Q := by
      rw [projectSpan _ _ _ _ _ fan.pivot]
      exact inf_le_right.trans le
    exact fun x y eq ↦ Subtype.ext (d.inj (sub x.property) (sub y.property) eq)
  have rank := LinearMap.finrank_range_of_inj inj
  rw [LinearMap.range_domRestrict] at rank
  let W := support (h (p c)) \ (U ∪ Z)
  have supp : Pair.Supported (B.map h) (Z ∪ W) := by
    rintro _ ⟨x,hx,rfl⟩ v hit
    have out := Set.disjoint_left.mp (misses fan d enc apart hx.2) hit
    by_cases hz : v ∈ Z
    · exact .inl hz
    have avoid : v ∉ U ∪ Z := fun mem ↦ hz (mem.resolve_left out)
    have mem : v ∈ support ((h.comp p) x) := by
      rw [LinearMap.comp_apply,fan.pivot.fixes _ (le hx.2)]
      exact hit
    obtain ⟨y,hy,vy⟩ := support_lin hx.1 mem
    have eq : y = c := by_contra fun ne ↦ avoid (enc.ends y hy ne vy)
    exact .inr ⟨eq ▸ vy,avoid⟩
  have ev : lin X ≤ (even (M ⊕ V)).comap (h.comp p) := by
    apply Submodule.span_le.mpr
    intro y hy
    change h (p y) ∈ even _
    by_cases eq : y = e
    · rw [eq,fan.pivot.zero,map_zero]
      exact Submodule.zero_mem _
    exact (d.edges _ ⟨y,⟨enc.sub hy,eq⟩,rfl⟩).mem_even
  have bound := supp.finrank_even_le (by
    rintro _ ⟨x,hx,rfl⟩
    have hx' : h (p x) ∈ even (M ⊕ V) := ev hx.1
    rw [fan.pivot.fixes _ (le hx.2)] at hx'
    have eq : parity Set.univ (h x) = 0 := LinearMap.mem_ker.mp hx'
    simpa [parity] using eq)
  rw [rank, Nat.card_coe_set_eq] at bound
  have small : (Z ∪ W).ncard ≤ 3 + 1 :=
    (Set.ncard_union_le Z W).trans (Nat.add_le_add enc.size enc.extra)
  change finrank (ZMod 2) B ≤ 3
  omega

end GroupOptimization.DeltaModularIP.Shared.Terminal.Squeezing

/-! # The enclosed columns span the whole space

The pivot disappears under projection. If the enclosed side failed to
span, its projected rank could therefore be at most three. Its image
would equal the boundary, which misses every enclosed vertex.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Terminal

open Module Binary

theorem squeeze :
    open Finset Matrix Function Clique Relations Block in
    open scoped Classical in
    ∀ {K : Type} [AddCommGroup K] [Module (ZMod 2) K] [Fintype K]
      {M V : Type} [Fintype M] [Fintype V] (S : Set K) (Q H : Submodule (ZMod 2) K)
      (e : K) (p : K →ₗ[ZMod 2] K) (t : K →ₗ[ZMod 2] Bits M)
      (h : K →ₗ[ZMod 2] Bits (M ⊕ V))
      (X : Set K) (U Z : Set (M ⊕ V)) (c : K),
      Strong S Q → Short S Q → Fan S Q H e p → Sketch (drop S e p) Q t h →
      Encloses S H p h X U Z c → Disjoint U (roots M V) →
        lin X = whole S Q ∧ rk (whole (S \ X) Q) = 3 := by
  intro K _ _ _ M V _ _ S Q H e p t h X U Z c strong short fan d enc apart
  let B := boundary X (S \ X) Q
  have right : whole (S \ X) Q ≤ H :=
    sup_le fan.pivot.public_le (Submodule.span_le.mpr fun _ hx ↦ Squeezing.inside enc hx)
  have gap : whole (S \ X) Q ≠ whole S Q := by
    intro eq
    rw [eq] at right
    exact fan.pivot.mem.2 (right (Near.member fan.pivot.mem.1))
  have rank : rk B = 3 := le_antisymm (Squeezing.upper fan d enc apart right)
    (strong X enc.sub gap)
  have full : lin X = whole S Q := by
    by_contra proper
    have dim := short X (S \ X) B ⟨enc.sub,rfl,rfl,rank,proper,gap⟩
    have one : rk (lin {e}) = 1 := finrank_span_singleton fan.pivot.nz
    have sub : lin {e} ≤ lin X ⊓ LinearMap.ker p := by
      refine Submodule.span_le.mpr (Set.singleton_subset_iff.mpr ?_)
      exact ⟨Submodule.subset_span (enc.outer fan.pivot.mem),LinearMap.mem_ker.mpr fan.pivot.zero⟩
    have lo : rk (lin {e}) ≤ rk (lin X ⊓ LinearMap.ker p) := Submodule.finrank_mono sub
    have sum : rk ((lin X).map p) + rk (lin X ⊓ LinearMap.ker p) = rk (lin X) :=
      finrank_map_add_finrank_inf_ker (lin X) p
    have inc : B ≤ (lin X).map p :=
      fun x hx ↦ ⟨x,hx.1,fan.pivot.fixes _ (right hx.2)⟩
    have eq := Submodule.eq_of_le_of_finrank_le inc
      (show rk ((lin X).map p) ≤ rk B by omega)
    obtain ⟨x,hx,v,hv,hit⟩ := enc.meets
    have mem : p x ∈ B := eq.ge ⟨x,Submodule.subset_span hx,rfl⟩
    exact Set.disjoint_left.mp (Squeezing.misses fan d enc apart mem.2) hit hv
  have eq : B = whole (S \ X) Q :=
    inf_eq_right.mpr (right.trans (fan.pivot.sub.trans full.ge))
  exact ⟨full,eq ▸ rank⟩

end GroupOptimization.DeltaModularIP.Shared.Terminal

/-! # Amalgamating two maps on a sum of subspaces

Choose a linear splitting of the addition map. The two readings agree
on the overlap, so the sum of the readings is independent of the splitting.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Terminal

open Relations Function

variable {K : Type} [AddCommGroup K] [Module (ZMod 2) K] {W : Type}

private theorem glue_maps (P R : Submodule (ZMod 2) K) (f g : K →ₗ[ZMod 2] Bits W)
    (agree : ∀ x ∈ P, x ∈ R → f x = g x) :
    ∃ h : K →ₗ[ZMod 2] Bits W, ∀ x ∈ P, ∀ y ∈ R, h (x+y) = f x + g y := by
  let add := P.subtype.coprod R.subtype
  let read := (f.domRestrict P).coprod (g.domRestrict R)
  have kill (w) (zero : add w = 0) : read w = 0 := by
    obtain ⟨x,y⟩ := w
    change x.val + y.val = 0 at zero
    have eq := (eq_neg_of_add_eq_zero_left zero).trans (minus_eq _)
    change f x.val + g y.val = 0
    rw [agree _ x.property (eq.symm ▸ y.property),eq,twice]
  obtain ⟨p,hp⟩ := add.rangeRestrict.exists_rightInverse_of_surjective add.range_rangeRestrict
  obtain ⟨q,hq⟩ := p.exists_extend
  refine ⟨read.comp q,fun x hx y hy ↦ ?_⟩
  let w : P × R := (⟨x,hx⟩,⟨y,hy⟩)
  have same : add (q (add w)) = add w := by
    rw [show q (add w) = p (add.rangeRestrict w) from DFunLike.congr_fun hq (add.rangeRestrict w)]
    exact congrArg Subtype.val (DFunLike.congr_fun hp (add.rangeRestrict w))
  have zero := kill (q (add w) - w) (by rw [map_sub,same,sub_self])
  rw [map_sub] at zero
  exact sub_eq_zero.mp zero

theorem amalgamate :
    open Finset Matrix Module Binary Clique Block in
    open scoped Classical in
    ∀ {K : Type} [AddCommGroup K] [Module (ZMod 2) K] {W : Type}
      (P R : Submodule (ZMod 2) K) (f g : K →ₗ[ZMod 2] Bits W),
      Set.InjOn f (P : Set K) → Set.InjOn g (R : Set K) →
      (∀ x ∈ P, x ∈ R → f x = g x) → (∀ x ∈ P, ∀ y ∈ R, f x = g y → x ∈ R) →
        ∃ h : K →ₗ[ZMod 2] Bits W, Set.InjOn h ((P ⊔ R : Submodule (ZMod 2) K) : Set K) ∧
          (∀ x ∈ P, h x = f x) ∧ (∀ x ∈ R, h x = g x) := by
  intro K _ _ W P R f g _ inj agree overlap
  obtain ⟨h,read⟩ := glue_maps P R f g agree
  have kill (w) (hw : w ∈ P ⊔ R) (zero : h w = 0) : w = 0 := by
    obtain ⟨x,hx,y,hy,rfl⟩ := Submodule.mem_sup.mp hw
    rw [read x hx y hy] at zero
    have same := (eq_neg_of_add_eq_zero_left zero).trans (minus_eq _)
    have xr := overlap x hx y hy same
    have xy := inj xr hy ((agree x hx xr).symm.trans same)
    rw [xy,twice]
  refine ⟨h,?_,?_,?_⟩
  · intro x hx y hy eq
    exact sub_eq_zero.mp (kill _ ((P ⊔ R : Submodule (ZMod 2) K).sub_mem hx hy)
      (by rw [map_sub,eq,sub_self]))
  · exact fun x hx ↦ by simpa using read x hx 0 R.zero_mem
  exact fun y hy ↦ by simpa using read 0 P.zero_mem y hy

end GroupOptimization.DeltaModularIP.Shared.Terminal

/-! # Aligning the public clique

The pairs through one public vertex span the whole public space. Their
images are a star, so matching the other ends determines a vertex map.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Terminal

open Module Relations Function
open scoped Classical

private theorem pair_cancel {N : Type} {a b c : N} (eq : pair a c = pair b c) : a = b := by
  unfold pair at eq
  have same := add_right_cancel eq
  by_contra ne
  simpa [Pi.single_apply,ne,Ne.symm ne] using congrFun same a

private theorem spoke_sum {N : Type} (a b c : N) :
    pair a c + pair b c = pair a b := by
  rw [show pair b c = pair c b from add_comm ..,pair_chain]

theorem align :
    open Finset Matrix Binary Clique Block in
    ∀ {K : Type} [AddCommGroup K] [Module (ZMod 2) K] [Fintype K]
      {N W : Type} [Fintype N] [Fintype W] (B : Submodule (ZMod 2) K)
      (v : K →ₗ[ZMod 2] Bits N) (h : K →ₗ[ZMod 2] Bits W),
      Public B v → Set.InjOn h (B : Set K) → (∀ x ∈ B, Simple (v x) → Simple (h x)) →
        ∃ f : N → W, Injective f ∧ ∀ x ∈ B, collapse f (v x) = h x := by
  intro K _ _ _ N W _ _ B v h pub inj simple
  have : Nonempty N := Fintype.card_pos_iff.mp (lt_of_lt_of_le (by decide) pub.large)
  let b : N := Classical.arbitrary N
  have pairs (a : N) : pair a b ∈ B.map v := by
    rw [pub.full]
    exact LinearMap.mem_ker.mpr (parity_pair_zero.mpr (by simp))
  choose w mem read using pairs
  have span : lin (Set.range w) = B := by
    have sub : lin (Set.range w) ≤ B := Submodule.span_le.mpr (by
      rintro _ ⟨a,rfl⟩
      exact mem a)
    have full : even N ≤ (lin (Set.range w)).map v := by
      apply even_le_of_pairs
      intro i j
      refine ⟨w i + w j,Submodule.add_mem _ (Submodule.subset_span (Set.mem_range_self i))
        (Submodule.subset_span (Set.mem_range_self j)),?_⟩
      rw [map_add,read,read,spoke_sum]
    refine le_antisymm sub ?_
    intro x hx
    obtain ⟨y,hy,eq⟩ := full (pub.full.le (show v x ∈ B.map v from ⟨x,hx,rfl⟩))
    exact pub.inj (sub hy) hx eq ▸ hy
  let D := h '' Set.range w
  have big : 3 ≤ finrank (ZMod 2) (lin D) := by
    have hi : Injective (h.domRestrict B) := fun x y eq ↦
      Subtype.ext (inj x.property y.property eq)
    have dim := LinearMap.finrank_range_of_inj hi
    rw [LinearMap.range_domRestrict] at dim
    have im : B.map h = lin D := by rw [← span,lin,Submodule.map_span]
    rw [← im,dim]
    exact pub.lower
  have one : ∀ z ∈ D, Simple z := by
    rintro _ ⟨_,⟨i,rfl⟩,rfl⟩
    exact simple _ (mem i) (.inr ⟨i,b,read i⟩)
  have two : ∀ z ∈ D, ∀ y ∈ D, Simple (z+y) := by
    rintro _ ⟨_,⟨i,rfl⟩,rfl⟩ _ ⟨_,⟨j,rfl⟩,rfl⟩
    rw [← map_add]
    exact simple _ (B.add_mem (mem i) (mem j))
      (.inr ⟨i,j,by rw [map_add,read,read,spoke_sum]⟩)
  obtain ⟨c,center⟩ := star D one two big
  choose f hit using fun i ↦ center _ ⟨w i,Set.mem_range_self _,rfl⟩
  have fb : f b = c := by
    have zero := pub.inj (mem b) B.zero_mem ((read b).trans
      ((self_pair b).trans (map_zero v).symm))
    apply pair_cancel (c := c)
    rw [← hit,zero,map_zero,self_pair]
  refine ⟨f,?_,?_⟩
  · intro i j eq
    have same := inj (mem i) (mem j) (by rw [hit,hit,eq])
    exact pair_cancel ((read i).symm.trans ((congrArg v same).trans (read j)))
  have agree : B ≤ LinearMap.ker ((collapse f).comp v - h) := by
    rw [← span]
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    apply LinearMap.mem_ker.mpr
    rw [LinearMap.sub_apply,LinearMap.comp_apply,read,collapse_pair,fb,hit,sub_self]
  exact fun x hx ↦ sub_eq_zero.mp (LinearMap.mem_ker.mp (agree hx))

end GroupOptimization.DeltaModularIP.Shared.Terminal

/-! # Gluing compatible terminal drawings -/

namespace GroupOptimization.DeltaModularIP.Shared.Terminal

theorem glue : Glue := glue_of_align align amalgamate

end GroupOptimization.DeltaModularIP.Shared.Terminal

/-! # A retained pair of spokes forces the third edge to meet the first two -/

namespace GroupOptimization.DeltaModularIP.Shared.Terminal.Last

open Relations Function
open scoped Classical

variable {K : Type} [AddCommGroup K] [Module (ZMod 2) K] [Fintype K]
    {M V : Type} [Fintype M] [Fintype V] {S : Set K} {Q H : Submodule (ZMod 2) K}
    {e a b c : K} {p : K →ₗ[ZMod 2] K} {t : K →ₗ[ZMod 2] Bits M}
    {h : K →ₗ[ZMod 2] Bits (M ⊕ V)}

private theorem meet {W : Type} [Fintype W] {x y z : Bits W} (four : wt (x+y) = 4)
    (sx : Simple x) (sy : Simple y) (nz : z ≠ 0) (sum : Simple (x+z)) :
    ∃ i ∈ support z, i ∈ support x := by
  have nx : x ≠ 0 := by
    rintro rfl
    rw [zero_add] at four
    have low := sy.light
    omega
  obtain ⟨i,j,rfl⟩ := sx.resolve_left nx
  have ne : i ≠ j := by rintro rfl; exact nx (self_pair _)
  rw [add_comm] at sum
  rcases Star.meets ne nz sum with hi|hj
  · exact ⟨i,hi,mem_pair.mpr (.inl ⟨rfl,ne⟩)⟩
  exact ⟨j,hj,mem_pair.mpr (.inr ⟨rfl,ne⟩)⟩

theorem shared (fan : Fan S Q H e p) (d : Sketch (drop S e p) Q t h)
    (cross : Crossing S H e h a b c) (phys : TwoSum S H) (nz : h (p c) ≠ 0) :
    ∃ i ∈ support (h (p c)), i ∈ support (h (a+b)) := by
  obtain ⟨x,hx,y,hy,ne,xy⟩ := fan.keep phys
  have hit : a+b ∈ S ∨ a+c ∈ S ∨ b+c ∈ S := by
    rw [cross.triple] at hx hy
    rcases hx with rfl|rfl|rfl <;> rcases hy with rfl|rfl|rfl <;>
      first | exact (ne rfl).elim | exact .inl xy | exact .inr (.inl xy) |
        exact .inr (.inr xy) | rw [add_comm] at xy; tauto
  obtain ⟨ha,hb,hc⟩ := cross.on
  have sa := d.edges _ (fan.in_drop ha)
  have sb := d.edges _ (fan.in_drop hb)
  have four := cross.four
  rw [← fan.add ha.1 hb.1,map_add] at four
  have simple {u v} (hu : u ∈ outside S H) (hv : v ∈ outside S H) (sum : u+v ∈ S) :
      Simple (h (p u) + h (p v)) := by
    rw [← map_add,fan.add hu hv]
    exact d.edges _ (fan.inside sum (fan.pivot.cross hv hu))
  rw [fan.supports cross d]
  rcases hit with ab|ac|bc
  · have low := (simple ha.1 hb.1 ab).light
    omega
  · obtain ⟨i,hi,hi'⟩ := meet four sa sb nz (simple ha.1 hc.1 ac)
    exact ⟨i,hi,.inl hi'⟩
  rw [add_comm] at four
  obtain ⟨i,hi,hi'⟩ := meet four sb sa nz (simple hb.1 hc.1 bc)
  exact ⟨i,hi,.inr hi'⟩

end GroupOptimization.DeltaModularIP.Shared.Terminal.Last

/-! # Enclosing all but one end of the last projected spoke

The blocked cut has enough room to include all four specified endpoints
by adding the missing ones to the gate. When no pair of spokes has a
physical sum, strength of the projection forces the last edge to touch
the cut, since otherwise its gate would not grow.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Terminal

open Relations Function
open scoped Classical

theorem lastEnd :
    open Finset Matrix Module Binary Clique Block in
    ∀ {K : Type} [AddCommGroup K] [Module (ZMod 2) K] [Fintype K]
      {M V : Type} [Fintype M] [Fintype V] (S : Set K) (Q H : Submodule (ZMod 2) K)
      (e : K) (p : K →ₗ[ZMod 2] K) (t : K →ₗ[ZMod 2] Bits M)
      (h : K →ₗ[ZMod 2] Bits (M ⊕ V)),
      Fan S Q H e p → Sketch (drop S e p) Q t h →
      (¬ TwoSum S H → Strong (drop S e p) Q) →
      ∀ a b c, Crossing S H e h a b c →
      Blocked (window S H p a b) h (support (h (a+b))) (roots M V) →
        ∃ U Z, Corner S H p h a b c U Z ∧ Disjoint U (roots M V) := by
  rintro K _ _ _ M V _ _ S Q H e p t h fan d strong a b c cross ⟨U,sub,ne,low⟩
  let W := window S H p a b
  let G := gate W h U
  let D := support (h (a+b))
  let Z := G ∪ (D \ (U ∪ G))
  have size : Z.ncard ≤ 3 := by
    have sum := Set.ncard_inter_add_ncard_sdiff_eq_ncard D (U ∪ G)
    have four : D.ncard = 4 := cross.four
    change G.ncard < (D ∩ (U ∪ G)).ncard at low
    exact (Set.ncard_union_le _ _).trans (by omega)
  have ends : D ⊆ U ∪ Z := by
    intro i hi
    by_cases hit : i ∈ U ∪ G
    · exact hit.imp_right (fun m ↦ .inl m)
    exact .inr (.inr ⟨hi,hit⟩)
  have used : U ⊆ covered W h := sub.trans Set.sdiff_subset
  have away : Disjoint U (roots M V) := Set.disjoint_left.mpr fun _ hu ↦ (sub hu).2
  refine ⟨U,Z,⟨used,ne,size,Set.subset_union_left,ends,?_⟩,away⟩
  by_contra! large
  have upper : (support (h (p c))).ncard ≤ 2 := (d.edges _ (fan.in_drop cross.on.2.2)).light
  have eq := Set.eq_of_subset_of_ncard_le
    (show support (h (p c)) \ (U ∪ Z) ⊆ support (h (p c)) from Set.sdiff_subset)
    (upper.trans large)
  have miss (i) (hi : i ∈ support (h (p c))) : i ∉ U ∪ Z := (eq.symm.subset hi).2
  by_cases phys : TwoSum S H
  · have nz : h (p c) ≠ 0 := by
      intro zero
      simp [zero] at large
    obtain ⟨i,hi,hit⟩ := Last.shared fan d cross phys nz
    exact miss _ hi (ends hit)
  have free_sub : U ⊆ free (drop S e p) h := by
    intro i hi
    obtain ⟨x,hx,hit⟩ := used hi
    exact ⟨⟨x,fan.window_sub cross hx,hit⟩,(sub hi).2⟩
  have high := neighbors _ _ _ _ d (strong phys) U free_sub ne
  have same : gate (drop S e p) h U ⊆ Z := by
    rw [fan.all_drop cross]
    rintro i ⟨⟨x,⟨hx,j,hj,hit⟩,mem⟩,off⟩
    rcases hx with rfl|inside
    · exact (miss j hit (.inl hj)).elim
    exact .inl ⟨⟨x,⟨inside,j,hj,hit⟩,mem⟩,off⟩
  exact (by decide : ¬ 4 ≤ 3) (high.trans ((Set.ncard_le_ncard same).trans size))

end GroupOptimization.DeltaModularIP.Shared.Terminal

/-! # All small sides, including the last terminal split -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Terminal

open Finset Matrix Module Binary Function Clique Relations Block
open scoped Classical

theorem cornerTip :
    ∀ {K : Type} [AddCommGroup K] [Module (ZMod 2) K] [Fintype K]
      {M V : Type} [Fintype M] [Fintype V] (S : Set K) (Q H : Submodule (ZMod 2) K)
      (e : K) (p : K →ₗ[ZMod 2] K) (t : K →ₗ[ZMod 2] Bits M)
      (h : K →ₗ[ZMod 2] Bits (M ⊕ V)),
      Public Q t → Strong S Q → Disjoint S (Q : Set K) → Short S Q →
      Fan S Q H e p → Sketch (drop S e p) Q t h →
      ∀ a b c, Crossing S H e h a b c →
      ∀ U Z, Corner S H p h a b c U Z → Disjoint U (roots M V) →
        ∃ m χ, Tip S Q t c m χ := by
  intro K _ _ _ M V _ _ S Q H e p t h pub st clean short fan d a b c cross U Z bound apart
  obtain ⟨X,gr⟩ := enclose S Q H e p t h fan d a b c cross U Z bound
  obtain ⟨full,dim⟩ := squeeze S Q H e p t h X U Z c st short fan d gr apart
  exact from_group pub clean fan d gr apart full dim

theorem crossDraw : CrossDraw := by
  intro K _ _ _ M V _ _ S Q H e p t h pub tr st clean _ ih short fan d a b c cross
  have strong := (pivotWeak S Q H e p t pub tr st short fan.pivot).2
  have blocked := blockCross S Q H e p t h pub tr fan d a b c cross
  obtain ⟨U,Z,bound,apart⟩ := lastEnd S Q H e p t h fan d strong a b c cross blocked
  obtain ⟨m,χ,tip⟩ := cornerTip S Q H e p t h pub st clean short fan d a b c cross U Z bound apart
  exact tipDraw S Q t c m χ pub tr st tip ih

theorem smallSides : SmallSides := crossStep crossDraw

end GroupOptimization.DeltaModularIP.Shared.Terminal

end

/-! # Choosing a minimum stage and refining its fibers to components -/

namespace GroupOptimization.DeltaModularIP.Shared.Terminal

open Module Binary Clique Relations
open scoped Classical

variable {E C R J : Type} {A X : Space E} {p : E → C}
  {g : Bits E →ₗ[ZMod 2] Bits R} {c : E → J} {t : E → E}

private theorem initial [Fintype E] (A : Space E) (p : E → C)
    (g : Bits E →ₗ[ZMod 2] Bits R) : Stage A p g ⊤ id := by
  refine ⟨le_top, fun _ _ eq ↦ congrArg p eq, fun _ _ _ ↦ Submodule.mem_top, ?_⟩
  intro j
  apply (Submodule.finrank_map_le _ _).trans
  rw [piece, Set.preimage_id, Block.center, ← finrank_sectionSpace_eq_finrank_inf_ker]
  apply (Submodule.finrank_le _).trans
  simp

private theorem finer (split : Clique.Independent X c)
    (comp : ∀ i, Component X (t ⁻¹' {t i})) : Refines t c := by
  intro i j eq
  let S := t ⁻¹' {t j}
  let T := c ⁻¹' {c j}
  have cl : ClosedOn X (S ∩ T) := by
    intro x hx
    have he : (S ∩ T).indicator x = S.indicator (T.indicator x) := by
      funext k
      by_cases hk : k ∈ S <;> simp [Set.indicator, hk]
    rw [he]
    exact (comp j).2.1 _ (split {c j} x hx)
  have same : S ∩ T = S :=
    (comp j).2.2 _ Set.inter_subset_left ⟨j, rfl, rfl⟩ cl
  exact (show i ∈ S ∩ T from same.symm ▸ (show i ∈ S from eq)).2

private theorem refined [Fintype E] (h : Stage A p g X c)
    (split : Clique.Independent X t) (comp : ∀ i, Component X (t ⁻¹' {t i})) :
    Stage A p g X t := by
  have ref := finer h.split comp
  refine ⟨h.contains, fun i j eq ↦ h.refines i j (ref i j eq), split, ?_⟩
  intro j
  have sub : ∃ k, t ⁻¹' {j} ⊆ c ⁻¹' {k} := by
    by_cases hit : j ∈ Set.range t
    · obtain ⟨i, rfl⟩ := hit
      exact ⟨c i, fun l hl ↦ ref l i hl⟩
    exact ⟨c j, fun i hi ↦ (hit ⟨i, hi⟩).elim⟩
  obtain ⟨k, hk⟩ := sub
  have le : piece X t j ≤ piece X c k := by
    intro x hx
    refine ⟨hx.1, LinearMap.mem_ker.mpr ?_⟩
    funext i
    exact congrFun (LinearMap.mem_ker.mp hx.2) ⟨i.val, fun hi ↦ i.property (hk hi)⟩
  exact (Submodule.finrank_mono (Submodule.map_mono le)).trans (h.small k)

theorem pick :
    open Finset Matrix Function Block in
    ∀ {E C R : Type} [Fintype E] [Fintype C] [Fintype R]
      (A : Space E) (p : E → C) (g : Bits E →ₗ[ZMod 2] Bits R),
      ∃ (X : Space E) (c : E → E), Stage A p g X c ∧ Least A p g X ∧
        ∀ i, Component X (c ⁻¹' {c i}) := by
  intro E C R _ _ _ A p g
  let P (n : ℕ) := ∃ (J : Type) (_ : Fintype J) (X : Space E) (c : E → J),
    Stage A p g X c ∧ finrank (ZMod 2) X = n
  have ex : ∃ n, P n := ⟨_, E, inferInstance, ⊤, id, initial A p g, rfl⟩
  obtain ⟨J, _, X, c, h, rank⟩ := Nat.find_spec ex
  obtain ⟨t, split, comp⟩ := splitComponents X
  refine ⟨X, t, refined h split comp, ?_, comp⟩
  intro K inst Y d hy le
  have bound := rank.trans_le (Nat.find_min' ex ⟨K, inst, Y, d, hy, rfl⟩)
  exact (Submodule.eq_of_le_of_finrank_le le bound).ge

end GroupOptimization.DeltaModularIP.Shared.Terminal

/-! # Triangle cells from the modular clique core -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Terminal

open Finset Matrix Module Binary Function Clique Relations Block
open scoped Classical

theorem coordinates {E : Type} [Fintype E] (W : Space E) :
    ∃ (R : Type) (_ : Fintype R) (g : Bits E →ₗ[ZMod 2] Bits R), LinearMap.ker g = W := by
  let g : Bits E →ₗ[ZMod 2] Bits (dual W) :=
    LinearMap.pi fun y ↦ dotProductBilin (ZMod 2) (ZMod 2) y.val
  refine ⟨_,inferInstance,g,?_⟩
  apply Eq.trans _ (dual_dual W)
  ext x
  rw [LinearMap.mem_ker,mem_dual]
  exact ⟨fun h y hy ↦ congrFun h ⟨y,hy⟩,fun h ↦ funext fun y ↦ h y.val y.property⟩

theorem preserve :
    GraphicCore → Extending := by
  intro core E C M _ _ _ p A f four ind pair
  obtain ⟨R,ir,g,ker⟩ := coordinates (A ⊓ LinearMap.ker f)
  obtain ⟨X,c,stage,least,components⟩ := pick A p g
  have eq : LinearMap.ker (g.comp (load X c)) =
      A.comap (load X c) ⊓ LinearMap.ker (f.comp (load X c)) := by
    rw [LinearMap.ker_comp,ker,Submodule.comap_inf,LinearMap.ker_comp]
  obtain ⟨V,iv,h,render,simple⟩ := core _ _ _ four
    (markerPairs A p g X c f stage components ker pair) eq
    (thinBoundary A p g X c stage least ind)
  obtain ⟨u,same,cells⟩ := markerCells A p g X c f stage h render
    (fun e ↦ by convert simple e using 3)
  exact ⟨E,V,inferInstance,iv,c,X,u,stage.refines,same,cells⟩

theorem decompose :
    GraphicCore → Clique.Triangle := by
  intro core E C M _ _ _ tag A f four ind pair
  obtain ⟨J,V,ij,iv,c,X,u,ref,render,cells⟩ := preserve core tag A f four ind pair
  refine ⟨J,M ⊕ V,ij,inferInstance,c,X,u,ref,?_,cells⟩
  ext x
  simpa only [Submodule.mem_inf,LinearMap.mem_ker,map_zero] using (render x 0).symm

end GroupOptimization.DeltaModularIP.Shared.Terminal

end

/-! # The remaining inputs to the large-clique model -/


/-! # From large sides to the modular-clique input of parent recovery -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Terminal

open Finset Matrix Module Binary Function Clique Relations Block
open scoped Classical

theorem remaining :
    LargeSide → Ambient := fun large ↦ induction large smallSides

end GroupOptimization.DeltaModularIP.Shared.Terminal

end

/-! # Matching planes avoiding each requested split -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Terminal

open Finset Matrix Module Binary Function Clique Relations Block
open scoped Classical

theorem twoMatchings :
    ∀ {K : Type} [AddCommGroup K] [Module (ZMod 2) K] [Fintype K]
      {N W : Type} [Fintype N] [Fintype W] (X : Set K) (B : Submodule (ZMod 2) K)
      (v : K →ₗ[ZMod 2] Bits N) (h : K →ₗ[ZMod 2] Bits (N ⊕ W)),
      Interface X B v → Sketch X B v h → rk B = 3 → B ≤ lin X →
      5 ≤ rk (lin X) → ∀ w, special B v w → Repeated X B w := by
  intro K _ _ _ N W _ _ X B v h face d dim sub large w sp x hx nz ne
  have le : B ≤ whole X B := le_sup_left
  have bits : support (h x) ⊆ roots N W :=
    (d.roots_iff face.pub (le hx)).mpr hx
  have small : Simple (h x) := by
    rw [d.acts _ hx]
    exact ((sp.2.2.2 x hx).mpr ne).terminal_map W
  have size := small.two (fun zero ↦ nz (d.inj (le hx) (le B.zero_mem)
    (zero.trans (map_zero _).symm)))
  have cover : support (h x) ⊆ covered X h := support_lin (sub hx)
  rcases pathsOrBlock X h (support (h x)) (roots N W \ support (h x))
      d.edges (cover.trans Set.subset_union_left) with bad|⟨g,send,inj⟩
  · exact (unblocked X B v h face d large _ bits size bad).elim
  exact traceMatching X B v h face d dim sub w sp x hx nz ne g send inj

end GroupOptimization.DeltaModularIP.Shared.Terminal

end

/-! # Transferring the selected boundary edges to the public side -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Terminal

open Finset Matrix Module Binary Function Clique Relations Block
open scoped Classical

variable {K : Type} [AddCommGroup K] [Module (ZMod 2) K]
    {E M V : Type} {S X Y : Set K} {Q B : Submodule (ZMod 2) K}
    {t : K →ₗ[ZMod 2] Bits M} {x y : K}
    {h : K →ₗ[ZMod 2] Bits (M ⊕ V)} {U : Set (M ⊕ V)}
    {N W : Type} {v : K →ₗ[ZMod 2] Bits N} {w d : K}

theorem Split.left_lower [Fintype K] (cut : Split S X Y Q B) :
    rk (whole X B) < rk (whole S Q) := by
  have sub : B ≤ lin X := cut.meet.le.trans inf_le_left
  rw [whole,sup_eq_right.mpr sub]
  exact lt_of_not_ge fun le ↦ cut.left (Submodule.eq_of_le_of_finrank_le
    ((Submodule.span_mono cut.sub).trans le_sup_right) le)

theorem Split.right_lower [Fintype K] (cut : Split S X Y Q B) (w d : K) :
    rk (whole (Y ∪ five B w d) Q) < rk (whole S Q) := by
  have sub : lin (five B w d) ≤ whole Y Q :=
    (Submodule.span_le.mpr (show five B w d ⊆ (B : Set K) from fun _ hz ↦ hz.1)).trans
      (cut.meet.le.trans inf_le_right)
  have ys : Y ⊆ S := by rw [cut.rest]; exact Set.sdiff_subset
  have eq : whole (Y ∪ five B w d) Q = whole Y Q := by
    rw [whole,lin,Submodule.span_union,← sup_assoc]
    exact sup_eq_left.mpr sub
  rw [eq]
  exact lt_of_not_ge fun le ↦ cut.right (Submodule.eq_of_le_of_finrank_le
    (sup_le_sup le_rfl (Submodule.span_mono ys)) le)

theorem twoSides : TwoSides := by
  intro K _ _ _ M _ S X Y Q B t pub tr st cut large ih
  obtain ⟨N,iN,v,face⟩ := cutInterface S X Y Q B t pub tr st cut
  have smaller : rk (whole X B) ≤ rk (whole S Q) - 1 := by
    have := cut.left_lower; omega
  have draw := ih X B v smaller face.pub face.traces face.strong
  obtain ⟨W,iW,h,inj,acts,edges⟩ := draw
  have sk : Sketch X B v h := ⟨inj,acts,edges⟩
  obtain ⟨w,sp⟩ := fourWord X B v face
  have repeated := twoMatchings X B v h face sk cut.rank (cut.meet.le.trans inf_le_left) large w sp
  obtain ⟨d,choice⟩ := chooseFive X Q B w cut.rank sp.1 sp.2.1 repeated
  exact ⟨N,iN,v,w,d,face,sp,choice,⟨W,iW,h,inj,acts,edges⟩,
    fiveTraces S X Y Q B t v w d tr cut face sp choice,cut.right_lower w d⟩

end GroupOptimization.DeltaModularIP.Shared.Terminal

end

/-! # Drawing both sides at smaller rank and restoring the common clique -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Terminal

open Finset Matrix Module Binary Function Clique Relations Block
open scoped Classical

theorem assembleSides :
    TwoSides → FiveStrong → RestoreSix → Glue → LargeSide := by
  intro sides connect last join K _ _ _ M _ S Q t pub tr st _ _ ih big
  obtain ⟨X,Y,B,cut⟩ := findMax S Q big
  obtain ⟨N,iN,v,w,d,face,sp,choice,left,trace,lower⟩ :=
    sides S X Y Q B t pub tr st cut.toSplit cut.large ih
  have right := connect S X Y Q B w d pub.lower st cut sp.1 sp.2.1 choice
  obtain ⟨V,iV,h,inj,acts,edges⟩ := ih (Y ∪ five B w d) Q t (by omega) pub trace right
  have sk : Sketch (Y ∪ five B w d) Q t h := ⟨inj,acts,edges⟩
  exact join S X Y Q B t v cut.toSplit face.pub left h (sk.restrict Set.subset_union_left)
    (last S X Y Q B t v w d pub tr cut.toSplit face sp choice right h sk)

theorem largeSide : LargeSide := assembleSides twoSides fiveStrong restoreSix glue

end GroupOptimization.DeltaModularIP.Shared.Terminal

end

/-! # The graphic core and the triangle refinement theorem -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Terminal

open Finset Matrix Module Binary Function Clique Relations Block
open scoped Classical

theorem ambient : Ambient := remaining largeSide

theorem graphicCore : GraphicCore := translate ambient

theorem extending : Extending := preserve graphicCore

end GroupOptimization.DeltaModularIP.Shared.Terminal

namespace GroupOptimization.DeltaModularIP.Shared.Clique

theorem triangle : Triangle := Terminal.decompose Terminal.graphicCore

end GroupOptimization.DeltaModularIP.Shared.Clique


end
