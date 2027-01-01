import GeneralDeltaIP.AstraRegular.GridPrepare

/-! # Ordered row types and counting distinct labels -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Astra.Regular.FiniteGrid

open Binary Function Module
open Grid (Edge Vertex)
open scoped Classical

open Finset Matrix
open Grid (FullyLinked)

variable {𝕜 : Type} [Field 𝕜]

section

variable {E : Type}

def Axes (U : Space 𝕜 E) (B : Set E) (w : E → Bits 𝕜 E) : Prop :=
  ∀ r ∈ B, w r ∈ U ∧ ∀ i ∈ B, w r i = if i = r then 1 else 0

abbrev RowType (𝕜 : Type) [Fintype 𝕜] (t : ℕ) := Fin (Fintype.card 𝕜 ^ t)

structure RowTable [Fintype 𝕜] [Fintype E] (U : Space 𝕜 E) (X Y : Set E) (P : Set (Set E)) (t : ℕ)
    (f : E → ℕ) (w : E → Bits 𝕜 E) (z : E → RowType 𝕜 t) (H : E → RowType 𝕜 t → 𝕜) : Prop
    extends BasisOrder U X Y P t f where
  axes : Axes U (X ∪ ordinary X Y P) w
  tag : ∀ r ∈ ordinary X Y P, ∀ s ∈ ordinary X Y P,
    z r = z s ↔ ∀ i ∈ Y, w r i = w s i
  bit : ∀ r ∈ ordinary X Y P, ∀ e ∈ ⋃₀ P,
    w r e = if f r < f e then H e (z r) else 0

def ReadRows (𝕜 : Type) [Field 𝕜] [Fintype 𝕜] : Prop :=
  ∀ {E : Type} [Fintype E] (U : Space 𝕜 E) (X Y : Set E) (P : Set (Set E)) (t : ℕ) (f : E → ℕ),
    BasisOrder U X Y P t f →
    ∃ w z H, RowTable U X Y P t f w z H

def ReadBasis (𝕜 : Type) [Field 𝕜] : Prop :=
  ∀ {E : Type} [Fintype E] (U : Space 𝕜 E) (B : Set E), IsBasis U B →
    (∃ w, Axes U B w) ∧ (∀ w, Axes U B w →
      ∀ x ∈ U, x = ∑ r ∈ B.toFinset, x r • w r)

end

section

variable {E : Type} [Fintype E] {U : Space 𝕜 E} {B : Set E} {w : E → Bits 𝕜 E}

theorem IsBasis.unique (h : IsBasis U B) {x y : Bits 𝕜 E} (hx : x ∈ U) (hy : y ∈ U)
    (same : ∀ i ∈ B, x i = y i) : x = y := by
  have pin : x - y ∈ center U B := by
    refine ⟨U.sub_mem hx hy,LinearMap.mem_ker.mpr ?_⟩
    funext i
    exact sub_eq_zero.mpr (same i i.property)
  funext e
  have mem : e ∈ hull U B := by
    have top : rk U B = rk U Set.univ := h.2
    exact le_antisymm ((Linking.mono U (Set.subset_univ (insert e B))).trans_eq top.symm)
      (Linking.mono U (Set.subset_insert e B))
  exact sub_eq_zero.mp ((mem_hull U B e).mp mem _ pin)

theorem IsBasis.axes (h : IsBasis U B) : ∃ w, Axes U B w := by
  have full : project U B = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [Module.finrank_pi,← Nat.card_eq_fintype_card,Nat.card_coe_set_eq]
    exact h.1
  have lift (r : E) : ∃ x ∈ U, restrictCoords 𝕜 B x =
      fun i ↦ if i.val = r then 1 else 0 :=
    mem_project.mp (full.ge Submodule.mem_top)
  choose w mem eval using lift
  exact ⟨w,fun r _ ↦ ⟨mem r,fun i hi ↦ congrFun (eval r) ⟨i,hi⟩⟩⟩

theorem IsBasis.expand (h : IsBasis U B) (axes : Axes U B w) {x : Bits 𝕜 E} (hx : x ∈ U) :
    x = ∑ r ∈ B.toFinset, x r • w r := by
  apply h.unique hx (U.sum_mem fun r hr ↦ U.smul_mem _ (axes r (Set.mem_toFinset.mp hr)).1)
  intro i hi
  rw [Finset.sum_apply,Finset.sum_eq_single_of_mem i (Set.mem_toFinset.mpr hi)]
  · simp [Pi.smul_apply,(axes i hi).2 i hi]
  intro r hr diff
  rw [Pi.smul_apply,(axes r (Set.mem_toFinset.mp hr)).2 i hi,ite_eq_right diff.symm,smul_zero]

theorem readBasis : ReadBasis 𝕜 :=
  fun _ _ h ↦ ⟨h.axes,fun _ axes _ hx ↦ h.expand axes hx⟩

theorem Axes.zero_of_hull (axes : Axes U B w) {S : Set E} {r e : E}
    (hr : r ∈ B) (sub : S ⊆ B) (off : r ∉ S) (mem : e ∈ hull U S) : w r e = 0 := by
  apply (mem_hull U S e).mp mem
  refine ⟨(axes r hr).1,LinearMap.mem_ker.mpr ?_⟩
  funext i
  change w r i = 0
  rw [(axes r hr).2 i (sub i.property),ite_eq_right (show i.val ≠ r from fun eq ↦ off (eq ▸ i.property))]

end

section

variable {E : Type} [Fintype E] {U : Space 𝕜 E} {X Y : Set E} {P : Set (Set E)}
    {t : ℕ} {w v : E → Bits 𝕜 E} {r s e : E} {f : E → ℕ}

namespace Rows

/-- Two ordinary rows agreeing on the last terminal have identical
differences from their corresponding axes in the last basis. -/
theorem difference (b : BasisOrder U X Y P t f)
    (a : Axes U (X ∪ ordinary X Y P) w) (c : Axes U (Y ∪ ordinary X Y P) v)
    (hr : r ∈ ordinary X Y P) (hs : s ∈ ordinary X Y P)
    (agree : ∀ i ∈ Y, w r i = w s i) : w r - v r = w s - v s := by
  have wr := a r (.inr hr)
  have ws := a s (.inr hs)
  have vr := c r (.inr hr)
  have vs := c s (.inr hs)
  apply b.last.unique (U.sub_mem wr.1 vr.1) (U.sub_mem ws.1 vs.1)
  rintro i (iy|io)
  · have nr : i ≠ r := fun eq ↦ hr (.inl (.inr (eq ▸ iy)))
    have ns : i ≠ s := fun eq ↦ hs (.inl (.inr (eq ▸ iy)))
    rw [Pi.sub_apply,Pi.sub_apply,agree i iy,vr.2 i (.inl iy),vs.2 i (.inl iy),
      ite_eq_right nr,ite_eq_right ns]
  rw [Pi.sub_apply,Pi.sub_apply,wr.2 i (.inr io),ws.2 i (.inr io),
    vr.2 i (.inr io),vs.2 i (.inr io),sub_self,sub_self]

theorem entry (b : BasisOrder U X Y P t f)
    (a : Axes U (X ∪ ordinary X Y P) w) (c : Axes U (Y ∪ ordinary X Y P) v)
    (hr : r ∈ ordinary X Y P) (he : e ∈ ⋃₀ P) :
    w r e = if f r < f e then (w r - v r) e else 0 := by
  have outside : e ∉ X ∪ Y := fun h ↦ Set.disjoint_left.mp b.off h he
  have regular : r ∉ X ∪ Y := fun h ↦ hr (.inl h)
  have ne : f r ≠ f e := by
    intro same
    have eq := b.inj regular outside same
    exact hr (.inr (eq.symm ▸ he))
  rcases lt_or_gt_of_ne ne with lt | gt
  · have after : e ∈ (prefixSet X Y f (f e))ᶜ :=
      fun h ↦ h.elim (fun x ↦ outside (.inl x)) (fun z ↦ (lt_irrefl _) z.2)
    have before : r ∈ prefixSet X Y f (f e) := .inr ⟨regular,lt⟩
    have mem := (spanPrefix U X Y P t f b (f e)).2 after
    have zero := c.zero_of_hull (.inr hr) (Set.union_subset_union_right _ Set.sdiff_subset)
      (fun h ↦ h.elim (fun y ↦ regular (.inr y)) (fun z ↦ z.2 before)) mem
    rw [ite_eq_left lt,Pi.sub_apply,zero,sub_zero]
  have before : e ∈ prefixSet X Y f (f r) := .inr ⟨outside,gt⟩
  have after : r ∉ prefixSet X Y f (f r) :=
    fun h ↦ h.elim (fun x ↦ regular (.inl x)) (fun z ↦ (lt_irrefl _) z.2)
  rw [ite_eq_right gt.not_gt]
  exact a.zero_of_hull (.inr hr) (Set.union_subset_union_right _ Set.inter_subset_left)
    (fun h ↦ h.elim (fun x ↦ regular (.inl x)) (fun z ↦ after z.2))
    ((spanPrefix U X Y P t f b (f r)).1 before)

end Rows

theorem readRows [Fintype 𝕜] : ReadRows 𝕜 := by
  intro E _ U X Y P t f b
  obtain ⟨w,a⟩ := b.first.axes
  obtain ⟨v,c⟩ := b.last.axes
  let code : (Y → 𝕜) ≃ RowType 𝕜 t := Fintype.equivFinOfCardEq (by
    rw [Fintype.card_fun,← Nat.card_eq_fintype_card (α := Y),Nat.card_coe_set_eq,b.right])
  let z (r : E) := code (fun i ↦ w r i)
  let H (e : E) (q : RowType 𝕜 t) := if h : ∃ r ∈ ordinary X Y P, z r = q then (w h.choose - v h.choose) e else 0
  have tag (r s : E) : z r = z s ↔ ∀ i ∈ Y, w r i = w s i := by
    unfold z
    rw [code.injective.eq_iff]
    exact ⟨fun eq i hi ↦ congrFun eq ⟨i,hi⟩,fun same ↦ funext fun i ↦ same i i.property⟩
  refine ⟨w,z,H,b,a,fun r _ s _ ↦ tag r s,?_⟩
  intro r hr e he
  have mem : ∃ s ∈ ordinary X Y P, z s = z r := ⟨r,hr,rfl⟩
  rw [Rows.entry b a c hr he]
  simp only [H,dite_eq_left mem,Rows.difference b a c hr mem.choose_spec.1 ((tag r _).mp mem.choose_spec.2.symm)]

end

section

variable {E : Type}

/-- No zero or repeated columns in the given table. -/
def Distinct (w : E → Bits 𝕜 E) (B D : Set E) : Prop :=
  (∀ e ∈ D, ∃ r ∈ B, w r e ≠ 0) ∧
    ∀ e ∈ D, ∀ i ∈ D, (∀ r ∈ B, w r e = w r i) → e = i

def Sparse (𝕜 : Type) [Field 𝕜] (n a : ℕ) : Prop :=
  ∀ {E : Type} [Fintype E] (U : Space 𝕜 E), OmitBoth n U → ∀ D : Set E,
    (∀ e ∈ D, ∃ x ∈ U, x e ≠ 0) →
    (∀ e ∈ D, ∀ i ∈ D, (∀ x ∈ U, x e = x i) → e = i) → D.ncard ≤ a * rk U D

def LabelDensity (𝕜 : Type) [Field 𝕜] : Prop :=
  ∀ (n a : ℕ), Sparse 𝕜 n a → ∀ {E : Type} [Fintype E] (U : Space 𝕜 E) (D : Set E),
    OmitBoth n U → (∀ e ∈ D, ∃ x ∈ U, x e ≠ 0) →
    (∀ e ∈ D, ∀ i ∈ D, (∀ x ∈ U, x e = x i) → e = i) →
    D.ncard ≤ a * rk U D

def ColumnDensity (𝕜 : Type) [Field 𝕜] : Prop :=
  ∀ (n a : ℕ), Sparse 𝕜 n a → ∀ {E : Type} [Fintype E] (U : Space 𝕜 E)
    (B D : Set E) (w : E → Bits 𝕜 E),
    OmitBoth n U → IsBasis U B → Axes U B w → Distinct w B D →
    D.ncard ≤ a * B.ncard

def RowDensity (𝕜 : Type) [Field 𝕜] : Prop :=
  ∀ (n a : ℕ), Sparse 𝕜 n a → ∀ {E : Type} [Fintype E] (U : Space 𝕜 E)
    (B D L : Set E) (w : E → Bits 𝕜 E),
    OmitBoth n U → IsBasis U B → Axes U B w → D ⊆ B → Disjoint B L →
    Distinct (fun i r ↦ w r i) L D → D.ncard ≤ a * L.ncard

end

section

/-- The dependency with a prescribed unit coordinate outside the basis. -/
theorem Axes.fundamental {E : Type} [Fintype E] {U : Space 𝕜 E} {B : Set E} {w : E → Bits 𝕜 E}
    (axes : Axes U B w) (basis : IsBasis U B) (e : E) (off : e ∉ B) :
    ∃ y ∈ dual U, (∀ r ∈ B, y r = w r e) ∧ ∀ i ∉ B, y i = if i = e then -1 else 0 := by
  let v := B.indicator (fun r ↦ w r e)
  refine ⟨v - Pi.single e 1,mem_dual.mpr ?_,?_,?_⟩
  · intro x hx
    have read : x ⬝ᵥ v = x e := by
      have eq := congrFun (basis.expand axes hx) e
      rw [Finset.sum_apply] at eq
      refine Eq.trans ?_ eq.symm
      rw [dotProduct,← sum_subset (subset_univ B.toFinset) ?_]
      · apply sum_congr rfl
        intro r hr
        rw [Pi.smul_apply,smul_eq_mul,show v r = w r e from
          Set.indicator_of_mem (Set.mem_toFinset.mp hr) _]
      intro r _ out
      have miss : r ∉ B := fun mem ↦ out (Set.mem_toFinset.mpr mem)
      simp [v,miss]
    rw [dotProduct_sub,dotProduct_single,mul_one,read,sub_self]
  · intro r hr
    have ne : r ≠ e := fun eq ↦ off (eq ▸ hr)
    simp [v,hr,ne]
  intro i hi
  by_cases same : i = e <;> simp [v,hi,same,off]

theorem sparseBound [Fintype 𝕜] (n : ℕ) (hn : 4 ≤ n) : ∃ a : ℕ, 1 ≤ a ∧ Sparse 𝕜 n a := by
  obtain ⟨a,ha,up⟩ := density (𝕜 := 𝕜) n hn
  refine ⟨a * Fintype.card 𝕜, Nat.mul_pos ha Fintype.card_pos, ?_⟩
  intro E _ U excluded D live separate
  choose! x hx nz using (show ∀ P ∈ Points U D, ∃ x ∈ U, ∀ i ∈ D, hull U {i} = P → x i ≠ 0 by
    intro P hp
    by_cases yes : ∃ j ∈ D, hull U {j} = P
    · obtain ⟨j,hj,rfl⟩ := yes
      obtain ⟨x,hx,nz⟩ := live j hj
      refine ⟨x,hx,fun i _ eq ↦ ?_⟩
      obtain ⟨c,h⟩ := Growth.same_column eq
      rw [h x hx]
      exact mul_ne_zero c.ne_zero nz
    exact ⟨0,U.zero_mem,fun j hj eq ↦ (yes ⟨j,hj,eq⟩).elim⟩)
  have inside (e : E) (he : e ∈ D) : hull U {e} ∈ Points U D := by
    obtain ⟨y,hy,nz⟩ := live e he
    apply singleton_point (sub_hull U D he)
    intro loop
    apply nz
    exact (mem_hull U ∅ e).mp loop y ⟨hy,LinearMap.mem_ker.mpr
      (funext fun i ↦ (Set.notMem_empty _ i.property).elim)⟩
  let code (e : E) := (hull U {e}, x (hull U {e}) e)
  have inj : Set.InjOn code D := by
    intro e he j hj same
    have eq : hull U {e} = hull U {j} := congrArg Prod.fst same
    have bit : x (hull U {e}) e = x (hull U {j}) j := congrArg Prod.snd same
    obtain ⟨c,h⟩ := Growth.same_column eq
    have good := inside j hj
    rw [eq,h _ (hx _ good)] at bit
    have one : (c : 𝕜) = 1 := mul_right_cancel₀ (nz _ good j hj rfl) (by rwa [one_mul])
    exact separate e he j hj (fun y hy ↦ by rw [h y hy,one,one_mul])
  have sub : code '' D ⊆ Points U D ×ˢ (Set.univ : Set 𝕜) := by
    rintro _ ⟨e,he,rfl⟩
    exact ⟨inside e he,Set.mem_univ _⟩
  rw [← inj.ncard_image]
  refine (Set.ncard_le_ncard sub).trans ?_
  rw [Set.ncard_prod, Set.ncard_univ, Nat.card_eq_fintype_card, mul_right_comm a]
  exact Nat.mul_le_mul_right _ (up U excluded D)

theorem labelDensity : LabelDensity 𝕜 := by
  intro n a sparse E _ U D exc
  exact sparse U exc D

theorem columnDensity : ColumnDensity 𝕜 := by
  intro n a sparse E _ U B D w excluded basis axes diff
  have rank : rk U D ≤ B.ncard := (Linking.mono U (Set.subset_univ D)).trans_eq
    ((show rk U B = rk U Set.univ from basis.2).symm.trans basis.1)
  refine le_trans (labelDensity n a sparse U D excluded ?_ ?_) (Nat.mul_le_mul_left _ rank)
  · intro e he
    obtain ⟨r,hr,nz⟩ := diff.1 e he
    exact ⟨w r,(axes r hr).1,nz⟩
  intro e he i hi eq
  exact diff.2 e he i hi (fun r hr ↦ eq _ (axes r hr).1)

/-- Pinning the dual off the basis and the test labels retains the
fundamental dependencies of the test labels, in dimension at most |L|. -/
theorem rowDensity : RowDensity 𝕜 := by
  intro n a sparse E _ U B D L w excluded basis axes db off diff
  let W := center (dual U) (B ∪ L)ᶜ
  have exc : OmitBoth n W := (paddedExclusion n _ _ excluded.dual).1
  have rank : rk W D ≤ L.ncard := by
    refine (Linking.mono W (Set.subset_univ D)).trans ?_
    have dim := Outside.pin_rank (dual U) (B ∪ L)ᶜ Set.univ
    rw [Set.univ_union,← nullity_add_dual_rank U (B ∪ L)] at dim
    have bound := Linking.mono U (show B ⊆ B ∪ L from Set.subset_union_left)
    rw [basis.1] at bound
    rw [nullity,Set.ncard_union_eq off] at dim
    unfold W
    omega
  have read (e : E) (he : e ∈ L) : ∃ y ∈ W, ∀ r ∈ B, y r = w r e := by
    obtain ⟨y,hy,onB,other⟩ := axes.fundamental basis e (Set.disjoint_right.mp off he)
    refine ⟨y,⟨hy,LinearMap.mem_ker.mpr ?_⟩,onB⟩
    funext i
    have miss : i.val ∉ B := fun mem ↦ i.property (.inl mem)
    have ne : i.val ≠ e := fun eq ↦ i.property (.inr (eq.symm ▸ he))
    exact (other _ miss).trans (ite_eq_right ne)
  refine le_trans (labelDensity n a sparse W D exc ?_ ?_) (Nat.mul_le_mul_left _ rank)
  · intro r hr
    obtain ⟨e,he,nz⟩ := diff.1 r hr
    obtain ⟨y,hy,eq⟩ := read e he
    exact ⟨y,hy,by rw [eq r (db hr)]; exact nz⟩
  intro r hr s hs same
  apply diff.2 r hr s hs
  intro e he
  obtain ⟨y,hy,eq⟩ := read e he
  exact (eq r (db hr)).symm.trans ((same y hy).trans (eq s (db hs)))

end

end GroupOptimization.GeneralDeltaIP.Astra.Regular.FiniteGrid
