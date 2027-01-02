import GroupOptimization.DeltaModularIP.Shared.Minimum.Shore

/-! # Pair maps and joins on labelled binary spaces

We keep both local domains on the full label set by zero extension.
This makes the cut, the marked positions and the comparison use the
same labels even when a shore is empty.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Pair

open Function Binary

variable {ι V C : Type} (U : Submodule (ZMod 2) (ι → ZMod 2))

def Elementary (x : ι → ZMod 2) : Prop :=
  x ∈ U ∧ x ≠ 0 ∧ ∀ y ∈ U, y ≠ 0 → support y ⊆ support x → support x ⊆ support y

def Mapping [Fintype V] (f : (ι → ZMod 2) →ₗ[ZMod 2] (V → ZMod 2)) : Prop :=
  (∀ x ∈ U, ∑ v, f x v = 0) ∧
    ∀ x, Elementary U x → Nat.card (support (f x)) ≤ 2

def Supported (S : Set ι) : Prop := ∀ x ∈ U, support x ⊆ S

/-- Agreement of two pair maps on disjoint domains. -/
def Join (S : Set ι) : Prop :=
  ∃ (V : Type) (_ : Fintype V)
    (A B : Submodule (ZMod 2) (ι → ZMod 2))
    (f g : (ι → ZMod 2) →ₗ[ZMod 2] (V → ZMod 2)),
    Supported A S ∧ Supported B Sᶜ ∧ Mapping A f ∧ Mapping B g ∧
      ∀ z, z ∈ U ↔ ∃ x ∈ A, ∃ y ∈ B, z = x + y ∧ f x = g y

/-- A direct sum of local domains. Selecting whole cells keeps a word in
the domain. The public readings of every single cell use at most three
vertices and have even parity. -/
def Cells [Fintype V] (tag : ι → C) (f : (ι → ZMod 2) →ₗ[ZMod 2] (V → ZMod 2)) : Prop :=
  (∀ T : Set C, ∀ x ∈ U, (tag ⁻¹' T).indicator x ∈ U) ∧
    (∀ x ∈ U, ∑ v, f x v = 0) ∧
    ∀ c, ∃ W : Set V, Nat.card W ≤ 3 ∧
      ∀ x ∈ U, support x ⊆ tag ⁻¹' {c} → support (f x) ⊆ W

/-- A cell partition with a uniform upper bound on marked labels in each cell. -/
def Marked (tag : ι → C) (Q : Set ι) (b : ℕ) : Prop :=
  ∀ c, Nat.card ↥(Q ∩ tag ⁻¹' {c}) ≤ b

end GroupOptimization.DeltaModularIP.Shared.Pair

/-! # Restricting a pair map to supported words

The domain keeps the original label type. Thus a smaller support inside
a restricted domain can be tested directly in the original space.
-/

set_option autoImplicit false

namespace GroupOptimization.DeltaModularIP.Shared.Pair

open Function Binary

variable {ι V : Type} {U : Submodule (ZMod 2) (ι → ZMod 2)} {S : Set ι}

/-- Keep words supported on a shore without dropping any coordinates. -/
def onSet (U : Submodule (ZMod 2) (ι → ZMod 2)) (S : Set ι) :
    Submodule (ZMod 2) (ι → ZMod 2) :=
  U ⊓ LinearMap.ker (restrictCoords (ZMod 2) Sᶜ)

theorem mem_onSet {x : ι → ZMod 2} :
    x ∈ onSet U S ↔ x ∈ U ∧ support x ⊆ S := by
  rw [onSet, Submodule.mem_inf, LinearMap.mem_ker]
  apply and_congr_right
  intro _
  constructor
  · intro h i hi
    by_contra hn
    exact hi (congrFun h ⟨i, hn⟩)
  · intro h
    funext i
    exact by_contra fun hn ↦ i.property (h hn)

theorem supported_onSet (U : Submodule (ZMod 2) (ι → ZMod 2)) (S : Set ι) :
    Supported (onSet U S) S :=
  fun _ hx ↦ (mem_onSet.mp hx).2

theorem elementary_of_onSet {x : ι → ZMod 2} (hx : Elementary (onSet U S) x) :
    Elementary U x := by
  obtain ⟨hm, hn, hmin⟩ := hx
  obtain ⟨hu, hs⟩ := mem_onSet.mp hm
  exact ⟨hu, hn, fun y hy hy0 hsub ↦
    hmin y (mem_onSet.mpr ⟨hy, hsub.trans hs⟩) hy0 hsub⟩

variable [Fintype V] {f : (ι → ZMod 2) →ₗ[ZMod 2] (V → ZMod 2)}

theorem Mapping.onSet (hm : Mapping U f) (S : Set ι) : Mapping (Pair.onSet U S) f :=
  ⟨fun x hx ↦ hm.1 x (mem_onSet.mp hx).1, fun x hx ↦ hm.2 x (elementary_of_onSet hx)⟩

end GroupOptimization.DeltaModularIP.Shared.Pair

/-! # Joins on every cut respecting the cells

The cell argument uses parity to exclude a reading
of weight three. Disjoint domains give simultaneous
joins by restriction of a single common map.
-/

set_option autoImplicit false

namespace GroupOptimization.DeltaModularIP.Shared.Pair

open Function

variable {ι V C : Type} {U : Submodule (ZMod 2) (ι → ZMod 2)} {tag : ι → C}

/-- Keep the cell of one nonzero entry. Minimality forces it to contain
all the other nonzero entries as well. -/
theorem Elementary.one_cell {x : ι → ZMod 2} (hx : Elementary U x)
    (h : ∀ T : Set C, ∀ y ∈ U, (tag ⁻¹' T).indicator y ∈ U) :
    ∃ c, support x ⊆ tag ⁻¹' {c} := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hx.2.1
  let S := tag ⁻¹' {tag i}
  have hne : S.indicator x ≠ 0 := by
    intro he
    exact hi ((Set.indicator_of_mem (show i ∈ S from rfl) x).symm.trans (congrFun he i))
  have hs : support (S.indicator x) = S ∩ support x := by
    ext j
    by_cases hj : j ∈ S
    · simp [Function.mem_support, hj]
    · simp [Function.mem_support, hj]
  have hsub := hx.2.2 _ (h {tag i} x hx.1) hne (hs.le.trans Set.inter_subset_right)
  exact ⟨tag i, hsub.trans (hs.le.trans Set.inter_subset_left)⟩

variable [Fintype V]

theorem sum_eq_support_card (x : V → ZMod 2) :
    ∑ v, x v = (Nat.card (support x) : ZMod 2) := by
  classical
  have he : (∑ v, x v) = ∑ v : support x, x v := by
    rw [Finset.sum_set_coe (f := x)]
    apply (Finset.sum_subset (Finset.subset_univ _) _).symm
    intro v _ hv
    exact by_contra fun hn ↦ hv (Set.mem_toFinset.mpr hn)
  have h1 (v : support x) : x v = 1 :=
    (by decide : ∀ a : ZMod 2, a ≠ 0 → a = 1) _ v.property
  rw [he, Nat.card_eq_fintype_card]
  simp [h1]

theorem support_le_two {x : V → ZMod 2} (he : ∑ v, x v = 0)
    (hb : Nat.card (support x) ≤ 3) : Nat.card (support x) ≤ 2 := by
  rw [sum_eq_support_card] at he
  by_contra hn
  rw [show Nat.card (support x) = 3 by omega] at he
  exact (by decide : ((3 : ℕ) : ZMod 2) ≠ 0) he

variable {f : (ι → ZMod 2) →ₗ[ZMod 2] (V → ZMod 2)}

theorem Cells.mapping (h : Cells U tag f) : Mapping U f := by
  refine ⟨h.2.1, ?_⟩
  intro x hx
  obtain ⟨c, hc⟩ := hx.one_cell h.1
  obtain ⟨W, hw, hsub⟩ := h.2.2 c
  apply support_le_two (h.2.1 _ hx.1)
  let e : support (f x) → W := Set.inclusion (hsub x hx.1 hc)
  exact (Nat.card_le_card_of_injective e (Set.inclusion_injective _)).trans hw

end GroupOptimization.DeltaModularIP.Shared.Pair

/-! # Balancing marked labels by whole cells

Stop as soon as a third of
the marks are covered. The final cell adds at most another third.
-/

set_option autoImplicit false

namespace GroupOptimization.DeltaModularIP.Shared.Pair

variable {ι C : Type} {tag : ι → C} {Q : Set ι} {b : ℕ}

/-- Among a finite collection of cells containing at least a third of
the marks, some subcollection covers between one and two thirds. -/
theorem Marked.select (h : Marked tag Q b) (hb : 3 * b ≤ Q.ncard)
    (S : Set C) (hs : S.Finite) (hn : Q.ncard ≤ 3 * (Q ∩ tag ⁻¹' S).ncard) :
    ∃ T ⊆ S, Q.ncard ≤ 3 * (Q ∩ tag ⁻¹' T).ncard ∧
      3 * (Q ∩ tag ⁻¹' T).ncard ≤ 2 * Q.ncard := by
  induction S, hs using Set.Finite.induction_on with
  | empty => exact ⟨∅,Set.Subset.rfl,hn,by simp⟩
  | @insert c S _ _ ih =>
    by_cases he : Q.ncard ≤ 3 * (Q ∩ tag ⁻¹' S).ncard
    · obtain ⟨T,ht,lo,hi⟩ := ih he
      exact ⟨T,ht.trans (Set.subset_insert ..),lo,hi⟩
    refine ⟨insert c S,Set.Subset.rfl,hn,?_⟩
    have hc := h c
    rw [Nat.card_coe_set_eq] at hc
    rw [Set.insert_eq,Set.preimage_union,Set.inter_union_distrib_left]
    have := Set.ncard_union_le (Q ∩ tag ⁻¹' {c}) (Q ∩ tag ⁻¹' S)
    omega

theorem balance :
    open Function Binary in
    ∀ {ι C : Type} [Fintype ι] [Fintype C] (tag : ι → C) (Q : Set ι) (b : ℕ),
      Marked tag Q b → 3 * b ≤ Nat.card Q →
      ∃ T : Set C, Nat.card Q ≤ 3 * Nat.card ↥(Q ∩ tag ⁻¹' T) ∧
        Nat.card Q ≤ 3 * Nat.card ↥(Q ∩ (tag ⁻¹' T)ᶜ) := by
  intro ι C _ _ tag Q b h hb
  simp only [Nat.card_coe_set_eq] at hb ⊢
  obtain ⟨T,_,lo,hi⟩ := h.select hb Set.univ Set.finite_univ (by simp; omega)
  refine ⟨T,lo,?_⟩
  have total := Set.ncard_inter_add_ncard_sdiff_eq_ncard Q (tag ⁻¹' T)
  rw [Set.sdiff_eq] at total
  omega

end GroupOptimization.DeltaModularIP.Shared.Pair

/-! # The small-cell model under taking coordinate minors -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Pair

open Finset Matrix Module Binary Function
open scoped Classical

/-- The private domains are independent across cells. The public map on any
one cell takes values in the even subsets of at most three vertices. -/
def SmallCells {ι : Type} (J : Submodule (ZMod 2) (ι → ZMod 2)) (d : ℕ) : Prop :=
  ∃ (C V : Type) (_ : Fintype C) (_ : Fintype V) (tag : ι → C)
    (A : Submodule (ZMod 2) (ι → ZMod 2))
    (f : (ι → ZMod 2) →ₗ[ZMod 2] (V → ZMod 2)),
    J = A ⊓ LinearMap.ker f ∧ Cells A tag f ∧
    ∀ c, Nat.card ↥(tag ⁻¹' {c}) ≤ d

end GroupOptimization.DeltaModularIP.Shared.Pair

end

/-! # Eliminating a public pair

Subtracting a multiple of a public pair clears one of its coordinates.
On a cell that uses this coordinate, at most one new vertex appears
while the eliminated vertex disappears. Other cells are unchanged.
-/

noncomputable section
namespace GroupOptimization.DeltaModularIP.Shared.Pair.CellMinor

open Binary Function Finset
open scoped Classical

variable {ι V C : Type} {A : Submodule (ZMod 2) (ι → ZMod 2)} {tag : ι → C}
    {f : (ι → ZMod 2) →ₗ[ZMod 2] (V → ZMod 2)}
    {x : ι → ZMod 2} {u : V} {S : Set ι}

def merge (f : (ι → ZMod 2) →ₗ[ZMod 2] (V → ZMod 2)) (x : ι → ZMod 2) (u : V) :=
  f - ((LinearMap.proj u).comp f).smulRight (f x)

theorem merge_apply (y : ι → ZMod 2) : merge f x u y = f y - f y u • f x := rfl

theorem merge_zero (hu : f x u ≠ 0) (y : ι → ZMod 2) : merge f x u y u = 0 := by
  have one : f x u = 1 := (by decide : ∀ a : ZMod 2, a ≠ 0 → a = 1) _ hu
  simp [merge_apply,one]

/-- If x vanishes on the retained labels, the extra kernel words
are corrected by x without changing their retained coordinates. -/
theorem project_merge (hx : x ∈ A) (hs : restrictCoords (ZMod 2) S x = 0) (u : V) :
    project (A ⊓ LinearMap.ker (merge f x u)) S = project (A ⊓ LinearMap.ker f) S := by
  ext v
  constructor
  · rintro ⟨y,⟨hy,h⟩,rfl⟩
    refine mem_project.mpr ⟨y - f y u • x,⟨A.sub_mem hy (A.smul_mem _ hx),?_⟩,?_⟩
    · apply LinearMap.mem_ker.mpr
      rw [map_sub,map_smul]
      exact LinearMap.mem_ker.mp h
    rw [map_sub,map_smul,hs,smul_zero,sub_zero]
  rintro ⟨y,⟨hy,h⟩,rfl⟩
  refine mem_project.mpr ⟨y,⟨hy,LinearMap.mem_ker.mpr ?_⟩,rfl⟩
  simp [merge_apply,LinearMap.mem_ker.mp h]

variable [Fintype V]

theorem cells_merge (h : Cells A tag f) (hx : x ∈ A) (hu : f x u ≠ 0)
    (pair : Nat.card (support (f x)) ≤ 2) : Cells A tag (merge f x u) := by
  refine ⟨h.1,?_,?_⟩
  · intro y hy
    simp only [merge_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,sum_sub_distrib,
      ← mul_sum,h.2.1 y hy,h.2.1 x hx,mul_zero,sub_zero]
  intro c
  obtain ⟨W,hw,sub⟩ := h.2.2 c
  by_cases hw' : u ∈ W
  · refine ⟨(W ∪ support (f x)) \ {u},?_,?_⟩
    · change ((W ∪ support (f x)) \ {u}).ncard ≤ 3
      change W.ncard ≤ 3 at hw
      change (support (f x)).ncard ≤ 2 at pair
      rw [Set.ncard_sdiff_singleton_of_mem (Or.inl hw')]
      have inter : 0 < (W ∩ support (f x)).ncard :=
        (Set.ncard_pos (Set.toFinite _)).mpr ⟨u,hw',hu⟩
      have := Set.ncard_union_add_ncard_inter W (support (f x))
      omega
    intro y hy hc v hv
    refine ⟨?_,fun eq ↦ hv ((show v = u from eq).symm ▸ merge_zero hu y)⟩
    by_contra hn
    have a : f y v = 0 := by_contra fun hne ↦ hn (Or.inl (sub y hy hc hne))
    have b : f x v = 0 := by_contra fun hne ↦ hn (Or.inr hne)
    exact hv (by simp [merge_apply,a,b])
  refine ⟨W,hw,fun y hy hc ↦ ?_⟩
  have zero : f y u = 0 := by_contra fun hn ↦ hw' (sub y hy hc hn)
  simpa only [merge_apply,zero,zero_smul,sub_zero] using sub y hy hc

end GroupOptimization.DeltaModularIP.Shared.Pair.CellMinor

end

/-! # Clearing the public image of discarded private words

Split a word vanishing on the retained labels into its cell pieces.
A nonzero public reading is already nonzero on one of these pieces.
Its even parity and the three-vertex bound allow one pair elimination.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Pair.CellMinor

open Function Binary Finset
open scoped Classical

variable {ι V C : Type} [Fintype C] [Fintype V]
    {A : Submodule (ZMod 2) (ι → ZMod 2)} {tag : ι → C}
    {f : (ι → ZMod 2) →ₗ[ZMod 2] (V → ZMod 2)} {S : Set ι}

private theorem find_pair (h : Cells A tag f) {x : ι → ZMod 2} (hx : x ∈ A)
    (hs : restrictCoords (ZMod 2) S x = 0) (hne : f x ≠ 0) :
    ∃ y ∈ A, restrictCoords (ZMod 2) S y = 0 ∧
      Nat.card (support (f y)) ≤ 2 ∧ ∃ u, f y u ≠ 0 := by
  let part := fun c : C ↦ (tag ⁻¹' {c}).indicator x
  have add : ∑ c, part c = x := by
    funext i
    simp only [Finset.sum_apply]
    rw [sum_eq_single (tag i)]
    · exact Set.indicator_of_mem (show i ∈ tag ⁻¹' {tag i} from rfl) x
    · exact fun c _ hn ↦ Set.indicator_of_notMem (fun hi ↦ hn (Eq.symm hi)) _
    simp
  have some : ∃ c, f (part c) ≠ 0 := by
    by_contra! all
    apply hne
    rw [← add,map_sum]
    exact sum_eq_zero fun i _ ↦ all i
  obtain ⟨c,hc⟩ := some
  have hy := h.1 {c} x hx
  refine ⟨part c,hy,?_,support_le_two (h.2.1 _ hy) ?_,Function.ne_iff.mp hc⟩
  · funext i
    have zero : x i = 0 := congrFun hs i
    simp [part,Set.indicator,zero]
  obtain ⟨W,hw,sub⟩ := h.2.2 c
  apply le_trans _ hw
  refine Set.ncard_le_ncard ?_
  apply sub _ hy
  intro i hi
  exact by_contra fun hn ↦ hi (Set.indicator_of_notMem hn _)

/-- Eliminate pairs until the public map factors through the retained
coordinates on the private domain. The projected kernel is unchanged. -/
theorem clear (h : Cells A tag f) (S : Set ι) :
    ∃ g : (ι → ZMod 2) →ₗ[ZMod 2] (V → ZMod 2), Cells A tag g ∧
      (∀ x ∈ A, restrictCoords (ZMod 2) S x = 0 → g x = 0) ∧
      project (A ⊓ LinearMap.ker g) S = project (A ⊓ LinearMap.ker f) S := by
  suffices aux : ∀ T : Finset V, (∀ v ∉ T, ∀ x, f x v = 0) →
      ∃ g : (ι → ZMod 2) →ₗ[ZMod 2] (V → ZMod 2), Cells A tag g ∧
        (∀ x ∈ A, restrictCoords (ZMod 2) S x = 0 → g x = 0) ∧
        project (A ⊓ LinearMap.ker g) S = project (A ⊓ LinearMap.ker f) S from
    aux univ (by simp)
  intro T
  induction T using Finset.strongInductionOn generalizing f with
  | _ T ih =>
    intro hz
    by_cases done : ∀ x ∈ A, restrictCoords (ZMod 2) S x = 0 → f x = 0
    · exact ⟨f,h,done,rfl⟩
    push Not at done
    obtain ⟨x,hx,hs,hn⟩ := done
    obtain ⟨y,hy,he,pair,u,hu⟩ := find_pair h hx hs hn
    have mem : u ∈ T := by_contra fun hm ↦ hu (hz u hm y)
    have zero : ∀ v ∉ T.erase u, ∀ w, merge f y u w v = 0 := by
      intro v hv w
      by_cases eq : v = u
      · exact eq.symm ▸ merge_zero hu w
      have out : v ∉ T := fun hin ↦ hv (mem_erase.mpr ⟨eq,hin⟩)
      simp [merge_apply,hz v out]
    obtain ⟨g,hg,kill,eq⟩ := ih _ (erase_ssubset mem) (cells_merge h hy hu pair) zero
    exact ⟨g,hg,kill,eq.trans (project_merge hy he u)⟩

end GroupOptimization.DeltaModularIP.Shared.Pair.CellMinor

/-! # Descending a public map through coordinate projection

Once discarded private words have zero public image, any linear lift
of the projected domain gives the same readings. For the cell bound
we may therefore use a lift supported on the requested cell.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Pair.CellMinor

open Function Binary
open scoped Classical

variable {ι V C : Type} {A : Submodule (ZMod 2) (ι → ZMod 2)} {tag : ι → C}
    {f : (ι → ZMod 2) →ₗ[ZMod 2] (V → ZMod 2)} {S : Set ι}
    {g : (S → ZMod 2) →ₗ[ZMod 2] (V → ZMod 2)}

theorem factor (kill : ∀ x ∈ A, restrictCoords (ZMod 2) S x = 0 → f x = 0) :
    ∃ g : (S → ZMod 2) →ₗ[ZMod 2] (V → ZMod 2),
      ∀ x ∈ A, g (restrictCoords (ZMod 2) S x) = f x := by
  let r := (restrictCoords (ZMod 2) S).comp A.subtype
  obtain ⟨p,hp⟩ := r.rangeRestrict.exists_rightInverse_of_surjective r.range_rangeRestrict
  obtain ⟨q,hq⟩ := p.exists_extend
  refine ⟨f.comp (A.subtype.comp q),?_⟩
  intro x hx
  let a : A := ⟨x,hx⟩
  have right : r (q (r a)) = r a := by
    have eq : q (r a) = p (r.rangeRestrict a) := DFunLike.congr_fun hq (r.rangeRestrict a)
    rw [eq]
    exact congrArg Subtype.val (DFunLike.congr_fun hp (r.rangeRestrict a))
  have hz := kill ((q (r a)).val - x) (A.sub_mem (q (r a)).property hx)
    (by rw [map_sub]; exact sub_eq_zero.mpr right)
  rw [map_sub] at hz
  exact sub_eq_zero.mp hz

theorem factor_project (he : ∀ x ∈ A, g (restrictCoords (ZMod 2) S x) = f x) :
    project (A ⊓ LinearMap.ker f) S = project A S ⊓ LinearMap.ker g := by
  ext y
  constructor
  · rintro ⟨x,⟨hx,hk⟩,rfl⟩
    exact ⟨mem_project.mpr ⟨x,hx,rfl⟩,LinearMap.mem_ker.mpr
      ((he x hx).trans (LinearMap.mem_ker.mp hk))⟩
  rintro ⟨⟨x,hx,rfl⟩,hk⟩
  exact mem_project.mpr ⟨x,⟨hx,LinearMap.mem_ker.mpr
    ((he x hx).symm.trans (LinearMap.mem_ker.mp hk))⟩,rfl⟩

private theorem restrict_indicator (tag : ι → C) (T : Set C) (S : Set ι) (x : ι → ZMod 2) :
    restrictCoords (ZMod 2) S ((tag ⁻¹' T).indicator x) =
      ((tag ∘ Subtype.val) ⁻¹' T).indicator (restrictCoords (ZMod 2) S x) := by
  funext i
  exact (Set.indicator_comp_right (s := tag ⁻¹' T) (g := x) (Subtype.val : S → ι)).symm

theorem cells_factor [Fintype V] (h : Cells A tag f)
    (he : ∀ x ∈ A, g (restrictCoords (ZMod 2) S x) = f x) :
    Cells (project A S) (tag ∘ Subtype.val) g := by
  refine ⟨?_,?_,?_⟩
  · rintro T _ ⟨x,hx,rfl⟩
    exact mem_project.mpr ⟨_,h.1 T x hx,restrict_indicator tag T S x⟩
  · rintro _ ⟨x,hx,rfl⟩
    rw [he x hx]
    exact h.2.1 x hx
  intro c
  obtain ⟨W,hw,sub⟩ := h.2.2 c
  refine ⟨W,hw,?_⟩
  rintro _ ⟨x,hx,rfl⟩ hs
  have proj : restrictCoords (ZMod 2) S ((tag ⁻¹' {c}).indicator x) =
      restrictCoords (ZMod 2) S x := by
    rw [restrict_indicator]
    funext i
    by_cases hi : i ∈ (tag ∘ Subtype.val) ⁻¹' ({c} : Set C)
    · exact Set.indicator_of_mem hi _
    exact (Set.indicator_of_notMem hi _).trans (by_contra fun hn ↦ hi (hs (Ne.symm hn)))
  rw [← proj,he _ (h.1 {c} x hx)]
  exact sub _ (h.1 {c} x hx) fun _ hi ↦ by_contra fun hn ↦ hi (Set.indicator_of_notMem hn _)

end GroupOptimization.DeltaModularIP.Shared.Pair.CellMinor

/-! # Small cells survive arbitrary coordinate minors

A section first pins the omitted coordinates inside the private domain.
For projection, eliminate the public pairs obtained from omitted labels
and descend the resulting map. No retained cell acquires new labels.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Pair

open Function Binary CellMinor

variable {ι : Type} {J : Submodule (ZMod 2) (ι → ZMod 2)} {d : ℕ}

theorem SmallCells.onSet (h : SmallCells J d) (S : Set ι) :
    SmallCells (Pair.onSet J S) d := by
  obtain ⟨C,V,hC,hV,tag,A,f,rfl,hf,card⟩ := h
  refine ⟨C,V,hC,hV,tag,Pair.onSet A S,f,?_,?_,card⟩
  · rw [Pair.onSet,Pair.onSet,inf_right_comm]
  refine ⟨?_,fun x hx ↦ hf.2.1 x (mem_onSet.mp hx).1,?_⟩
  · intro T x hx
    obtain ⟨ha,hs⟩ := mem_onSet.mp hx
    refine mem_onSet.mpr ⟨hf.1 T x ha,fun i hi ↦ hs ?_⟩
    by_cases mem : i ∈ tag ⁻¹' T
    · exact fun hz ↦ hi ((Set.indicator_of_mem mem x).trans hz)
    exact (hi (Set.indicator_of_notMem mem x)).elim
  intro c
  obtain ⟨W,hw,sub⟩ := hf.2.2 c
  exact ⟨W,hw,fun x hx ↦ sub x (mem_onSet.mp hx).1⟩

theorem SmallCells.project [Finite ι] (h : SmallCells J d) (S : Set ι) :
    SmallCells (Binary.project J S) d := by
  obtain ⟨C,V,hC,hV,tag,A,f,rfl,hf,card⟩ := h
  obtain ⟨g,hg,kill,eq⟩ := CellMinor.clear hf S
  obtain ⟨p,hp⟩ := factor kill
  refine ⟨C,V,hC,hV,tag ∘ Subtype.val,Binary.project A S,p,
    eq.symm.trans (factor_project hp),cells_factor hg hp,?_⟩
  intro c
  let e : ↥((tag ∘ (Subtype.val : S → ι)) ⁻¹' {c}) → ↥(tag ⁻¹' {c}) :=
    fun i ↦ ⟨i.val.val,i.property⟩
  exact (Nat.card_le_card_of_injective e
    (fun _ _ h ↦ Subtype.ext (Subtype.ext
      (congrArg (Subtype.val : ↥(tag ⁻¹' {c}) → ι) h)))).trans (card c)

theorem SmallCells.sectionSpace [Finite ι] (h : SmallCells J d) (S : Set ι) :
    SmallCells (Binary.sectionSpace J S) d :=
  (h.onSet S).project S

theorem cellMinor :
    open Finset Matrix Module in
    open scoped Classical in
    ∀ {ι κ : Type} [Fintype ι] (J : Submodule (ZMod 2) (ι → ZMod 2))
      (Y : Submodule (ZMod 2) (κ → ZMod 2)) (d : ℕ),
      SmallCells J d → Minor J Y → SmallCells Y d := by
  intro ι κ _ J Y d h minor
  suffices Finite κ ∧ SmallCells Y d from this.2
  induction minor with
  | refl => exact ⟨inferInstance,h⟩
  | project _ S ih =>
    obtain ⟨_,hs⟩ := ih
    exact ⟨inferInstance,hs.project S⟩
  | sectionSpace _ S ih =>
    obtain ⟨_,hs⟩ := ih
    exact ⟨inferInstance,hs.sectionSpace S⟩

end GroupOptimization.DeltaModularIP.Shared.Pair

/-! # Graphic realization of small cells -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Pair

open Finset Matrix Module Binary Function
open scoped Classical

/-- An unsigned incidence column over the binary field. A single one
means that the other endpoint is a common ground vertex. -/
def EdgeMap {ι V : Type} (M : (ι → ZMod 2) →ₗ[ZMod 2] (V → ZMod 2)) : Prop :=
  ∀ i : ι, Nat.card (support (M (Pi.single i 1))) ≤ 2

end GroupOptimization.DeltaModularIP.Shared.Pair

end

/-! # A supported even space loses at least one dimension

Omitting one public vertex retains an injective reading: if all other
entries vanish then the total sum recovers the omitted entry.
-/

set_option autoImplicit false

namespace GroupOptimization.DeltaModularIP.Shared.Pair

open Binary Module

variable {V : Type} [Fintype V] {L : Submodule (ZMod 2) (V → ZMod 2)} {S : Set V}

theorem Supported.finrank_even_le (hs : Supported L S) (he : ∀ x ∈ L, ∑ v, x v = 0) :
    finrank (ZMod 2) L ≤ Nat.card S - 1 := by
  classical
  rcases S.eq_empty_or_nonempty with h | ⟨v,hv⟩
  · have hbot : L = ⊥ := by
      apply eq_bot_iff.mpr
      intro x hx
      change x = 0
      funext i
      exact by_contra fun hi ↦ (show i ∉ S by simp [h]) (hs x hx hi)
    rw [hbot,finrank_bot]
    exact Nat.zero_le _
  let T := S \ {v}
  let f := restrictCoords (ZMod 2) T
  have hker : L ⊓ LinearMap.ker f = ⊥ := by
    apply eq_bot_iff.mpr
    intro x hx
    have hx0 := LinearMap.mem_ker.mp hx.2
    have hz (w) (hw : w ≠ v) : x w = 0 := by
      by_contra hn
      exact hn (congrFun hx0 ⟨w,hs x hx.1 hn,hw⟩)
    change x = 0
    funext w
    by_cases hw : w = v
    · subst w
      exact (Fintype.sum_eq_single v hz).symm.trans (he x hx.1)
    exact hz w hw
  have hr := finrank_map_add_finrank_inf_ker L f
  rw [hker,finrank_bot,add_zero] at hr
  rw [← hr,Nat.card_coe_set_eq,← Set.ncard_sdiff_singleton_of_mem hv,← Nat.card_coe_set_eq,
    Nat.card_eq_fintype_card]
  simpa only [finrank_pi] using (L.map f).finrank_le

end GroupOptimization.DeltaModularIP.Shared.Pair

/-! # A single cell has cut order at most two

Projection onto a whole cell factors through the local domain. Its
kernel under the public map gives precisely the supported section.
This bounds the order by the dimension of the cell's public readings.
-/

set_option autoImplicit false

namespace GroupOptimization.DeltaModularIP.Shared.Pair

open Binary Module

variable {ι V C : Type} [Fintype ι] [Fintype V]
variable {A : Submodule (ZMod 2) (ι → ZMod 2)}
variable {f : (ι → ZMod 2) →ₗ[ZMod 2] (V → ZMod 2)} {tag : ι → C}

omit [Fintype V] in
theorem cutOrder_le_finrank_readings {S : Set ι}
    (h : ∀ x ∈ A, S.indicator x ∈ A) :
    cutOrder (A ⊓ LinearMap.ker f) S ≤ finrank (ZMod 2) ((onSet A S).map f) := by
  classical
  have hp : project (A ⊓ LinearMap.ker f) S ≤ project (onSet A S) S := by
    rintro _ ⟨x,hx,rfl⟩
    refine mem_project.mpr ⟨S.indicator x,mem_onSet.mpr
      ⟨h x hx.1,Set.support_indicator_subset⟩,?_⟩
    exact funext fun i ↦ Set.indicator_of_mem i.property x
  have he : finrank (ZMod 2) (sectionSpace (A ⊓ LinearMap.ker f) S) =
      finrank (ZMod 2) ↥(onSet A S ⊓ LinearMap.ker f) := by
    rw [finrank_sectionSpace_eq_finrank_inf_ker,onSet,inf_right_comm]
  have hcut := cutOrder_add_finrank_sectionSpace (A ⊓ LinearMap.ker f) S
  rw [he] at hcut
  have := (Submodule.finrank_mono hp).trans (finrank_project_le (onSet A S) S)
  have := finrank_map_add_finrank_inf_ker (onSet A S) f
  omega

theorem Cells.cutOrder_le (h : Cells A tag f) (c : C) :
    cutOrder (A ⊓ LinearMap.ker f) (tag ⁻¹' {c}) ≤ 2 := by
  obtain ⟨W,hw,hf⟩ := h.2.2 c
  have hs : Supported ((onSet A (tag ⁻¹' {c})).map f) W := by
    rintro _ ⟨x,hx,rfl⟩
    exact hf x (mem_onSet.mp hx).1 (mem_onSet.mp hx).2
  refine (cutOrder_le_finrank_readings (h.1 {c})).trans ((hs.finrank_even_le ?_).trans
    (by omega))
  rintro _ ⟨x,hx,rfl⟩
  exact h.2.1 _ (mem_onSet.mp hx).1

end GroupOptimization.DeltaModularIP.Shared.Pair

/-! # Local edges on cell projections

Internal four-connectivity and the size of the complement force each
cell projection to have codimension at most one. Zero extension recovers
the cell's contribution to the original map.
-/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Pair.CellGraph

open Binary Function Module
open scoped Classical

variable {ι V C : Type}

private def pad (S : Set ι) : (S → ZMod 2) →ₗ[ZMod 2] (ι → ZMod 2) where
  toFun x i := if h : i ∈ S then x ⟨i,h⟩ else 0
  map_add' x y := by funext i; by_cases h : i ∈ S <;> simp [h]
  map_smul' a x := by funext i; by_cases h : i ∈ S <;> simp [h]

private theorem restore (S : Set ι) (x : ι → ZMod 2) :
    pad S (restrictCoords (ZMod 2) S x) = S.indicator x := by
  funext i
  by_cases h : i ∈ S <;> simp [pad,h]

variable [Fintype ι] [Fintype V] {A : Submodule (ZMod 2) (ι → ZMod 2)}
    {tag : ι → C} {f : (ι → ZMod 2) →ₗ[ZMod 2] (V → ZMod 2)}

private theorem codim {J : Submodule (ZMod 2) (ι → ZMod 2)}
    (h : InternalFour J) (le : J ≤ A) (big : 6 ≤ Fintype.card ι)
    (S : Set ι) (size : Nat.card S ≤ 3) :
    Fintype.card S ≤ finrank (ZMod 2) (project A S) + 1 := by
  have low := (h.2 S).1
  have high := (cutOrder_le_finrank_project J S).trans
    (Submodule.finrank_mono (project_mono le S))
  have total := Set.ncard_add_ncard_compl S
  rw [← Nat.card_coe_set_eq,← Nat.card_coe_set_eq,Nat.card_eq_fintype_card (α := ι)] at total
  rw [← Nat.card_eq_fintype_card]
  omega

theorem onCell (localEdges : (
    open Finset Matrix in
    ∀ {ι V : Type} [Fintype ι] [Fintype V] (A : Submodule (ZMod 2) (ι → ZMod 2))
      (f : (ι → ZMod 2) →ₗ[ZMod 2] (V → ZMod 2)) (W : Set V),
      Fintype.card ι ≤ 3 → Fintype.card ι ≤ finrank (ZMod 2) A + 1 →
      Nat.card W ≤ 3 → (∀ x ∈ A, ∑ v, f x v = 0) → (∀ x ∈ A, support (f x) ⊆ W) →
      ∃ (r : (ι → ZMod 2) →ₗ[ZMod 2] (ZMod 2))
        (g : (ι → ZMod 2) →ₗ[ZMod 2] (V → ZMod 2)),
        A = LinearMap.ker r ∧ (∀ x ∈ A, g x = f x) ∧
        ∀ i : ι, Nat.card (support (g (Pi.single i 1))) +
          (if r (Pi.single i 1) = 0 then 0 else 1) ≤ 2)) (cells : Cells A tag f)
    (h : InternalFour (A ⊓ LinearMap.ker f)) (big : 6 ≤ Fintype.card ι)
    (c : C) (size : Nat.card ↥(tag ⁻¹' {c}) ≤ 3) :
    ∃ (r : (ι → ZMod 2) →ₗ[ZMod 2] (ZMod 2))
      (g : (ι → ZMod 2) →ₗ[ZMod 2] (V → ZMod 2)),
      (∀ x, r x = 0 ↔ (tag ⁻¹' {c}).indicator x ∈ A) ∧
      (∀ x ∈ A, g x = f ((tag ⁻¹' {c}).indicator x)) ∧
      (∀ i, tag i ≠ c → r (Pi.single i 1) = 0 ∧ g (Pi.single i 1) = 0) ∧
      ∀ i, tag i = c → Nat.card (support (g (Pi.single i 1))) +
        (if r (Pi.single i 1) = 0 then 0 else 1) ≤ 2 := by
  let S : Set ι := tag ⁻¹' {c}
  let q := restrictCoords (ZMod 2) S
  have inside (y) (hy : y ∈ project A S) : pad S y ∈ A ∧ support (pad S y) ⊆ S := by
    obtain ⟨x,hx,rfl⟩ := mem_project.mp hy
    rw [restore]
    exact ⟨cells.1 {c} _ hx,Set.support_indicator_subset⟩
  obtain ⟨W,hw,cover⟩ := cells.2.2 c
  have num : Fintype.card S ≤ 3 := by rw [← Nat.card_eq_fintype_card]; exact size
  obtain ⟨r,g,ker,read,edge⟩ := localEdges (project A S) (f.comp (pad S)) W num
    (codim h inf_le_left big S size) hw
    (fun y hy ↦ cells.2.1 _ (inside y hy).1)
    (fun y hy ↦ cover _ (inside y hy).1 (inside y hy).2)
  refine ⟨r.comp q,g.comp q,?_,?_,?_,?_⟩
  · intro x
    change r (q x) = 0 ↔ S.indicator x ∈ A
    rw [← LinearMap.mem_ker,← ker,← restore]
    refine ⟨fun hx ↦ (inside _ hx).1,fun hx ↦ mem_project.mpr ⟨_,hx,?_⟩⟩
    funext j
    simp [q,pad,j.property]
  · intro x hx
    change g (q x) = f (S.indicator x)
    rw [read _ (mem_project.mpr ⟨x,hx,rfl⟩),LinearMap.comp_apply]
    exact congrArg f (restore S x)
  · intro i hi
    have zero : q (Pi.single i 1) = 0 := by
      funext j
      have ne : j.val ≠ i := fun he ↦ hi (he ▸ (show tag j.val = c from j.property))
      simp [q,ne]
    simp [zero]
  intro i hi
  let _ : DecidableEq S := fun a b ↦ Classical.propDecidable (a = b)
  let j : S := ⟨i,hi⟩
  have one : q (Pi.single i 1) = Pi.single j 1 := by
    funext t
    simp [q,Pi.single_apply,Subtype.ext_iff,j]
  simp only [LinearMap.comp_apply,one]
  exact edge j

end GroupOptimization.DeltaModularIP.Shared.Pair.CellGraph

end

/-! # Incidence columns for a cell with one private test

Pick one column detected by the test. Differences from it lie in the
domain. Their public readings are zero or pairs, and at most two of
the pairs are nonempty. A common endpoint makes each difference into
a singleton when added to that endpoint.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Pair

open Binary Function Module
open scoped Classical

variable {ι V : Type} [Fintype ι] [Fintype V]

private theorem one_test (A : Submodule (ZMod 2) (ι → ZMod 2))
    (dim : Fintype.card ι ≤ finrank (ZMod 2) A + 1) :
    ∃ r : (ι → ZMod 2) →ₗ[ZMod 2] ZMod 2, A = LinearMap.ker r := by
  by_cases trivial : dual A = ⊥
  · refine ⟨0,?_⟩
    rw [← dual_dual A,trivial]
    ext x
    simp [mem_dual]
  obtain ⟨z,hz,ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot trivial
  have basis : Submodule.span (ZMod 2) {z} = dual A := by
    have le := Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hz)
    apply Submodule.eq_of_le_of_finrank_le le
    rw [finrank_span_singleton ne,finrank_dual]
    omega
  refine ⟨dotProductBilin (ZMod 2) (ZMod 2) z,?_⟩
  rw [← dual_dual A]
  ext x
  rw [mem_dual,LinearMap.mem_ker]
  change _ ↔ z ⬝ᵥ x = 0
  refine ⟨fun h ↦ h _ hz, fun hx y hy ↦ ?_⟩
  rw [← basis] at hy
  obtain ⟨a,rfl⟩ := Submodule.mem_span_singleton.mp hy
  rw [smul_dotProduct,hx,smul_zero]

private theorem pair_size {x : V → ZMod 2} {W : Set V} (small : Nat.card W ≤ 3)
    (even : ∑ v, x v = 0) (inside : support x ⊆ W) (ne : x ≠ 0) :
    (support x).ncard = 2 := by
  have bound := Set.ncard_le_ncard inside
  rw [← Nat.card_coe_set_eq] at bound ⊢
  have le := support_le_two even (bound.trans small)
  have pos : 0 < Nat.card (support x) := by
    obtain ⟨v,hv⟩ := Function.ne_iff.mp ne
    rw [Nat.card_coe_set_eq]
    exact (Set.ncard_pos (support x).toFinite).mpr ⟨v,hv⟩
  rw [sum_eq_support_card] at even
  by_contra bad
  rw [show Nat.card (support x) = 1 by omega] at even
  simp at even

private theorem common_vertex {W : Set V} (small : Nat.card W ≤ 3)
    (size : Fintype.card ι ≤ 3) (i : ι) (P : ι → Prop) (S : ι → Set V)
    (active : ∃ a, P a) (facts : ∀ a, P a → a ≠ i ∧ S a ⊆ W ∧ (S a).ncard = 2) :
    ∃ v, ∀ a, P a → v ∈ S a := by
  obtain ⟨a,pa⟩ := active
  obtain ⟨ai,sa,ca⟩ := facts a pa
  by_cases other : ∃ b, P b ∧ b ≠ a
  · obtain ⟨b,pb,ba⟩ := other
    obtain ⟨bi,sb,cb⟩ := facts b pb
    have bound := Set.ncard_le_ncard (Set.union_subset sa sb)
    rw [Nat.card_coe_set_eq] at small
    have sum := Set.ncard_union_add_ncard_inter (S a) (S b)
    have pos : 0 < (S a ∩ S b).ncard := by omega
    obtain ⟨v,va,vb⟩ := (Set.ncard_pos (S a ∩ S b).toFinite).mp pos
    refine ⟨v,fun c pc ↦ ?_⟩
    by_cases ca' : c = a
    · exact ca'.symm ▸ va
    by_cases cb' : c = b
    · exact cb'.symm ▸ vb
    have ci := (facts c pc).1
    have impossible := (Finset.card_le_univ ({c,b,a,i} : Finset ι)).trans size
    simp [ca',cb',ci,ba,bi,ai] at impossible
  obtain ⟨v,hv⟩ := (Set.ncard_pos (S a).toFinite).mp (by omega)
  exact ⟨v,fun b pb ↦ (show b = a from Classical.byContradiction fun ne ↦
    other ⟨b,pb,ne⟩).symm ▸ hv⟩

private theorem cancel_endpoint {x : V → ZMod 2} {v : V}
    (weight : (support x).ncard = 2) (hit : v ∈ support x) :
    Nat.card (support (x + Pi.single v 1)) ≤ 1 := by
  have one : x v = 1 := (by decide : ∀ a : ZMod 2, a ≠ 0 → a = 1) _ hit
  have sub : support (x + Pi.single v 1) ⊆ support x \ {v} := by
    intro u hu
    by_cases eq : u = v
    · subst u
      exact (hu (by simp [one]; decide)).elim
    exact ⟨by simpa [mem_support,eq] using hu,eq⟩
  rw [Nat.card_coe_set_eq]
  exact (Set.ncard_le_ncard sub).trans (by rw [Set.ncard_sdiff_singleton_of_mem hit,weight])

private theorem shift {W : Set V} (small : Nat.card W ≤ 3) (size : Fintype.card ι ≤ 3)
    (i : ι) (active : ι → Prop) (x : ι → V → ZMod 2) (base : x i = 0)
    (read : ∀ j, active j → (∑ v, x j v) = 0 ∧ support (x j) ⊆ W) :
    ∃ p : V → ZMod 2, ∀ j, active j → Nat.card (support (x j + p)) ≤ 1 := by
  let P := fun j ↦ active j ∧ x j ≠ 0
  by_cases any : ∃ j, P j
  · have facts (j) (hj : P j) : j ≠ i ∧ support (x j) ⊆ W ∧ (support (x j)).ncard = 2 := by
      obtain ⟨even,inside⟩ := read j hj.1
      exact ⟨fun eq ↦ hj.2 (eq.symm ▸ base),inside,pair_size small even inside hj.2⟩
    obtain ⟨v,hv⟩ := common_vertex small size i P (fun j ↦ support (x j)) any facts
    refine ⟨Pi.single v 1, fun j hj ↦ ?_⟩
    by_cases zero : x j = 0
    · have sub : support (Pi.single v (1 : ZMod 2)) ⊆ ({v} : Set V) := by
        intro u hu
        exact Classical.byContradiction fun ne ↦ hu (Pi.single_eq_of_ne ne _)
      rw [zero,zero_add,Nat.card_coe_set_eq]
      exact (Set.ncard_le_ncard sub).trans (by simp)
    exact cancel_endpoint (facts j ⟨hj,zero⟩).2.2 (hv j ⟨hj,zero⟩)
  refine ⟨0,fun j hj ↦ ?_⟩
  have zero : x j = 0 := Classical.byContradiction fun ne ↦ any ⟨j,hj,ne⟩
  simp [zero]

/-- Private codimension at most one needs only one more vertex.
The private bit tests membership, and the remaining entries give the
prescribed reading on the domain. -/
theorem localEdges :
    open Finset Matrix in
    ∀ {ι V : Type} [Fintype ι] [Fintype V] (A : Submodule (ZMod 2) (ι → ZMod 2))
      (f : (ι → ZMod 2) →ₗ[ZMod 2] (V → ZMod 2)) (W : Set V),
      Fintype.card ι ≤ 3 → Fintype.card ι ≤ finrank (ZMod 2) A + 1 →
      Nat.card W ≤ 3 → (∀ x ∈ A, ∑ v, f x v = 0) → (∀ x ∈ A, support (f x) ⊆ W) →
      ∃ (r : (ι → ZMod 2) →ₗ[ZMod 2] (ZMod 2))
        (g : (ι → ZMod 2) →ₗ[ZMod 2] (V → ZMod 2)),
        A = LinearMap.ker r ∧ (∀ x ∈ A, g x = f x) ∧
        ∀ i : ι, Nat.card (support (g (Pi.single i 1))) +
          (if r (Pi.single i 1) = 0 then 0 else 1) ≤ 2 := by
  intro ι V _ _ A f W size dim small even inside
  obtain ⟨r,ha⟩ := one_test A dim
  let e : ι → ι → ZMod 2 := fun i ↦ Pi.single i 1
  have free (i) (hi : r (e i) = 0) : Nat.card (support (f (e i))) ≤ 2 := by
    have mem : e i ∈ A := ha.symm ▸ LinearMap.mem_ker.mpr hi
    refine support_le_two (even _ mem) (le_trans ?_ small)
    rw [Nat.card_coe_set_eq,Nat.card_coe_set_eq]
    exact Set.ncard_le_ncard (inside _ mem)
  by_cases all : ∀ i, r (e i) = 0
  · refine ⟨r,f,ha,fun _ _ ↦ rfl,fun i ↦ ?_⟩
    rw [ite_eq_left (all i),add_zero]
    exact free i (all i)
  obtain ⟨i,hi⟩ := not_forall.mp all
  have one := (by decide : ∀ a : ZMod 2, a ≠ 0 → a = 1)
  let x := fun j ↦ f (e j - e i)
  obtain ⟨p,hp⟩ := shift small size i (fun j ↦ r (e j) ≠ 0) x
    (by simp [x]) (by
      intro j hj
      have mem : e j - e i ∈ A := by
        rw [ha,LinearMap.mem_ker,map_sub,one _ hj,one _ hi,sub_self]
      exact ⟨even _ mem,inside _ mem⟩)
  let g := f + r.smulRight (p - f (e i))
  have eval (y) : g y = f y + r y • (p - f (e i)) := rfl
  refine ⟨r,g,ha,?_,fun j ↦ ?_⟩
  · intro y hy
    rw [ha,LinearMap.mem_ker] at hy
    rw [eval,hy,zero_smul,add_zero]
  by_cases zero : r (e j) = 0
  · rw [ite_eq_left zero,eval,zero,zero_smul,add_zero,add_zero]
    exact free j zero
  have eq : g (e j) = x j + p := by
    rw [eval,one _ zero,one_smul]
    unfold x
    rw [map_sub]
    abel
  rw [ite_eq_right zero,eq]
  exact Nat.add_le_add_right (hp j zero) 1

end GroupOptimization.DeltaModularIP.Shared.Pair
