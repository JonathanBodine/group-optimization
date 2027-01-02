import GroupOptimization.DeltaModularIP.Shared.TableCut.TableTags

/-! # Editing a table into a prescribed partition while retaining its identity columns -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.TableEdit

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Replication

variable {E I M J C H : Type} {f g u v : Bits I →ₗ[ZMod 2] Bits E}
    {U W : Space E} {t : E → C} {p : I → E} {X Y : Set E} {k m n : ℕ}

abbrev Chart (I E : Type) := Bits I →ₗ[ZMod 2] Bits E

def Masked (U : Space E) (t : E → C) :=
  ∀ c, ∀ x ∈ U, (t ⁻¹' {c}).indicator x ∈ U

def Identity (p : I → E) (f : Chart I E) := ∀ x i, f x (p i) = x i

def entry (f : Chart I E) (i : I) := f (Pi.single i 1)

def Respects (p : I → E) (t : E → C) (f : Chart I E) :=
  ∀ i e, t (p i) ≠ t e → entry f i e = 0

def loss (f g : Chart I E) := finrank (ZMod 2) (LinearMap.range (f - g))

def Inverse (W : Space E) (p : I → E) (g : Chart I E) :=
  (∀ x, g x ∈ W) ∧ ∀ y ∈ W, read (ZMod 2) p (g (read (ZMod 2) p y)) = read (ZMod 2) p y

end GroupOptimization.DeltaModularIP.Shared.TableEdit

end

/-! # Reconciling finitely many partial edits by grouping equal error rows -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.TableEdit

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Replication

variable {E I M J C H : Type} {f g u v : Bits I →ₗ[ZMod 2] Bits E}
    {U W : Space E} {t : E → C} {p : I → E} {X Y : Set E} {k m n : ℕ}

def Denied (p : I → E) (onCols : J → Set E) (tag : J → E → C) (j : J) (i : I) (e : E) :=
  e ∈ onCols j ∧ tag j (p i) ≠ tag j e

def Obeys (p : I → E) (onCols : J → Set E) (tag : J → E → C) (f : Chart I E) :=
  ∀ j i e, Denied p onCols tag j i e → entry f i e = 0

def mergeBudget (k n : ℕ) := (2 ^ k) ^ n * 2 ^ n

end GroupOptimization.DeltaModularIP.Shared.TableEdit

end

/-! # The chart cost of assigning separate blocks to all flexible clusters -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.TableEdit

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Replication

variable {E I M J C H : Type} {f g u v : Bits I →ₗ[ZMod 2] Bits E}
    {U W : Space E} {t : E → C} {p : I → E} {X Y : Set E} {k m n : ℕ}

open TableCut

def mask (X : Set E) : Chart E E where
  toFun x := X.indicator x
  map_add' x y := by ext e; by_cases h : e ∈ X <;> simp [h]
  map_smul' c x := by ext e; by_cases h : e ∈ X <;> simp [h]

end GroupOptimization.DeltaModularIP.Shared.TableEdit

end

/-! # Rank loss and restoration of identity columns -/

namespace GroupOptimization.DeltaModularIP.Shared.TableEdit

open Relations Module
open scoped Classical

theorem loss_map {E I J : Type} [Fintype I] (f g : Chart I E) (r : Chart E J) :
    loss (r.comp f) (r.comp g) ≤ loss f g := by
  rw [loss,loss,← LinearMap.comp_sub,LinearMap.range_comp]
  exact Submodule.finrank_map_le _ _

theorem loss_triangle {E I : Type} [Fintype I] (f g h : Chart I E) :
    loss f h ≤ loss f g + loss g h := by
  have sub : LinearMap.range (f - h) ≤ LinearMap.range (f - g) ⊔ LinearMap.range (g - h) := by
    rintro _ ⟨x,rfl⟩
    refine Submodule.mem_sup.mpr ⟨_,⟨x,rfl⟩,_,⟨x,rfl⟩,?_⟩
    simp
  apply (Submodule.finrank_mono sub).trans
  exact (Nat.le_add_right _ _).trans_eq
    (Submodule.finrank_sup_add_finrank_inf_eq (LinearMap.range (f - g)) (LinearMap.range (g - h)))

theorem restore :
    open Finset Matrix Binary Function Cap Saturation in
    open Replication in
    ∀ {E I C : Type} [Fintype E] [Fintype I] (p : I → E) (t : E → C)
      (f g : Chart I E), Identity p f → Respects p t g →
        ∃ h, Identity p h ∧ Respects p t h ∧ loss f h ≤ loss f g := by
  intro E I C _ _ p t f g id respects
  let mask : Chart E E :=
    { toFun := fun x ↦ (Set.range p)ᶜ.indicator x
      map_add' := by intro x y; funext e; by_cases he : e ∈ Set.range p <;> simp [he]
      map_smul' := by intro a x; funext e; by_cases he : e ∈ Set.range p <;> simp [he] }
  let h := f - (mask.comp f - mask.comp g)
  have fixed : Identity p h := by
    intro x i
    simp [h,mask,id x i]
  refine ⟨h,fixed,?_,?_⟩
  · intro i e diff
    by_cases he : e ∈ Set.range p
    · obtain ⟨j,rfl⟩ := he
      have ne : j ≠ i := fun eq ↦ diff (by rw [eq])
      rw [entry,fixed,Pi.single_eq_of_ne ne]
    have eq : entry h i e = entry g i e := by simp [entry,h,mask,he]
    exact eq.trans (respects i e diff)
  unfold loss h
  rw [sub_sub_cancel]
  exact loss_map f g mask

end GroupOptimization.DeltaModularIP.Shared.TableEdit

/-! # Rank loss of a section on the identity columns

The difference takes values in the sum of the two spaces and meets
their intersection trivially. Its rank is therefore bounded by the sum
of the two codimensions of the intersection.
-/

namespace GroupOptimization.DeltaModularIP.Shared.TableEdit

open Binary Replication

theorem defect :
    open Finset Matrix Module Function Cap Saturation in
    open scoped Classical in
    open Relations in
    ∀ {E I : Type} [Fintype E] [Fintype I] (p : I → E) (f g : Chart I E)
      (W : Space E), Identity p f → Inverse W p g →
      loss f g ≤ 2 * distance (LinearMap.range f) W := by
  rintro E I _ _ p f g W identity ⟨into,inverse⟩
  have back (x) : read (ZMod 2) p (f x) = x := funext (identity x)
  have trivial : LinearMap.range (f - g) ⊓ (LinearMap.range f ⊓ W) = ⊥ := by
    apply eq_bot_iff.mpr
    rintro _ ⟨⟨x,rfl⟩,⟨y,eq⟩,mem⟩
    change f x - g x ∈ W at mem
    have inside : f x ∈ W := by simpa using W.add_mem mem (into x)
    have same := inverse _ inside
    rw [back] at same
    have zero := congrArg (read (ZMod 2) p) eq
    rw [LinearMap.sub_apply,map_sub,back,back,same,sub_self] at zero
    rw [Submodule.mem_bot,← eq,zero,map_zero]
  have sub : LinearMap.range (f - g) ⊔ (LinearMap.range f ⊓ W) ≤ LinearMap.range f ⊔ W := by
    refine sup_le ?_ (inf_le_left.trans le_sup_left)
    rintro _ ⟨x,rfl⟩
    exact Submodule.sub_mem _ (Submodule.mem_sup_left ⟨x,rfl⟩)
      (Submodule.mem_sup_right (into x))
  have bound := Submodule.finrank_mono sub
  have split := Submodule.finrank_sup_add_finrank_inf_eq (LinearMap.range (f - g))
    (LinearMap.range f ⊓ W)
  rw [trivial,finrank_bot] at split
  have := Submodule.finrank_sup_add_finrank_inf_eq (LinearMap.range f) W
  unfold loss distance
  omega

end GroupOptimization.DeltaModularIP.Shared.TableEdit

/-! # Reconciling denied entries within a fixed error class

A conflict on a column forces every row to match one of two tags
there. Splitting on that match makes at least one varying test constant
in each of the two parts.
-/

namespace GroupOptimization.DeltaModularIP.Shared.TableEdit

open Relations
open scoped Classical

variable {E I C J : Type} (p : I → E) (tag : J → E → C)

private def varying (X : Set I) :=
  {j | ∃ i ∈ X, ∃ l ∈ X, tag j (p i) ≠ tag j (p l)}

private theorem drop [Fintype J] {X Y : Set I} {j : J} {e : E}
    (sub : Y ⊆ X) (live : j ∈ varying p tag X) (fixed : ∀ i ∈ Y, tag j (p i) = tag j e) :
    (varying p tag Y).ncard < (varying p tag X).ncard := by
  refine Set.ncard_lt_ncard ?_
  constructor
  · rintro k ⟨i,hi,l,hl,ne⟩
    exact ⟨i,sub hi,l,sub hl,ne⟩
  intro h
  obtain ⟨i,hi,l,hl,ne⟩ := h live
  exact ne ((fixed i hi).trans (fixed l hl).symm)

private theorem reconcile [Fintype I] [Fintype J] (onCols : J → Set E)
    (rows : I → Bits E) (err : J → Bits E) (n : ℕ) (X : Set I)
    (size : (varying p tag X).ncard ≤ n)
    (consistent : ∀ i ∈ X, ∀ j e, Denied p onCols tag j i e → rows i e = err j e) :
    ∃ c : I → Bits E, (c '' X).ncard ≤ 2 ^ n ∧
      ∀ i ∈ X, ∀ j e, Denied p onCols tag j i e → c i e = rows i e := by
  induction n using Nat.strong_induction_on generalizing X with
  | ind n ih =>
    by_cases common : ∀ e, ∃ v, ∀ i ∈ X, ∀ j, Denied p onCols tag j i e → v = rows i e
    · choose v agree using common
      refine ⟨fun _ ↦ v,?_,fun i hi j e h ↦ agree e i hi j h⟩
      have sub : (fun _ : I ↦ v) '' X ⊆ {v} := by rintro _ ⟨_,_,rfl⟩; rfl
      exact (Set.ncard_le_ncard sub).trans (by rw [Set.ncard_singleton]; exact Nat.one_le_pow _ _ (by decide))
    push Not at common
    obtain ⟨e,bad⟩ := common
    obtain ⟨i,hi,j,dj,_⟩ := bad 0
    obtain ⟨l,hl,k,dk,ne⟩ := bad (rows i e)
    have conflict : err j e ≠ err k e := by
      rwa [← consistent i hi j e dj,← consistent l hl k e dk]
    have agree (r) (hr : r ∈ X) (no : tag j (p r) ≠ tag j e) : tag k (p r) = tag k e := by
      by_contra no'
      exact conflict ((consistent r hr j e ⟨dj.1,no⟩).symm.trans (consistent r hr k e ⟨dk.1,no'⟩))
    have lj : tag j (p l) = tag j e := by_contra fun h ↦ dk.2 (agree l hl h)
    have vj : j ∈ varying p tag X :=
      ⟨i,hi,l,hl,fun h ↦ dj.2 (h.trans lj)⟩
    have vk : k ∈ varying p tag X :=
      ⟨l,hl,i,hi,fun h ↦ dk.2 (h.trans (agree i hi dj.2))⟩
    let Y := {r ∈ X | tag j (p r) = tag j e}
    let Z := {r ∈ X | tag j (p r) ≠ tag j e}
    have dy := (drop p tag (Y := Y) (e := e) (fun _ h ↦ h.1) vj (fun _ h ↦ h.2)).trans_le size
    have dz := (drop p tag (Y := Z) (e := e) (fun _ h ↦ h.1) vk
      (fun r h ↦ agree r h.1 h.2)).trans_le size
    have pos : 0 < n := Nat.zero_lt_of_lt dy
    obtain ⟨u,cu,au⟩ := ih (n-1) (by omega) Y (by omega) (fun r h ↦ consistent r h.1)
    obtain ⟨v,cv,av⟩ := ih (n-1) (by omega) Z (by omega) (fun r h ↦ consistent r h.1)
    let c := fun r ↦ if tag j (p r) = tag j e then u r else v r
    refine ⟨c,?_,?_⟩
    · have sub : c '' X ⊆ u '' Y ∪ v '' Z := by
        rintro _ ⟨r,hr,rfl⟩
        by_cases eq : tag j (p r) = tag j e
        · exact .inl ⟨r,⟨hr,eq⟩,by simp [c,eq]⟩
        exact .inr ⟨r,⟨hr,eq⟩,by simp [c,eq]⟩
      refine (Set.ncard_le_ncard sub).trans ((Set.ncard_union_le _ _).trans
        ((Nat.add_le_add cu cv).trans ?_))
      rw [← mul_two,← pow_succ,Nat.sub_add_cancel pos]
    intro r hr a b denied
    by_cases eq : tag j (p r) = tag j e
    · simpa [c,eq] using au r ⟨hr,eq⟩ a b denied
    simpa [c,eq] using av r ⟨hr,eq⟩ a b denied

/-- On a group of rows with the same error for each test, select
a common correction from at most two to the number of tests choices. -/
theorem uniform :
    open Finset Matrix Module Binary Function Cap Saturation in
    open Replication in
    ∀ {E I C J : Type} [Fintype I] [Fintype J] (p : I → E) (onCols : J → Set E)
      (tag : J → E → C) (rows : I → Bits E) (err : J → Bits E) (X : Set I),
      (∀ i ∈ X, ∀ j e, Denied p onCols tag j i e → rows i e = err j e) →
        ∃ c : I → Bits E, (c '' X).ncard ≤ 2 ^ Fintype.card J ∧
          ∀ i ∈ X, ∀ j e, Denied p onCols tag j i e → c i e = rows i e := by
  intro E I C J _ _ p onCols tag rows err X h
  exact reconcile p tag onCols rows err _ X (by
    rw [← Nat.card_eq_fintype_card]
    exact Set.ncard_le_card _) h

end GroupOptimization.DeltaModularIP.Shared.TableEdit

/-! # Counting joint errors and realizing a list of correction rows -/

namespace GroupOptimization.DeltaModularIP.Shared.TableEdit

open Module Relations Function Finset
open scoped Classical

/-- A joint error is determined by one element of each error space. -/
theorem fewErrors :
    open Matrix Binary Cap Saturation in
    open Replication in
    ∀ {E I J : Type} [Fintype I] [Fintype J] (g : J → Chart I E) (k : ℕ),
      (∀ j, finrank (ZMod 2) (LinearMap.range (g j)) ≤ k) →
        (Set.range (fun i j ↦ entry (g j) i)).ncard ≤ (2 ^ k) ^ Fintype.card J := by
  intro E I J _ _ g k bound
  let T := Set.range (fun i j ↦ entry (g j) i)
  have inside (x : T) (j : J) : x.val j ∈ LinearMap.range (g j) := by
    obtain ⟨_,i,rfl⟩ := x
    exact ⟨Pi.single i 1,rfl⟩
  let code : T → ∀ j, LinearMap.range (g j) := fun x j ↦ ⟨_,inside x j⟩
  have inj : Injective code := fun _ _ eq ↦
    Subtype.ext (funext fun j ↦ congrArg Subtype.val (congrFun eq j))
  let inst (j : J) : Fintype (LinearMap.range (g j)) :=
    Fintype.ofSurjective (g j).rangeRestrict (by rintro ⟨_,x,rfl⟩; exact ⟨x,rfl⟩)
  have count (j : J) : Fintype.card (LinearMap.range (g j)) ≤ 2 ^ k := by
    rw [Module.card_eq_pow_finrank (K := ZMod 2),ZMod.card]
    exact Nat.pow_le_pow_right (by decide) (bound j)
  rw [← Nat.card_coe_set_eq]
  apply (Nat.card_le_card_of_injective code inj).trans
  rw [Nat.card_eq_fintype_card,Fintype.card_pi]
  simpa only [prod_const,card_univ] using
    (prod_le_prod (s := univ) (fun j _ ↦ count j))

/-- The image of the correction map lies in the span of the distinct rows. -/
theorem rowMap :
    open Matrix Binary Cap Saturation in
    open Replication in
    ∀ {E I : Type} [Fintype I] (c : I → Bits E),
      ∃ f : Chart I E, (∀ i, entry f i = c i) ∧
        finrank (ZMod 2) (LinearMap.range f) ≤ (Set.range c).ncard := by
  intro E I _ c
  let f : Chart I E := ∑ i : I, (LinearMap.proj i).smulRight (c i)
  have apply (x : Bits I) : f x = ∑ i, x i • c i := by
    simp [f,LinearMap.sum_apply]
  refine ⟨f,?_,?_⟩
  · intro i
    rw [entry,apply,sum_eq_single_of_mem i (mem_univ _)]
    · simp
    intro j _ ne
    simp [ne]
  have span : LinearMap.range f ≤ Submodule.span (ZMod 2) (Set.range c) := by
    rintro _ ⟨x,rfl⟩
    rw [apply]
    exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨i,rfl⟩)
  have : Module.Finite (ZMod 2) (Submodule.span (ZMod 2) (Set.range c)) :=
    Module.Finite.span_of_finite _ (Set.finite_range c)
  exact (Submodule.finrank_mono span).trans (finrank_span_le_ncard _ (Set.finite_range c))

end GroupOptimization.DeltaModularIP.Shared.TableEdit

/-! # Reset all pivot columns after merging the correction rows -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.TableEdit

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Replication

variable {E I M J C H : Type} {f g u v : Bits I →ₗ[ZMod 2] Bits E}
    {U W : Space E} {t : E → C} {p : I → E} {X Y : Set E} {k m n : ℕ}

theorem merge_of_corrections (repair : (
    ∀ {E I C J : Type} [Fintype I] [Fintype J] (p : I → E) (onCols : J → Set E)
      (tag : J → E → C) (f : Chart I E) (k : ℕ),
      (∀ j, ∃ g, loss f g ≤ k ∧ ∀ i e, Denied p onCols tag j i e → entry g i e = 0) →
        ∃ c : I → Bits E, (Set.range c).ncard ≤ mergeBudget k (Fintype.card J) ∧
          ∀ i j e, Denied p onCols tag j i e → c i e = entry f i e)) :
    ∀ {E I C J : Type} [Fintype I] [Fintype J] (p : I → E) (onCols : J → Set E)
      (tag : J → E → C) (f : Chart I E) (k : ℕ), Identity p f →
      (∀ j, ∃ g, loss f g ≤ k ∧ ∀ i e, Denied p onCols tag j i e → entry g i e = 0) →
        ∃ h, Identity p h ∧ Obeys p onCols tag h ∧ loss f h ≤ mergeBudget k (Fintype.card J) := by
  intro E I C J inst _ p onCols tag f k ident tests
  obtain ⟨c,few,same⟩ := repair p onCols tag f k tests
  obtain ⟨u,entries,rank⟩ := rowMap c
  let d := (mask (Set.range p)ᶜ).comp u
  have at_pivot (x : Bits I) (i : I) : d x (p i) = 0 := by
    simp [d,mask]
  have id : Identity p (f-d) := by
    intro x i
    rw [LinearMap.sub_apply,Pi.sub_apply,at_pivot,sub_zero,ident]
  refine ⟨f-d,id,?_,?_⟩
  · intro j i e fail
    by_cases h : e ∈ Set.range p
    · obtain ⟨l,rfl⟩ := h
      have ne : l ≠ i := fun eq ↦ fail.2 (by rw [eq])
      rw [entry,id,Pi.single_eq_of_ne ne]
    change (f-d) (Pi.single i 1) e = 0
    rw [LinearMap.sub_apply,Pi.sub_apply,sub_eq_zero]
    change entry f i e = (Set.range p)ᶜ.indicator (entry u i) e
    rw [Set.indicator_of_mem (show e ∈ (Set.range p)ᶜ from h),entries,same i j e fail]
  rw [loss,sub_sub_cancel]
  change finrank (ZMod 2) (LinearMap.range ((mask _).comp u)) ≤ _
  rw [LinearMap.range_comp]
  exact (Submodule.finrank_map_le _ _).trans (rank.trans few)

end GroupOptimization.DeltaModularIP.Shared.TableEdit

end

/-! # Combining the corrections for distinct tuples of errors -/

namespace GroupOptimization.DeltaModularIP.Shared.TableEdit

open Relations

theorem corrections :
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open Replication in
    ∀ {E I C J : Type} [Fintype I] [Fintype J] (p : I → E) (onCols : J → Set E)
      (tag : J → E → C) (f : Chart I E) (k : ℕ),
      (∀ j, ∃ g, loss f g ≤ k ∧ ∀ i e, Denied p onCols tag j i e → entry g i e = 0) →
        ∃ c : I → Bits E, (Set.range c).ncard ≤ mergeBudget k (Fintype.card J) ∧
          ∀ i j e, Denied p onCols tag j i e → c i e = entry f i e := by
  intro E I C J _ _ p onCols tag f k each
  choose g bound zero using each
  let pattern (i : I) (j : J) := entry (f - g j) i
  have few : (Set.range pattern).ncard ≤ (2 ^ k) ^ Fintype.card J :=
    fewErrors (fun j ↦ f - g j) k bound
  let group (v : J → Bits E) := {i | pattern i = v}
  have consistent (v) (i) (hi : i ∈ group v) (j) (e) (h : Denied p onCols tag j i e) :
      entry f i e = v j e := by
    rw [← show pattern i = v from hi]
    change entry f i e = entry f i e - entry (g j) i e
    rw [zero j i e h,sub_zero]
  choose fix small agree using fun v ↦
    uniform p onCols tag (entry f) v (group v) (consistent v)
  let c (i : I) := fix (pattern i) i
  refine ⟨c,?_,fun i ↦ agree (pattern i) i rfl⟩
  have count (Y : Set (J → Bits E)) (fin : Y.Finite) :
      (c '' (pattern ⁻¹' Y)).ncard ≤ Y.ncard * 2 ^ Fintype.card J := by
    induction Y,fin using Set.Finite.induction_on with
    | empty => simp
    | @insert v Y fresh finY ih =>
      have cover : c '' (pattern ⁻¹' insert v Y) ⊆
          fix v '' group v ∪ c '' (pattern ⁻¹' Y) := by
        rintro _ ⟨i,hi,rfl⟩
        rcases Set.mem_insert_iff.mp hi with eq | mem
        · exact .inl ⟨i,eq,by simp [c,eq]⟩
        exact .inr ⟨i,mem,rfl⟩
      rw [Set.ncard_insert_of_notMem fresh finY,add_mul,one_mul,add_comm]
      exact (Set.ncard_le_ncard cover).trans ((Set.ncard_union_le _ _).trans
        (Nat.add_le_add (small v) ih))
  have total := count _ (Set.finite_range pattern)
  rw [Set.preimage_range,Set.image_univ] at total
  exact total.trans (Nat.mul_le_mul_right _ few)

end GroupOptimization.DeltaModularIP.Shared.TableEdit

/-! # One edit for every partial column constraint -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.TableEdit

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

theorem merge :
    open Relations Replication in
    ∀ {E I C J : Type} [Fintype I] [Fintype J] (p : I → E) (onCols : J → Set E)
      (tag : J → E → C) (f : Chart I E) (k : ℕ), Identity p f →
      (∀ j, ∃ g, loss f g ≤ k ∧ ∀ i e, Denied p onCols tag j i e → entry g i e = 0) →
        ∃ h, Identity p h ∧ Obeys p onCols tag h ∧ loss f h ≤ mergeBudget k (Fintype.card J) := merge_of_corrections corrections

end GroupOptimization.DeltaModularIP.Shared.TableEdit

end
