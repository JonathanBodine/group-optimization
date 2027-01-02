import GroupOptimization.DeltaModularIP.Shared.Flag.Internal

/-! # Private coordinates in a partition of a binary space -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Block

open Finset Matrix Module Binary Function
open scoped Classical

variable {ι C : Type} (U : Submodule (ZMod 2) (ι → ZMod 2))

/-- I may include slots in other blocks. This condition concerns only
its intersection with D. The inputs x specify arbitrary slot values. -/
def Private (D I : Set ι) : Prop :=
  ∀ x : ι → ZMod 2, ∃! z, z ∈ U ∧ support z ⊆ D ∧ ∀ i ∈ D ∩ I, z i = x i

/-- The pins remain on the original ground set as zero coordinates. -/
def center (I : Set ι) := U ⊓ LinearMap.ker (restrictCoords (ZMod 2) I)

def fiber (p : ι → C) (c : C) : Set ι := p ⁻¹' {c}

def Whole (p : ι → C) (S : Set ι) : Prop :=
  ∀ ⦃i j⦄, p i = p j → i ∈ S → j ∈ S

def Pivots (p : ι → C) (I : Set ι) : Prop :=
  ∀ c, Private U (fiber p c) I

def Partition (P : Set ι → Prop) (h : ℕ) (p : ι → C) : Prop :=
  ∀ c, cutOrder U (fiber p c) ≤ h ∧ P (fiber p c)

/-- A set of distinct nonzero column directions spanning by repetitions
and zero insertion only. -/
structure Simplifies (R : Set ι) : Prop where
  live : ∀ i ∈ R, ∃ x ∈ U, x i ≠ 0
  distinct : ∀ i ∈ R, ∀ j ∈ R, (∀ x ∈ U, x i = x j) → i = j
  cover : ∀ i, (∀ x ∈ U, x i = 0) ∨ ∃ j ∈ R, ∀ x ∈ U, x i = x j

end GroupOptimization.DeltaModularIP.Shared.Block

end

/-! # Lifting a low-order cut of a simplified center -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Block

open Finset Matrix Module Binary Function
open scoped Classical

variable {ι C : Type} (U : Submodule (ZMod 2) (ι → ZMod 2))

/-- Every surviving label gives a nonzero coordinate form, and no two
of those forms agree. -/
def Simple : Prop := Simplifies U Set.univ

/-- The readings in A on the simplified labels determine every reading
on the original set X. -/
def Determines {R : Set ι} (A : Set R) (X : Set ι) : Prop :=
  ∀ x ∈ U, (∀ j ∈ A, x j.val = 0) → ∀ i ∈ X, x i = 0

def Assigns (p : ι → C) {R : Set ι} (A : Set R) : Prop :=
  ∀ c, Determines U A (fiber p c) ∨ Determines U Aᶜ (fiber p c)

def PrivateGain (I X : Set ι) : Prop :=
  Nat.card ↥(X ∩ I) < finrank (ZMod 2) (sectionSpace U X)

end GroupOptimization.DeltaModularIP.Shared.Block

end

/-! # Boundary bits and disjoint families of order-one blocks -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Block

open Finset Matrix Module Binary Function
open scoped Classical

variable {ι C : Type} (U : Submodule (ZMod 2) (ι → ZMod 2))

def region (p : ι → C) (T : Finset C) : Set ι := p ⁻¹' (T : Set C)

def Bit (D : Set ι) (f : (ι → ZMod 2) →ₗ[ZMod 2] (ZMod 2)) : Prop :=
  ∀ x ∈ U, f x = 0 ↔ restrictCoords (ZMod 2) D x ∈ sectionSpace U D

def label (D : Set ι) (f : (ι → ZMod 2) →ₗ[ZMod 2] (ZMod 2)) :
    (ι → ZMod 2) →ₗ[ZMod 2] (D ⊕ Unit → ZMod 2) where
  toFun x := Sum.elim (restrictCoords (ZMod 2) D x) (fun _ ↦ f x)
  map_add' x y := by ext i; cases i <;> simp
  map_smul' a x := by ext i; cases i <;> simp

def Bad (D : Set ι) : Prop :=
  cutOrder U D = 1 ∧ ∃ f, Bit U D f ∧ ¬ Regular (U.map (label D f))

def Free (p : ι → C) (T : Finset C) : Prop := cutOrder U (region p T) = T.card

def projectionRank (p : ι → C) (T : Finset C) : ℕ :=
  ∑ c ∈ T, finrank (ZMod 2) (project U (fiber p c))

def sectionRank (p : ι → C) (T : Finset C) : ℕ :=
  ∑ c ∈ T, finrank (ZMod 2) (sectionSpace U (fiber p c))

def Sides (p : ι → C) (H L : Finset C) (q : ℕ) : Prop :=
  finrank (ZMod 2) (project U (region p H)) ≤ sectionRank U p H + q ∧
  projectionRank U p L ≤ finrank (ZMod 2) (sectionSpace U (region p L)) + q

end GroupOptimization.DeltaModularIP.Shared.Block

end

/-! # A partition with center controlled by the three-connected minors -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Block

open Finset Matrix Module Binary Function
open scoped Classical

/-- A local bound with the partition as input. -/
def RestoreBlocks : Prop :=
  ∀ k a : ℕ, ∃ b : ℕ,
    ∀ {ι C : Type} [Fintype ι] [Fintype C] (U : Submodule (ZMod 2) (ι → ZMod 2))
      (p : ι → C) (I : Set ι),
      Flag.nonregularity U ≤ k → Partition U (Flag.Small U) 1 p →
      Pivots U p I → regularDistance (center U I) ≤ a → regularDistance U ≤ b

end GroupOptimization.DeltaModularIP.Shared.Block

end

/-! # Reattaching good blocks one at a time -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Block

open Finset Matrix Module Binary Function
open scoped Classical

variable {ι C : Type} (U : Submodule (ZMod 2) (ι → ZMod 2))

/-- Keep projection onto S in place, padding with zero on its complement. -/
def keep (S : Set ι) := cutSum S (project U S) ⊥

/-- Good order-one blocks can be reattached along a single marker.
Order-zero blocks need only regularity of the projection. -/
def Good (D : Set ι) : Prop :=
  cutOrder U D ≤ 1 ∧ Regular (project U D) ∧ ¬ Bad U D

end GroupOptimization.DeltaModularIP.Shared.Block

end

/-! # Detecting a one-dimensional boundary

A linear form that vanishes on the section but not on the projection
cuts the projection down to the section. On binary words the choice of
its nonzero value is forced.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Block

open Module Binary

theorem bitExists :
    open Finset Matrix Function in
    open scoped Classical in
    ∀ {ι : Type} [Fintype ι] (B : Submodule (ZMod 2) (ι → ZMod 2)) (D : Set ι),
      cutOrder B D = 1 → ∃ f, Bit B D f := by
  classical
  intro ι _ B D one
  let A := sectionSpace B D
  let P := project B D
  have le : A ≤ P := sectionSpace_le_project B D
  have strict : ¬ P ≤ A := fun rev ↦
    one_ne_zero (one.symm.trans ((cutOrder_eq_zero_iff B D).mpr (le_antisymm le rev)))
  have ex : ∃ z ∈ dual A, z ∉ dual P := by
    by_contra! h
    exact strict ((dual_le_dual_iff A P).mp (fun _ hz ↦ h _ hz))
  obtain ⟨z,hz,ne⟩ := ex
  let r : (D → ZMod 2) →ₗ[ZMod 2] ZMod 2 := dotProductBilin (ZMod 2) (ZMod 2) z
  have ker : A = P ⊓ LinearMap.ker r := by
    apply Submodule.eq_of_le_of_finrank_le
    · refine le_inf le fun x hx ↦ LinearMap.mem_ker.mpr ?_
      exact (dotProduct_comm z x).trans (mem_dual.mp hz x hx)
    by_contra! lt
    have rank : 1 + finrank (ZMod 2) A = finrank (ZMod 2) P := by
      rw [← one]
      exact cutOrder_add_finrank_sectionSpace B D
    have full : P ⊓ LinearMap.ker r = P :=
      Submodule.eq_of_le_of_finrank_le inf_le_left (by omega)
    apply ne
    refine mem_dual.mpr fun x hx ↦ ?_
    have hk : x ∈ P ⊓ LinearMap.ker r := full.symm ▸ hx
    exact (dotProduct_comm x z).trans (LinearMap.mem_ker.mp hk.2)
  refine ⟨r.comp (restrictCoords (ZMod 2) D),fun x hx ↦ ?_⟩
  change r _ = 0 ↔ _ ∈ A
  rw [ker,Submodule.mem_inf,LinearMap.mem_ker]
  exact ⟨fun h ↦ ⟨mem_project.mpr ⟨x,hx,rfl⟩,h⟩,And.right⟩

namespace GoodExpansion

variable {ι : Type} {B : Submodule (ZMod 2) (ι → ZMod 2)} {D : Set ι}
    {f : (ι → ZMod 2) →ₗ[ZMod 2] ZMod 2}

theorem nonloop [Fintype ι] (one : cutOrder B D = 1) (bit : Bit B D f) :
    Nonloop (B.map (label D f)) (.inr ()) := by
  have ex : ∃ x ∈ B, f x ≠ 0 := by
    by_contra! h
    have eq : sectionSpace B D = project B D := by
      apply le_antisymm (sectionSpace_le_project B D)
      rintro _ ⟨x,hx,rfl⟩
      exact (bit x hx).mp (h x hx)
    exact one_ne_zero (one.symm.trans ((cutOrder_eq_zero_iff B D).mpr eq))
  obtain ⟨x,hx,hf⟩ := ex
  have val : f x = 1 := (by decide : ∀ t : ZMod 2, t ≠ 0 → t = 1) _ hf
  intro t
  refine ⟨_,⟨t • x,B.smul_mem t hx,rfl⟩,?_⟩
  change f (t • x) = t
  rw [map_smul,val,smul_eq_mul,mul_one]

end GoodExpansion

end GroupOptimization.DeltaModularIP.Shared.Block

/-! # A surviving label for the boundary bit

A private word clears a block without changing the outside entries
or the bit. If the cleared word also has zero bit, its block reading
comes from a private word with zero slots, so the entire reading vanishes.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Block.GoodExpansion

open Binary Function

variable {ι : Type} {B : Submodule (ZMod 2) (ι → ZMod 2)} {D I : Set ι}
    {f : (ι → ZMod 2) →ₗ[ZMod 2] ZMod 2}

theorem clear (hp : Private B D I) (x : ι → ZMod 2) (hx : x ∈ B) :
    ∃ y ∈ B, (∀ i ∈ D ∩ I, y i = 0) ∧ (∀ i ∉ D, y i = x i) ∧
      restrictCoords (ZMod 2) D (x - y) ∈ sectionSpace B D := by
  obtain ⟨z,⟨hz,sub,agree⟩,_⟩ := hp x
  have outside (i) (hi : i ∉ D) : z i = 0 := by_contra fun ne ↦ hi (sub ne)
  refine ⟨x - z,B.sub_mem hx hz,fun i hi ↦ sub_eq_zero.mpr (agree i hi).symm,?_,?_⟩
  · exact fun i hi ↦ by simp [outside i hi]
  rw [sub_sub_cancel]
  exact mem_sectionSpace.mpr ⟨z,hz,funext fun i ↦ outside i i.property,rfl⟩

private theorem vanishes (hp : Private B D I) (bit : Bit B D f)
    {x : ι → ZMod 2} (hx : x ∈ B) (pins : ∀ i ∈ D ∩ I, x i = 0) (zero : f x = 0) :
    ∀ j ∈ D, x j = 0 := by
  obtain ⟨z,hz,out,eq⟩ := mem_sectionSpace.mp ((bit x hx).mp zero)
  have sub : support z ⊆ D :=
    fun i hi ↦ by_contra fun hn ↦ hi (congrFun out ⟨i,hn⟩)
  have he (i) (hi : i ∈ D) : z i = x i := congrFun eq ⟨i,hi⟩
  have trivial : z = 0 := (hp 0).unique
    ⟨hz,sub,fun i hi ↦ (he i hi.1).trans (pins i hi)⟩
    ⟨B.zero_mem,by simp,fun _ _ ↦ rfl⟩
  exact fun j hj ↦ (he j hj).symm.trans (congrFun trivial j)

theorem marker [Fintype ι] (hp : Private B D I) (one : cutOrder B D = 1) (bit : Bit B D f) :
    ∃ j : ι, j ∈ D ∧ ∀ x ∈ B, (∀ i ∈ D ∩ I, x i = 0) → f x = x j := by
  obtain ⟨_,⟨x,hx,rfl⟩,val⟩ := nonloop one bit 1
  change f x = 1 at val
  obtain ⟨y,hy,slots,_,diff⟩ := clear hp x hx
  have fy : f y = 1 := by
    have e := (bit _ (B.sub_mem hx hy)).mpr diff
    rw [map_sub,sub_eq_zero,val] at e
    exact e.symm
  have ex : ∃ j ∈ D, y j ≠ 0 := by
    by_contra! zero
    have yz : restrictCoords (ZMod 2) D y = 0 := funext fun i ↦ zero i i.property
    exact one_ne_zero (fy.symm.trans ((bit y hy).mpr (by rw [yz]; exact Submodule.zero_mem _)))
  obtain ⟨j,hj,ne⟩ := ex
  have yj : y j = 1 := (by decide : ∀ t : ZMod 2, t ≠ 0 → t = 1) _ ne
  refine ⟨j,hj,?_⟩
  intro w hw pins
  have atj := vanishes hp bit (B.sub_mem hw (B.smul_mem (f w) hy))
    (fun i hi ↦ by simp [pins i hi,slots i hi]) (by simp [fy]) j hj
  exact Eq.symm (by simpa [yj,sub_eq_zero] using atj)

end GroupOptimization.DeltaModularIP.Shared.Block.GoodExpansion

/-! # Restoring the words of one block

Let K be the pins outside the block that will stay fixed. Clearing
a word preserves these pins. Conversely, two words whose difference
on the block is private can be spliced without disturbing K.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Block.GoodExpansion

open Binary

variable {ι : Type} {B : Submodule (ZMod 2) (ι → ZMod 2)} {D I K : Set ι}

theorem prepare (hp : Private B D I) (dis : Disjoint D K)
    {x : ι → ZMod 2} (hx : x ∈ center B K) :
    ∃ y ∈ center B (K ∪ (D ∩ I)), (∀ i ∉ D, y i = x i) ∧
      restrictCoords (ZMod 2) D (x - y) ∈ sectionSpace B D := by
  obtain ⟨y,hy,pins,out,diff⟩ := clear hp x hx.1
  refine ⟨y,⟨hy,LinearMap.mem_ker.mpr ?_⟩,out,diff⟩
  funext i
  rcases i.property with hi | hi
  · exact (out i (fun hd ↦ Set.disjoint_left.mp dis hd hi)).trans
      (congrFun (LinearMap.mem_ker.mp hx.2) ⟨i,hi⟩)
  exact pins i hi

theorem splice (dis : Disjoint D K) {x y z : ι → ZMod 2}
    (hy : y ∈ center B (K ∪ (D ∩ I)))
    (diff : restrictCoords (ZMod 2) D (x - y) ∈ sectionSpace B D)
    (inside : ∀ i ∈ D, z i = x i) (outside : ∀ i ∉ D, z i = y i) :
    z ∈ center B K := by
  obtain ⟨s,hs,out,agree⟩ := mem_sectionSpace.mp diff
  have eq : z = s + y := by
    funext i
    by_cases hi : i ∈ D
    · have e : s i = x i - y i := congrFun agree ⟨i,hi⟩
      rw [inside i hi,Pi.add_apply,e,sub_add_cancel]
    have e : s i = 0 := congrFun out ⟨i,hi⟩
    rw [outside i hi,Pi.add_apply,e,zero_add]
  refine ⟨eq.symm ▸ B.add_mem hs hy.1,LinearMap.mem_ker.mpr ?_⟩
  exact funext fun i ↦ (outside i (fun hd ↦ Set.disjoint_left.mp dis hd i.property)).trans
    (congrFun (LinearMap.mem_ker.mp hy.2) ⟨i,Or.inl i.property⟩)

end GroupOptimization.DeltaModularIP.Shared.Block.GoodExpansion

/-! # The exterior table of a free family of order-one blocks -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Block

open Finset Matrix Module Binary Function
open scoped Classical

variable {ι C : Type} {T : Finset C}

abbrev Bits (ι : Type) (T : Finset C) :=
  ↥T → ((ι → ZMod 2) →ₗ[ZMod 2] (ZMod 2))

def readBits (f : Bits ι T) : (ι → ZMod 2) →ₗ[ZMod 2] (↥T → ZMod 2) :=
  LinearMap.pi f

/-- Entries in I are private slots on the exterior. -/
def outside (p : ι → C) (T : Finset C) (I : Set ι) : Set ι :=
  (region p T)ᶜ \ I

/-- The table encodes the exterior once the private exterior coordinates
are cleared. One original block at a time can be lifted with all other
blocks of T zero. -/
structure Table (B : Submodule (ZMod 2) (ι → ZMod 2)) (p : ι → C) (T : Finset C)
    (f : Bits ι T) (I : Set ι)
    (E : (↥T → ZMod 2) →ₗ[ZMod 2] (outside p T I → ZMod 2)) : Prop where
  ext : I ⊆ (region p T)ᶜ
  inj : Injective E
  read : ∀ x ∈ center B I, ∀ i : outside p T I, E (readBits f x) i = x i
  lift : ∀ c : ↥T, ∀ x ∈ B, ∃ y ∈ center B I, ∀ i ∈ region p T,
    y i = if p i = c.val then x i else 0

/-- Subtracting the final reference column makes the diagonal nonzero
and kills each entry from a later row. No common-bit thinning is needed. -/
structure Stair {X Y : Type} {n : ℕ}
    (E : (X → ZMod 2) →ₗ[ZMod 2] (Y → ZMod 2)) (a : Fin n → X)
    (b : Fin n → Y) (r : Y) : Prop where
  rows : Injective a
  cols : Injective b
  last : ∀ i, b i ≠ r
  step : ∀ i, ∀ x : X → ZMod 2,
    (∀ c, x c ≠ 0 → ∃ j, i ≤ j ∧ a j = c) →
      E x (b i) - E x r = x (a i)

end GroupOptimization.DeltaModularIP.Shared.Block

end

/-! # Clearing the private slots of whole blocks

On a union of fibers each private word is supported entirely on one
shore. Sum the words on that shore to prescribe its private entries.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Block

open Finset Function Binary
open scoped Classical

variable {ι C : Type} [Fintype C] {p : ι → C} {S I : Set ι}
    {U : Submodule (ZMod 2) (ι → ZMod 2)}

theorem Pivots.clear_on (hp : Pivots U p I) (hs : Whole p S) (x : ι → ZMod 2) :
    ∃ z, z ∈ U ∧ support z ⊆ S ∧ ∀ i ∈ S ∩ I, z i = x i := by
  choose y hy using fun c ↦ (hp c x).exists
  let T := univ.filter fun c ↦ fiber p c ⊆ S
  refine ⟨∑ c ∈ T, y c,U.sum_mem fun c _ ↦ (hy c).1,?_,?_⟩
  · intro i hi
    by_contra hn
    apply hi
    simp only [Finset.sum_apply]
    exact sum_eq_zero fun c hc ↦ by_contra fun h ↦
      hn ((mem_filter.mp hc).2 ((hy c).2.1 h))
  intro i hi
  have mem : p i ∈ T :=
    mem_filter.mpr ⟨mem_univ _,fun _ hj ↦ hs (Eq.symm hj) hi.1⟩
  simp only [Finset.sum_apply]
  rw [sum_eq_single_of_mem (p i) mem]
  · exact (hy (p i)).2.2 i ⟨rfl,hi.2⟩
  exact fun c _ ne ↦ by_contra fun h ↦ ne (Eq.symm ((hy c).2.1 h))

namespace Pivots

/-- The private coordinates visible on a shore, indexed by the original
labels in the intersection. -/
def slots (S I : Set ι) : (S → ZMod 2) →ₗ[ZMod 2] (↥(S ∩ I) → ZMod 2) where
  toFun x i := x ⟨i.val,i.property.1⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem slots_section (hp : Pivots U p I) (hs : Whole p S) :
    (sectionSpace U S).map (slots S I) = ⊤ := by
  refine eq_top_iff.mpr fun y _ ↦ ?_
  obtain ⟨x,_,hx⟩ := exists_zero_extension (S ∩ I) y
  obtain ⟨z,hz,sub,he⟩ := hp.clear_on hs x
  refine ⟨_,mem_sectionSpace.mpr ⟨z,hz,?_,rfl⟩,?_⟩
  · exact funext fun i ↦ by_contra fun hn ↦ i.property (sub hn)
  exact funext fun i ↦ (he _ i.property).trans (congrFun hx i)

theorem section_center (U : Submodule (ZMod 2) (ι → ZMod 2)) (S I : Set ι) :
    sectionSpace (center U I) S = sectionSpace U S ⊓ LinearMap.ker (slots S I) := by
  ext y
  constructor
  · intro hy
    obtain ⟨x,⟨hx,hk⟩,hz,rfl⟩ := mem_sectionSpace.mp hy
    exact ⟨mem_sectionSpace.mpr ⟨x,hx,hz,rfl⟩,LinearMap.mem_ker.mpr
      (funext fun i ↦ congrFun (LinearMap.mem_ker.mp hk) ⟨i,i.property.2⟩)⟩
  rintro ⟨hy,hk⟩
  obtain ⟨x,hx,hz,rfl⟩ := mem_sectionSpace.mp hy
  refine mem_sectionSpace.mpr ⟨x,⟨hx,LinearMap.mem_ker.mpr ?_⟩,hz,rfl⟩
  funext i
  by_cases hi : i.val ∈ S
  · exact congrFun (LinearMap.mem_ker.mp hk) ⟨i,hi,i.property⟩
  exact congrFun hz ⟨i,hi⟩

theorem project_center (hp : Pivots U p I) (hs : Whole p S) :
    project (center U I) S = project U S ⊓ LinearMap.ker (slots S I) := by
  ext y
  constructor
  · rintro ⟨x,⟨hx,hk⟩,rfl⟩
    exact ⟨mem_project.mpr ⟨x,hx,rfl⟩,LinearMap.mem_ker.mpr
      (funext fun i ↦ congrFun (LinearMap.mem_ker.mp hk) ⟨i,i.property.2⟩)⟩
  rintro ⟨⟨x,hx,rfl⟩,hk⟩
  have whole : Whole p Sᶜ := fun _ _ h hi hj ↦ hi (hs h.symm hj)
  obtain ⟨z,hz,sub,he⟩ := hp.clear_on whole x
  have zero (i : ι) (hi : i ∈ S) : z i = 0 := by_contra fun hn ↦ sub hn hi
  refine mem_project.mpr ⟨x - z,⟨U.sub_mem hx hz,LinearMap.mem_ker.mpr ?_⟩,?_⟩
  · funext i
    change x i - z i = 0
    apply sub_eq_zero.mpr
    by_cases hi : i.val ∈ S
    · exact (congrFun (LinearMap.mem_ker.mp hk) ⟨i,hi,i.property⟩).trans (zero _ hi).symm
    exact (he _ ⟨hi,i.property⟩).symm
  exact funext fun i ↦ show x i - z i = x i by rw [zero _ i.property,sub_zero]

end Pivots

end GroupOptimization.DeltaModularIP.Shared.Block

/-! # Private clearing preserves cut order

A whole shore realizes all its private entries even in the section.
Pinning them reduces both the section and projection ranks by the
same amount, leaving their difference unchanged.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Block

open Binary Module Pivots

theorem clear_eq :
    open Finset Matrix Function in
    open scoped Classical in
    ∀ {ι C : Type} [Fintype ι] [Fintype C] (B : Submodule (ZMod 2) (ι → ZMod 2))
      (p : ι → C) (I S : Set ι), Pivots B p I → Whole p S →
      finrank (ZMod 2) (project (center B I) S) + Nat.card ↥(S ∩ I) =
        finrank (ZMod 2) (project B S) ∧ cutOrder (center B I) S = cutOrder B S := by
  classical
  intro ι C _ _ U p I S hp hs
  have loss (V : Submodule (ZMod 2) (S → ZMod 2)) (hV : sectionSpace U S ≤ V) :
      finrank (ZMod 2) ↥(V ⊓ LinearMap.ker (slots S I)) + Nat.card ↥(S ∩ I) =
        finrank (ZMod 2) V := by
    have top : V.map (slots S I) = ⊤ :=
      eq_top_iff.mpr ((hp.slots_section hs).symm.le.trans (Submodule.map_mono hV))
    have rank := finrank_map_add_finrank_inf_ker V (slots S I)
    rw [top,finrank_top,finrank_pi,add_comm] at rank
    rw [Nat.card_eq_fintype_card]
    exact rank
  have proj := loss _ (sectionSpace_le_project U S)
  have sect := loss _ le_rfl
  rw [← hp.project_center hs] at proj
  rw [← section_center] at sect
  refine ⟨proj,?_⟩
  have := cutOrder_add_finrank_sectionSpace U S
  have := cutOrder_add_finrank_sectionSpace (center U I) S
  omega

end GroupOptimization.DeltaModularIP.Shared.Block

/-! # Reading old labels from a simplified shore -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Block

open Finset Matrix Module Binary Function
open scoped Classical

variable {ι C : Type} [Fintype ι] {U : Submodule (ZMod 2) (ι → ZMod 2)}
  {p : ι → C} {D I R X : Set ι} {A : Set R}

omit [Fintype ι] in
theorem Whole.compl (h : Whole p X) : Whole p Xᶜ :=
  fun _ _ he hi hj ↦ hi (h he.symm hj)

theorem Simplifies.rank (h : Simplifies U R) :
    finrank (ZMod 2) (project U R) = finrank (ZMod 2) U := by
  have hn : U ⊓ LinearMap.ker (restrictCoords (ZMod 2) R) = ⊥ := by
    apply eq_bot_iff.mpr
    rintro x ⟨hx,hx'⟩
    rw [Submodule.mem_bot]
    funext i
    rcases h.cover i with hi | ⟨j,hj,he⟩
    · exact hi x hx
    exact (he x hx).trans (congrFun (LinearMap.mem_ker.mp hx') ⟨j,hj⟩)
  have he := finrank_map_add_finrank_inf_ker U (restrictCoords (ZMod 2) R)
  rwa [hn,finrank_bot,add_zero] at he

theorem Determines.rank (h : Determines U A X) :
    finrank (ZMod 2) (project U X) ≤ finrank (ZMod 2) (project (project U R) A) := by
  let f := (restrictCoords (ZMod 2) A).comp (restrictCoords (ZMod 2) R)
  have hsub : U ⊓ LinearMap.ker f ≤ U ⊓ LinearMap.ker (restrictCoords (ZMod 2) X) := by
    rintro x ⟨hx,hx'⟩
    refine ⟨hx,LinearMap.mem_ker.mpr (funext fun i ↦ h x hx ?_ i i.property)⟩
    exact fun j hj ↦ congrFun (LinearMap.mem_ker.mp hx') ⟨j,hj⟩
  have h₁ := finrank_map_add_finrank_inf_ker U (restrictCoords (ZMod 2) X)
  have h₂ := finrank_map_add_finrank_inf_ker U f
  have h₃ := Submodule.finrank_mono hsub
  rw [project,project,project,← Submodule.map_comp]
  change _ ≤ finrank (ZMod 2) (U.map f)
  omega

omit [Fintype ι] in
theorem Assigns.whole (h : Assigns U p A) :
    ∃ X, Whole p X ∧ Determines U A X ∧ Determines U Aᶜ Xᶜ := by
  let X := {i | Determines U A (fiber p (p i))}
  refine ⟨X,?_,?_,?_⟩
  · intro i j he hi
    change Determines U A (fiber p (p j))
    rw [← he]
    exact hi
  · intro x hx hx' i hi
    exact (show Determines U A (fiber p (p i)) from hi) x hx hx' i rfl
  intro x hx hx' i hi
  exact ((h (p i)).resolve_left hi) x hx hx' i rfl

end GroupOptimization.DeltaModularIP.Shared.Block

end

/-! # Lifting gains on both shores before merging blocks -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Block

open Finset Matrix Module Binary Function
open scoped Classical

variable {ι C : Type} [Fintype ι] {U : Submodule (ZMod 2) (ι → ZMod 2)}
  {p : ι → C} {D I R X : Set ι} {A : Set R}

variable [Fintype C]

theorem Pivots.rank_section (hp : Pivots U p I) (hx : Whole p X) :
    finrank (ZMod 2) (sectionSpace (center U I) X) + Nat.card ↥(X ∩ I) =
      finrank (ZMod 2) (sectionSpace U X) := by
  obtain ⟨h₁,h₂⟩ := clear_eq U p I X hp hx
  have := cutOrder_add_finrank_sectionSpace U X
  have := cutOrder_add_finrank_sectionSpace (center U I) X
  omega

theorem lift_eq :
    ∀ {ι C : Type} [Fintype ι] [Fintype C] (B : Submodule (ZMod 2) (ι → ZMod 2))
      (p : ι → C) (I R : Set ι) (A : Set R),
      Pivots B p I → Simplifies (center B I) R → Assigns (center B I) p A →
      let K := project (center B I) R
      cutOrder K A < finrank (ZMod 2) (project K A) →
      cutOrder K A < finrank (ZMod 2) (project K Aᶜ) →
      ∃ X, Whole p X ∧ cutOrder B X ≤ cutOrder K A ∧ PrivateGain B I X ∧ PrivateGain B I Xᶜ ∧
        Determines (center B I) A X ∧ Determines (center B I) Aᶜ Xᶜ := by
  intro ι C _ _ B p I R A hp hr ha K hl hm
  obtain ⟨X,hx,hd,he⟩ := ha.whole
  refine ⟨X,hx,?_,?_,?_,hd,he⟩
  · rw [← (clear_eq _ _ _ _ hp hx).2,cutOrder,cutOrder,← hr.rank]
    exact Nat.sub_le_sub_right (Nat.add_le_add hd.rank he.rank) _
  all_goals
    have h₁ := cutOrder_add_finrank K A
    have h₂ := finrank_sectionSpace_add_finrank_project (center B I) X
    have h₂' := finrank_sectionSpace_add_finrank_project (center B I) Xᶜ
    rw [compl_compl] at h₂'
    have h₃ : finrank (ZMod 2) K = finrank (ZMod 2) (center B I) := hr.rank
    have h₄ := hp.rank_section hx
    have h₄' := hp.rank_section hx.compl
    have h₅ := he.rank
    have h₅' := hd.rank
    unfold PrivateGain
    dsimp only [K] at *
    omega

end GroupOptimization.DeltaModularIP.Shared.Block

end

/-! # Detaching a disjoint family of bad blocks -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Block

open Finset Matrix Module Binary Function
open scoped Classical

variable {ι C : Type} (U : Submodule (ZMod 2) (ι → ZMod 2))

def Replaced (p : ι → C) (H L : Finset C) (V : Submodule (ZMod 2) (ι → ZMod 2)) : Prop :=
  ∀ x, x ∈ V ↔
    restrictCoords (ZMod 2) (region p (H ∪ L))ᶜ x ∈ project U (region p (H ∪ L))ᶜ ∧
    (∀ c ∈ H, restrictCoords (ZMod 2) (fiber p c) x ∈ sectionSpace U (fiber p c)) ∧
    (∀ c ∈ L, restrictCoords (ZMod 2) (fiber p c) x ∈ project U (fiber p c))

end GroupOptimization.DeltaModularIP.Shared.Block

end

/-! # Counting distinct nonzero coordinate forms

Each label of a simple binary space gives a distinct nonzero element of
the dual of any projection retaining that label. The zero form is missed,
which gives a strict bound even for an empty set of labels.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Block

open Binary Function Module
open scoped Classical

variable {ι : Type} {U : Submodule (ZMod 2) (ι → ZMod 2)}

theorem Simplifies.simple {R : Set ι} (h : Simplifies U R) : Simple (project U R) := by
  refine ⟨fun i _ ↦ ?_,fun i _ j _ eq ↦ ?_,fun i ↦ .inr ⟨i,Set.mem_univ _,fun _ _ ↦ rfl⟩⟩
  · obtain ⟨x,hx,ne⟩ := h.live i i.property
    exact ⟨_,mem_project.mpr ⟨x,hx,rfl⟩,ne⟩
  exact Subtype.ext (h.distinct _ i.property _ j.property
    (fun x hx ↦ eq _ (mem_project.mpr ⟨x,hx,rfl⟩)))

theorem simpleBound :
    open Finset Matrix in
    ∀ {ι : Type} [Fintype ι] (B : Submodule (ZMod 2) (ι → ZMod 2)), Simple B →
      ∀ S : Set ι, Nat.card S < 2 ^ finrank (ZMod 2) (project B S) := by
  intro ι _ B h S
  let P := project B S
  let col : S → (P →ₗ[ZMod 2] ZMod 2) := fun i ↦ (LinearMap.proj i).comp P.subtype
  have inj : Injective col := by
    intro i j eq
    apply Subtype.ext
    apply h.distinct i (Set.mem_univ _) j (Set.mem_univ _)
    intro x hx
    exact DFunLike.congr_fun eq ⟨_,mem_project.mpr ⟨x,hx,rfl⟩⟩
  have miss : ¬ Surjective col := by
    intro surj
    obtain ⟨i,hi⟩ := surj 0
    obtain ⟨x,hx,ne⟩ := h.live i (Set.mem_univ _)
    exact ne (DFunLike.congr_fun hi ⟨_,mem_project.mpr ⟨x,hx,rfl⟩⟩)
  let _ := Fintype.ofInjective (fun f : P →ₗ[ZMod 2] ZMod 2 ↦ (f : P → ZMod 2))
    DFunLike.coe_injective
  have lt := Fintype.card_lt_of_injective_not_surjective col inj miss
  rw [Module.card_eq_pow_finrank (K := ZMod 2) (V := P →ₗ[ZMod 2] ZMod 2),
    Module.finrank_linearMap,Module.finrank_self,mul_one,
    ZMod.card] at lt
  rw [Nat.card_eq_fintype_card]
  exact lt

theorem Simple.rank_gap [Fintype ι] {X : Set ι} (hs : Simple U)
    (hl : 2 ^ cutOrder U X ≤ Nat.card X) :
    cutOrder U X < finrank (ZMod 2) (project U X) := by
  by_contra! le
  exact (hl.trans_lt (simpleBound U hs X)).not_ge
    (Nat.pow_le_pow_right (by decide) le)

end GroupOptimization.DeltaModularIP.Shared.Block

/-! # Triangular differences from a large binary table

A column is determined by its values on the coordinate vectors. Distinct
columns must number at least the input dimension. At each split we retain
the larger class and place a column from the other class last, so earlier
columns agree with the final reference at every later splitting row.
-/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Block

open Finset Function
open scoped Classical

namespace Stair

variable {X Y : Type}

theorem bit {x y : ZMod 2} : x ≠ y → x - y = 1 := by
  intro h
  fin_cases x <;> fin_cases y <;> first | rfl | exact (h rfl).elim

/-- The doubled size threshold makes the base case exactly nonemptiness. -/
theorem split {n : ℕ} (S : Finset (X → ZMod 2)) (large : 2 ^ n < S.card) :
    ∃ (T : Finset (X → ZMod 2)) (i : X) (d : X → ZMod 2),
      T ⊆ S ∧ 2 ^ n < 2 * T.card ∧ d ∈ S ∧ ∀ z ∈ T, d i - z i = 1 := by
  obtain ⟨a,ha,b,hb,diff⟩ := one_lt_card.mp (lt_of_le_of_lt (Nat.one_le_pow n 2 (by decide)) large)
  obtain ⟨i,hi⟩ := not_forall.mp (mt funext diff)
  let P := fun z : X → ZMod 2 ↦ z i = a i
  have size := card_filter_add_card_filter_not (s := S) P
  by_cases h : 2 ^ n < 2 * (S.filter P).card
  · refine ⟨_,i,b,filter_subset P S,h,hb,?_⟩
    intro z hz
    exact bit (by rw [show z i = a i from (mem_filter.mp hz).2]; exact Ne.symm hi)
  · refine ⟨S.filter (fun z ↦ ¬ P z),i,a,filter_subset _ S,by omega,ha,?_⟩
    intro z hz
    exact bit (Ne.symm (mem_filter.mp hz).2)

theorem triangular (n : ℕ) (S : Finset (X → ZMod 2)) (large : 2 ^ n < 2 * S.card) :
    ∃ (a : Fin n → X) (d : Fin n → X → ZMod 2) (r : X → ZMod 2),
      r ∈ S ∧ (∀ i, d i ∈ S) ∧ (∀ i, d i (a i) - r (a i) = 1) ∧
      ∀ i j, i < j → d i (a j) = r (a j) := by
  induction n generalizing S with
  | zero =>
    obtain ⟨r,hr⟩ := card_pos.mp (show 0 < S.card by omega)
    exact ⟨Fin.elim0,Fin.elim0,r,hr,fun i ↦ i.elim0,fun i ↦ i.elim0,fun i ↦ i.elim0⟩
  | succ n ih =>
    rw [pow_succ] at large
    obtain ⟨T,x,y,sub,size,mem,apart⟩ := split (n := n) S (by omega)
    obtain ⟨a,d,r,hr,hd,diag,off⟩ := ih T size
    refine ⟨Fin.snoc a x,Fin.snoc d y,r,sub hr,?_,?_,?_⟩
    · intro i
      cases i using Fin.lastCases with
      | last => simpa using mem
      | cast i => simpa using sub (hd i)
    · intro i
      cases i using Fin.lastCases with
      | last => simpa using apart r hr
      | cast i => simpa using diag i
    · intro i j hij
      cases i using Fin.lastCases with
      | last => exact False.elim (not_lt_of_ge (Fin.le_last j) hij)
      | cast i =>
        cases j using Fin.lastCases with
        | last =>
          simp only [Fin.snoc_last, Fin.snoc_castSucc]
          exact sub_right_injective ((apart _ (hd i)).trans (apart _ hr).symm)
        | cast j => simpa using off i j (Fin.castSucc_lt_castSucc_iff.mp hij)

variable (E : (X → ZMod 2) →ₗ[ZMod 2] (Y → ZMod 2))

def col (y : Y) (i : X) := E (Pi.single i 1) y

variable [Fintype X]

theorem expand (x : X → ZMod 2) (y : Y) : E x y = ∑ i, x i * col E y i := by
  have h : (∑ i, x i • (Pi.single i 1 : X → ZMod 2)) = x := by
    ext j
    simp [Pi.single_apply]
  calc
    E x y = E (∑ i, x i • (Pi.single i 1 : X → ZMod 2)) y := by rw [h]
    _ = _ := by simp [map_sum, col]

theorem count [Fintype Y] (inj : Injective E) :
    Fintype.card X ≤ (univ.image (col E)).card := by
  let S := univ.image (col E)
  let read : (X → ZMod 2) → (↥S → ZMod 2) := fun x z ↦ ∑ i, x i * z.val i
  have h : Injective read := by
    intro x x' eq
    apply inj
    funext y
    rw [expand, expand]
    exact congrFun eq ⟨col E y, mem_image_of_mem _ (mem_univ _)⟩
  have size := Fintype.card_le_of_injective read h
  simpa only [Fintype.card_fun, ZMod.card, Nat.pow_le_pow_iff_right (by decide : 1 < 2),
    Fintype.card_coe] using size

theorem of_columns {n : ℕ} (a : Fin n → X) (b : Fin n → Y) (r : Y)
    (diag : ∀ i, col E (b i) (a i) - col E r (a i) = 1)
    (off : ∀ i j, i < j → col E (b i) (a j) = col E r (a j)) : Stair E a b r := by
  have neq (i : Fin n) : col E (b i) (a i) ≠ col E r (a i) := by
    intro eq
    have := diag i
    rw [eq, sub_self] at this
    exact zero_ne_one this
  constructor
  · intro i j eq
    rcases lt_trichotomy i j with h | h | h
    · exact ((neq i) (by rw [eq]; exact off i j h)).elim
    · exact h
    · exact ((neq j) (by rw [← eq]; exact off j i h)).elim
  · intro i j eq
    rcases lt_trichotomy i j with h | h | h
    · exact ((neq j) (by rw [← eq]; exact off i j h)).elim
    · exact h
    · exact ((neq i) (by rw [eq]; exact off j i h)).elim
  · intro i eq
    exact neq i (by rw [eq])
  · intro i x supp
    rw [expand, expand, ← sum_sub_distrib, Fintype.sum_eq_single (a i)]
    · rw [← mul_sub, diag, mul_one]
    intro c ne
    by_cases zero : x c = 0
    · simp [zero]
    obtain ⟨j,le,rfl⟩ := supp c zero
    have lt : i < j := lt_of_le_of_ne le fun h ↦ ne (congrArg a h.symm)
    rw [off i j lt, sub_self]

end Stair

theorem staircase :
    open Matrix Module Binary in
    ∀ {X Y : Type} [Fintype X] [Fintype Y] (n : ℕ)
      (E : (X → ZMod 2) →ₗ[ZMod 2] (Y → ZMod 2)),
      Injective E → 2 ^ (n - 1) < Fintype.card X →
      ∃ (a : Fin n → X) (b : Fin n → Y) (r : Y), Stair E a b r := by
  intro X Y _ _ n E inj large
  have size := large.trans_le (Stair.count E inj)
  have bound : 2 ^ n < 2 * (univ.image (Stair.col E)).card := by
    cases n with
    | zero => omega
    | succ n => rw [pow_succ]; simp only [Nat.add_sub_cancel] at size; omega
  obtain ⟨a,d,z,hz,hd,diag,off⟩ := Stair.triangular _ _ bound
  obtain ⟨r,_,rfl⟩ := mem_image.mp hz
  choose b hb using fun i ↦ (show ∃ y, Stair.col E y = d i by
    obtain ⟨y,_,hy⟩ := mem_image.mp (hd i)
    exact ⟨y,hy⟩)
  refine ⟨a,b,r,Stair.of_columns E a b r ?_ ?_⟩
  · intro i
    rw [hb]
    exact diag i
  · intro i j lt
    rw [hb]
    exact off i j lt

end GroupOptimization.DeltaModularIP.Shared.Block

end
