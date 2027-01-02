import GroupOptimization.DeltaModularIP.Shared.CyclicTest.CyclicOrder
import GroupOptimization.DeltaModularIP.Shared.Transport.Minor

/-! # Identifying boundary vertices and summing their coefficients -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Exterior

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Block PairRepair Transport Interpolation

variable {E F M N I J L K : Type} {A B C D X Y Z : Set I} {S : Set E}
    {U V W : Space I} {T : Relations.Rel E M} {x y z : Bits I}
    {m n k r t : ℕ}

def restrictTo (p : M → N) (T : Relations.Rel E M) : Relations.Rel E N :=
  T.comap (boundaryMap E (Replication.read (ZMod 2) p))

def push [Fintype M] [Fintype N] (p : M → N) :=
  (LinearMap.toMatrix' (Replication.read (ZMod 2) p)).vecMulLinear

end GroupOptimization.DeltaModularIP.Shared.Exterior

end

/-! # Tests obtained by pinning the complement of a basis -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Exterior

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Block PairRepair Transport Interpolation

variable {E F M N I J L K : Type} {A B C D X Y Z : Set I} {S : Set E}
    {U V W : Space I} {T : Relations.Rel E M} {x y z : Bits I}
    {m n k r t : ℕ}

def observe (T : Relations.Rel E M) (D : Set E) (q : J → E) :=
  retain q (center T (Sum.inl '' Dᶜ))

def rowMap [Fintype J] (f : J → Bits M) : Bits J →ₗ[ZMod 2] Bits M :=
  Matrix.vecMulLinear (of f)

def table [Fintype J] [Fintype M] (f : J → Bits M) : Relations.Rel J M :=
  dual (display ⊤ (rowMap f))

end GroupOptimization.DeltaModularIP.Shared.Exterior

end

/-! # Identifying unused inputs with the apex -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Exterior

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Block PairRepair Transport Interpolation

variable {E F M N I J L K : Type} {A B C D X Y Z : Set I} {S : Set E}
    {U V W : Space I} {T : Relations.Rel E M} {x y z : Bits I}
    {m n k r t : ℕ}

def merge (a : M) (C : Set M) (i : M) : ↥(insert a C) :=
  if h : i ∈ C then ⟨i,Set.mem_insert_of_mem a h⟩ else ⟨a,Set.mem_insert _ _⟩

end GroupOptimization.DeltaModularIP.Shared.Exterior

end

/-! # Identifying consecutive vertices by the retained gaps -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Exterior

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Block PairRepair Transport Interpolation

variable {E F M N I J L K : Type} {A B C D X Y Z : Set I} {S : Set E}
    {U V W : Space I} {T : Relations.Rel E M} {x y z : Bits I}
    {m n k r t : ℕ}

def groups (u : Fin (m+1) ↪o Fin (n+1)) (p : Fin (n+1) → Fin (m+1)) :=
  (∀ j, p (u j) = j ∧ p (after n (u j)) = after m j) ∧
  (∀ i ∉ Set.range u, p i = p (after n i))

end GroupOptimization.DeltaModularIP.Shared.Exterior

end

/-! # Grouping consecutive vertices by counting the preceding retained gaps -/

namespace GroupOptimization.DeltaModularIP.Shared.Exterior

open PairRepair Relations Finset Matrix

theorem groupGaps :
    open Module Binary Function Cap Saturation in
    open scoped Classical in
    open Block Transport Interpolation in
    ∀ {m n : ℕ} (u : Fin (m+1) ↪o Fin (n+1)), ∃ p, groups u p := by
  intro m n u
  let lo (i : Fin (n+1)) := univ.filter fun j ↦ u j < i
  let hi (i : Fin (n+1)) := univ.filter fun j ↦ u j ≤ i
  let p (i) : Fin (m+1) := ⟨(lo i).card % (m+1), Nat.mod_lt _ (Nat.succ_pos _)⟩
  have next (i) : (p (after n i)).val = (hi i).card % (m+1) := by
    cases i using Fin.lastCases with
    | last =>
      have all : hi (Fin.last n) = univ := by
        ext j
        simp [hi, Fin.le_last]
      have empty : lo 0 = ∅ := by
        ext j
        simp [lo]
      simp [p, after, all, empty]
    | cast i =>
      have eq : lo i.succ = hi i.castSucc := by
        ext j
        simp only [lo, hi, mem_filter, mem_univ, true_and, Fin.lt_def, Fin.le_def,
          Fin.val_succ, Fin.val_castSucc]
        omega
      simp only [p, after, Fin.lastCases_castSucc, eq]
  refine ⟨p, ?_, ?_⟩
  · intro j
    have left : lo (u j) = Iio j := by
      ext l
      simp [lo]
    have right : hi (u j) = Iic j := by
      ext l
      simp [hi]
    constructor
    · apply Fin.ext
      change (lo (u j)).card % (m+1) = j.val
      rw [left, Fin.card_Iio, Nat.mod_eq_of_lt j.isLt]
    apply Fin.ext
    rw [next, right, Fin.card_Iic]
    cases j using Fin.lastCases with
    | last => simp [after]
    | cast j =>
      rw [after, Fin.lastCases_castSucc, Fin.val_castSucc, Fin.val_succ,
        Nat.mod_eq_of_lt (by omega)]
  intro i off
  have eq : lo i = hi i := by
    ext j
    simp only [lo, hi, mem_filter, mem_univ, true_and]
    exact ⟨le_of_lt, fun le ↦ lt_of_le_of_ne le (fun e ↦ off ⟨j, e⟩)⟩
  apply Fin.ext
  rw [next, ← eq]

theorem readGaps :
    open Module Binary Function Cap Saturation in
    open scoped Classical in
    open Block Transport Interpolation in
    ∀ {m n : ℕ} (u : Fin (m+1) ↪o Fin (n+1)) (p : Fin (n+1) → Fin (m+1)),
      groups u p → ∀ x : Bits (Fin (m+1)), let y := cyclic n (Replication.read (ZMod 2) p x)
      (∀ j, y (u j) = cyclic m x j) ∧ ∀ i ∉ Set.range u, y i = 0 := by
  intro m n u p spec x
  constructor
  · intro j
    change x (p (u j)) + x (p (after n (u j))) = x j + x (after m j)
    rw [(spec.1 j).1, (spec.1 j).2]
  intro i off
  change x (p i) + x (p (after n i)) = 0
  rw [spec.2 i off, CharTwo.add_self_eq_zero]

theorem readTable :
    open Module Binary Function Cap Saturation in
    open scoped Classical in
    open Block Transport Interpolation in
    ∀ {m n : ℕ} (u : Fin (m+1) ↪o Fin (n+1)) (p : Fin (n+1) → Fin (m+1)),
      groups u p → ∀ (x : Bits (Fin (m+1))) (z : Bits (Fin (n+1))),
        z ⬝ᵥ cyclic n (Replication.read (ZMod 2) p x) = CyclicTest.readCols u z ⬝ᵥ cyclic m x := by
  intro m n u p spec x z
  obtain ⟨hit, off⟩ := readGaps u p spec x
  symm
  refine Fintype.sum_of_injective u u.injective _ _ ?_ ?_
  · intro i hi
    rw [off i hi, mul_zero]
  intro j
  rw [hit j]
  rfl

end GroupOptimization.DeltaModularIP.Shared.Exterior

/-! # Gap pinning and boundary specialization -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Exterior

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Block PairRepair Transport Interpolation

variable {E F M N I J L K : Type} {A B C D X Y Z : Set I} {S : Set E}
    {U V W : Space I} {T : Relations.Rel E M} {x y z : Bits I}
    {m n k r t : ℕ}

def pinRead (u : N → M) (T : Relations.Rel E M) :=
  gaps (center T (Sum.inr '' (Set.range u)ᶜ)) (Replication.read (ZMod 2) u)

def within [Fintype E] (T : Relations.Rel E (Fin (n+1))) (k : ℕ) :=
  repair (dual T) k ∨ repair (gaps T (cyclic n)) k

end GroupOptimization.DeltaModularIP.Shared.Exterior

end

/-! # Recovering the original potential from the surviving differences -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Exterior

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Block PairRepair Transport Interpolation

variable {E F M N I J L K : Type} {A B C D X Y Z : Set I} {S : Set E}
    {U V W : Space I} {T : Relations.Rel E M} {x y z : Bits I}
    {m n k r t : ℕ}

theorem integrate :
    ∀ {m n : ℕ} (u : Fin (m+1) ↪o Fin (n+1)) (p : Fin (n+1) → Fin (m+1)),
      groups u p → ∀ x : Bits (Fin (n+1)), (∀ i ∉ Set.range u, cyclic n x i = 0) →
      ∃ y, Replication.read (ZMod 2) p y = x := by
  intro m n u p spec x pin
  let z := cyclic n x
  have even : (∑ j, z (u j)) = 0 := by
    have eq : (∑ j, z (u j)) = ∑ i, z i :=
      Fintype.sum_of_injective u u.injective _ _ pin (fun _ ↦ rfl)
    exact eq.trans ((cycleLaws n).2.1 x)
  obtain ⟨y,hy⟩ := (cycleLaws m).2.2 _ even
  let g := Replication.read (ZMod 2) p
  have same : cyclic n (g y) = cyclic n x := by
    funext i
    obtain ⟨hit,off⟩ := readGaps u p spec y
    by_cases h : i ∈ Set.range u
    · obtain ⟨j,rfl⟩ := h
      exact (hit j).trans (congrFun hy j)
    exact (off i h).trans (pin i h).symm
  obtain ⟨a,h⟩ := (cycleLaws n).1 (x - g y) (by rw [map_sub,same,sub_self])
  exact ⟨fun j ↦ a + y j,funext fun i ↦ (sub_eq_iff_eq_add.mp
    (show x i - g y i = a from h i)).symm⟩

theorem restrictGaps :
    ∀ {E : Type} {m n : ℕ} (u : Fin (m+1) ↪o Fin (n+1)) (p : Fin (n+1) → Fin (m+1))
      (T : Relations.Rel E (Fin (n+1))), groups u p →
      gaps (restrictTo p T) (cyclic m) = pinRead u (gaps T (cyclic n)) := by
  intro E m n u p T spec
  ext v
  constructor
  · rintro ⟨b,hb,rfl⟩
    obtain ⟨hit,off⟩ := readGaps u p spec (marks E _ b)
    have hb' := Submodule.mem_comap.mp hb
    refine ⟨_,mem_cut.mpr ⟨⟨_,hb',rfl⟩,?_⟩,?_⟩
    · rintro _ ⟨i,hi,rfl⟩
      exact off i hi
    funext i
    cases i with
    | inl => rfl
    | inr j => exact hit j
  rintro ⟨y,hy,rfl⟩
  obtain ⟨⟨b,hb,rfl⟩,pin⟩ := mem_cut.mp hy
  obtain ⟨x,hx⟩ := integrate u p spec (marks E _ b) (fun i hi ↦ pin _ ⟨i,hi,rfl⟩)
  refine ⟨Sum.elim (phys E _ b) x,?_,?_⟩
  · have eq : boundaryMap E (Replication.read (ZMod 2) p) (Sum.elim (phys E _ b) x) = b := by
      funext i
      cases i with
      | inl => rfl
      | inr j => exact congrFun hx j
    apply Submodule.mem_comap.mpr
    rwa [eq]
  have hit := (readGaps u p spec x).1
  rw [hx] at hit
  funext i
  cases i with
  | inl => rfl
  | inr j => exact (hit j).symm

end GroupOptimization.DeltaModularIP.Shared.Exterior

end

/-! # Absolute cost bounds on tables from either repair -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Exterior

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Block PairRepair Transport Interpolation

variable {E F M N I J L K : Type} {A B C D X Y Z : Set I} {S : Set E}
    {U V W : Space I} {T : Relations.Rel E M} {x y z : Bits I}
    {m n k r t : ℕ}

open CyclicTest

def rim [Fintype J] (f : J → Bits (Fin (n+1))) := table (derivative n ∘ f)

end GroupOptimization.DeltaModularIP.Shared.Exterior

end

/-! # Repeated observations and bounded sets of distinct rows -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Exterior

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Block PairRepair Transport Interpolation

variable {E F M N I J L K : Type} {A B C D X Y Z : Set I} {S : Set E}
    {U V W : Space I} {T : Relations.Rel E M} {x y z : Bits I}
    {m n k r t : ℕ}

def representatives (f : J → Bits I) (q : L → J) :=
  Injective q ∧ Set.range (f ∘ q) = Set.range f

end GroupOptimization.DeltaModularIP.Shared.Exterior

end

/-! # Restoring duplicate rows in sparse and laminar approximations -/

namespace GroupOptimization.DeltaModularIP.Shared.Exterior

open Relations PairRepair Interpolation Function

theorem distinctRows :
    open Finset Matrix Module Binary Cap Saturation in
    open scoped Classical in
    open Block Transport in
    ∀ {I J : Type} [Fintype I] [Fintype J] (f : J → Bits I),
      ∃ R : Set J, R.ncard ≤ 2 ^ Fintype.card I ∧ representatives f (fun j : R ↦ j.val) := by
  classical
  intro I J _ _ f
  choose q eq using fun y : Set.range f ↦ (show ∃ j, f j = y.val from y.property)
  have inj : Injective q := by
    intro x y same
    exact Subtype.ext ((eq x).symm.trans ((congrArg f same).trans (eq y)))
  refine ⟨Set.range q, ?_, Subtype.val_injective, ?_⟩
  · rw [Set.ncard_range_of_injective inj, Nat.card_coe_set_eq]
    apply (Set.ncard_le_card _).trans
    rw [Bits, Nat.card_eq_fintype_card, Fintype.card_fun, ZMod.card]
  apply Set.Subset.antisymm
  · rintro _ ⟨j, rfl⟩
    exact ⟨j.val, rfl⟩
  intro y hy
  let z : Set.range f := ⟨y, hy⟩
  exact ⟨⟨q z, Set.mem_range_self z⟩, eq z⟩

theorem repeatSparse :
    open Finset Matrix Module Binary Cap Saturation in
    open scoped Classical in
    open Block Transport in
    ∀ {I J L : Type} [Fintype I] [Fintype J] [Fintype L] (f : J → Bits I)
      (g : L → Bits I) (k : ℕ), Set.range f ⊆ Set.range g →
      editRows g Set.univ k → editRows f Set.univ k := by
  rintro I J L _ _ _ f g k sub ⟨F, dim, fit⟩
  refine ⟨F, dim, fun j _ ↦ ?_⟩
  obtain ⟨l, eq⟩ := sub (Set.mem_range_self j)
  rw [← eq]
  exact fit l (Set.mem_univ _)

theorem repeatLaminar :
    open Finset Matrix Module Binary Cap Saturation in
    open scoped Classical in
    open Block Transport in
    ∀ {I J L : Type} [Fintype I] [Fintype J] [Fintype L] (f : J → Bits I)
      (g : L → Bits I) (k : ℕ), Set.range f ⊆ Set.range g →
      laminarCost g Set.univ k → laminarCost f Set.univ k := by
  rintro I J L _ _ _ f g k sub ⟨h, lam, dim⟩
  choose q eq using fun j ↦ (show ∃ l, g l = f j from sub (Set.mem_range_self j))
  refine ⟨h ∘ q, fun i _ j _ ↦ lam (q i) (Set.mem_univ _) (q j) (Set.mem_univ _), ?_⟩
  apply le_trans (Submodule.finrank_mono ?_) dim
  apply Submodule.span_mono
  rintro _ ⟨j, _, rfl⟩
  exact ⟨q j, Set.mem_univ _, by simp only [Pi.sub_apply, comp_apply, eq]⟩

theorem repeatGood :
    open Finset Matrix Module Binary Cap Saturation in
    open scoped Classical in
    open Block Transport in
    ∀ {J L : Type} [Fintype J] [Fintype L] {n : ℕ} (f : J → Bits (Fin (n+1))) (q : L → J)
      (k : ℕ), representatives f q → CyclicTest.good (f ∘ q) k → CyclicTest.good f k := by
  intro J L _ _ n f q k reps good
  rcases good with sparse | laminar
  · left
    apply repeatSparse _ (CyclicTest.derivative n ∘ (f ∘ q)) k _ sparse
    rintro _ ⟨j, rfl⟩
    obtain ⟨l, eq⟩ := reps.2.symm.subset (Set.mem_range_self j)
    exact ⟨l, congrArg (CyclicTest.derivative n) eq⟩
  exact .inr (repeatLaminar f (f ∘ q) k reps.2.symm.subset laminar)

end GroupOptimization.DeltaModularIP.Shared.Exterior

/-! # Bounded artificial inputs and observations with an apex -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Exterior

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Block PairRepair Transport Interpolation

variable {E F M N I J L K : Type} {A B C D X Y Z : Set I} {S : Set E}
    {U V W : Space I} {T : Relations.Rel E M} {x y z : Bits I}
    {m n k r t : ℕ}

def levelTests [Fintype E] [Fintype M] (T : Relations.Rel E M) (a : M) (s w e : ℕ) :=
  ∀ D, chart (domain (dual T)) D →
    ∀ {J : Type} [Fintype J] (q : J → E), Injective q → Set.range q ⊆ D →
    Fintype.card J ≤ s → ∀ C : Set M, C.ncard ≤ w →
      repair (dual (observe (restrictTo (merge a C) T) D q)) e

def levelRows (e : ℕ) := rowBound (12*e+1)

def levelInputs (e : ℕ) := columnBound (levelRows e)

end GroupOptimization.DeltaModularIP.Shared.Exterior

end

/-! # Bounded artificial inputs and observations at a disk -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Exterior

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Block PairRepair Transport Interpolation

variable {E F M N I J L K : Type} {A B C D X Y Z : Set I} {S : Set E}
    {U V W : Space I} {T : Relations.Rel E M} {x y z : Bits I}
    {m n k r t : ℕ}

open CyclicTest

def diskTests [Fintype E] (T : Relations.Rel E (Fin (n+1))) (s w e : ℕ) :=
  ∀ D, chart (domain (dual T)) D →
    ∀ {J : Type} [Fintype J] (q : J → E), Injective q → Set.range q ⊆ D →
    Fintype.card J ≤ s →
    ∀ {m : ℕ} (u : Fin (m+1) ↪o Fin (n+1)), m ≤ w →
    ∀ p, groups u p → within (observe (restrictTo p T) D q) e

end GroupOptimization.DeltaModularIP.Shared.Exterior

end

/-! # The second compression from bounded experiments at the wide cut -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Exterior

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Block PairRepair Transport Interpolation

variable {E F M N I J L K : Type} {A B C D X Y Z : Set I} {S : Set E}
    {U V W : Space I} {T : Relations.Rel E M} {x y z : Bits I}
    {m n k r t : ℕ}

open WallGraph Compass Device GroupOptimization.DeltaModularIP.Shared.Flag

def experiments [Fintype E] {n : ℕ} (a b : E → I) (p : Fin (n+1) → I) (S : Set E)
    (T : Relations.Rel E (Fin (n+1))) (s e : ℕ) :=
  (∃ o, levelTests T o s s e) ∨ (DiskOrder a b S p ∧ diskTests T s s e)

def site [Fintype E] (U : Space E) (S : Set E) (s e : ℕ) :=
  ∃ (I : Type) (_ : Fintype I) (n : ℕ) (a b : E → I) (p : Fin (n+1) → I)
    (T : Relations.Rel E (Fin (n+1))), Pair.Supported (domain T) Sᶜ ∧ translation T ∧
      freeInput T ∧ U = PairRepair.matching (edgeSide a b p S) T ∧ experiments a b p S T s e

def FindSite : Prop :=
  ∀ k : ℕ, ∃ e : ℕ, ∀ s w : ℕ, 1 ≤ w → ∃ r : ℕ,
    ∀ {E : Type} [Fintype E] (W : Space E),
    nonregularity W ≤ k → Displayed (@Spokes) W r →
    ∃ (I : Type) (_ : Fintype I) (Z : Space I) (S : Set I), Compression W Z ∧
      w < branchWidth (project Z S) ∧ w < branchWidth (project Z Sᶜ) ∧ site Z S s e

end GroupOptimization.DeltaModularIP.Shared.Exterior

end

/-! # Observation commutes with specialization and preserves repair bounds -/

namespace GroupOptimization.DeltaModularIP.Shared.Exterior

open Binary Relations Block PairRepair Transport Replication Interpolation
open scoped Classical

theorem commute :
    open Finset Matrix Module Function Cap Saturation in
    ∀ {E J M N : Type} (T : Relations.Rel E M) (D : Set E) (q : J → E) (p : M → N),
      observe (restrictTo p T) D q = restrictTo p (observe T D q) := by
  intro E J M N T D q p
  let f := read (ZMod 2) p
  ext z
  change z ∈ observe (restrictTo p T) D q ↔ boundaryMap J f z ∈ observe T D q
  constructor
  · rintro ⟨x,hx,rfl⟩
    obtain ⟨mem,pin⟩ := mem_cut.mp hx
    refine ⟨boundaryMap E f x,mem_cut.mpr ⟨mem,?_⟩,?_⟩
    · rintro _ ⟨i,hi,rfl⟩
      exact pin _ ⟨i,hi,rfl⟩
    funext i
    cases i <;> rfl
  rintro ⟨x,hx,eq⟩
  obtain ⟨mem,pin⟩ := mem_cut.mp hx
  let y := Sum.elim (phys E M x) (marks J N z)
  have lift : boundaryMap E f y = x := by
    funext i
    cases i with
    | inl i => rfl
    | inr i => exact (congrFun eq (.inr i)).symm
  refine ⟨y,mem_cut.mpr ⟨Submodule.mem_comap.mpr (lift.symm ▸ mem),?_⟩,?_⟩
  · rintro _ ⟨i,hi,rfl⟩
    exact pin _ ⟨i,hi,rfl⟩
  funext i
  cases i with
  | inl i => exact congrFun eq (.inl i)
  | inr i => rfl

variable {E M : Type} [Fintype E] [Fintype M]

/-- Pinning coordinates of the primal frees the same coordinates of the dual,
so observations at those coordinates impose no further constraint. -/
private theorem attainable_dual_cut (T : Relations.Rel E M) (D S : Set E) :
    attainable (dual (center T (Sum.inl '' D))) S = attainable (dual T) (S \ D) := by
  ext z
  constructor
  · rintro ⟨x,hx,rfl⟩
    obtain ⟨mem,pin⟩ := mem_cut.mp hx
    obtain ⟨y,hy,eq⟩ := Mark.PanelDuality.dual_center.mp mem
    refine ⟨y,mem_cut.mpr ⟨hy,?_⟩,funext fun i ↦ eq (.inr i) (by simp)⟩
    rintro _ ⟨i,⟨hi,off⟩,rfl⟩
    exact (eq (.inl i) (by simpa using off)).trans (pin _ ⟨i,hi,rfl⟩)
  rintro ⟨y,hy,rfl⟩
  obtain ⟨mem,pin⟩ := mem_cut.mp hy
  let x := (Sum.inl '' D : Set (E ⊕ M))ᶜ.indicator y
  have eq (i : E ⊕ M) (hi : i ∉ Sum.inl '' D) : y i = x i :=
    (Set.indicator_of_mem hi y).symm
  refine ⟨x,mem_cut.mpr ⟨Mark.PanelDuality.dual_center.mpr ⟨y,mem,eq⟩,?_⟩,
    funext fun i ↦ (eq (.inr i) (by simp)).symm⟩
  rintro _ ⟨i,hi,rfl⟩
  by_cases hit : i ∈ D
  · exact Set.indicator_of_notMem (by simpa using hit) _
  exact (eq (.inl i) (by simpa using hit)).symm.trans (pin _ ⟨i,⟨hi,hit⟩,rfl⟩)

private theorem repair_dual_cut (T : Relations.Rel E M) (D : Set E) (k : ℕ)
    (h : repair (dual T) k) : repair (dual (center T (Sum.inl '' D))) k := by
  obtain ⟨R,even,gen,cost⟩ := h
  refine ⟨dual (center (dual R) (Sum.inl '' D)),?_,?_,?_⟩
  · intro x hx
    obtain ⟨y,hy,eq⟩ := Mark.PanelDuality.dual_center.mp hx
    rw [dual_dual] at hy
    exact (Finset.sum_congr rfl (fun i _ ↦ (eq (.inr i) (by simp)).symm)).trans (even y hy)
  · intro S
    rw [attainable_dual_cut,dual_dual]
    exact gen _
  rw [distance_dual]
  apply (distance_inf_le T (dual R) _).trans
  rwa [← distance_dual T (dual R),dual_dual]

theorem observeVertex :
    open Finset Matrix Module Function Cap Saturation in
    ∀ {E M J : Type} [Fintype E] [Fintype M] [Fintype J] (T : Relations.Rel E M)
      (D : Set E) (q : J → E) (k : ℕ),
      Injective q → repair (dual T) k → repair (dual (observe T D q)) k := by
  intro E M J _ _ _ T D q k inj h
  rw [observe,(minorDual q _ inj).1]
  exact (minorRepair q _ k (repair_dual_cut T Dᶜ k h)).2

theorem observeBoth :
    open Finset Matrix Module Function Cap Saturation in
    ∀ {E J : Type} [Fintype E] [Fintype J] {n : ℕ} (T : Relations.Rel E (Fin (n+1)))
      (D : Set E) (q : J → E) (k : ℕ),
      Injective q → within T k → within (observe T D q) k := by
  intro E J _ _ n T D q k inj h
  rcases h with h | h
  · exact .inl (observeVertex _ _ _ _ inj h)
  right
  apply ((minorBounds q _ (cyclic n) k inj).2 _).1
  obtain ⟨R,even,gen,cost⟩ := h
  have pin : gaps (center T (Sum.inl '' Dᶜ)) (cyclic n) =
      center (gaps T (cyclic n)) (Sum.inl '' Dᶜ) := by
    ext z
    rw [mem_cut]
    constructor
    · rintro ⟨x,hx,rfl⟩
      obtain ⟨mem,zero⟩ := mem_cut.mp hx
      refine ⟨⟨x,mem,rfl⟩,?_⟩
      rintro _ ⟨i,hi,rfl⟩
      exact zero _ ⟨i,hi,rfl⟩
    rintro ⟨⟨x,hx,rfl⟩,zero⟩
    refine ⟨x,mem_cut.mpr ⟨hx,?_⟩,rfl⟩
    rintro _ ⟨i,hi,rfl⟩
    exact zero _ ⟨i,hi,rfl⟩
  rw [pin]
  refine ⟨center R (Sum.inl '' Dᶜ),fun x hx ↦ even x (mem_cut.mp hx).1,?_,
    (distance_inf_le _ R _).trans cost⟩
  intro S
  have g := gen (Dᶜ ∪ S)
  rw [attainable,Set.image_union,cut_union] at g
  exact g

end GroupOptimization.DeltaModularIP.Shared.Exterior
