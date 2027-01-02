import GroupOptimization.DeltaModularIP.Shared.Block.Good

/-! # Binary relations with physical and marked coordinates -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Relations

open Finset Matrix Module Binary Function Block
open scoped Classical

variable {E M I : Type}

abbrev Bits (I : Type) := I → ZMod 2
abbrev Space (I : Type) := Submodule (ZMod 2) (Bits I)
abbrev Rel (E M : Type) := Space (E ⊕ M)

def marks (E M : Type) := Replication.read (ZMod 2) (Sum.inr : M → E ⊕ M)
def phys (E M : Type) := Replication.read (ZMod 2) (Sum.inl : E → E ⊕ M)

def wt (x : Bits I) := (support x).ncard

def live (U : Space I) := {i | ∃ x ∈ U, x i ≠ 0}

def active (T : Rel E M) := {i | ∃ x ∈ T, x (.inr i) ≠ 0}

def light (U : Space M) := {x | x ∈ U ∧ wt x ≤ 2}

def Generated (U : Space M) := U ≤ Submodule.span (ZMod 2) (light U)

def attainable (T : Rel E M) (D : Set E) :=
  (center T (Sum.inl '' D)).map (marks E M)

def PairGen (T : Rel E M) := ∀ D, Generated (attainable T D)

def EvenMarks [Fintype M] (T : Rel E M) := ∀ x ∈ T, ∑ i, x (.inr i) = 0

def Clean (L : Rel E M) := ∀ x ∈ L, x ≠ 0 → 4 ≤ wt (marks E M x)

def Section (U L : Space I) := ∃ S, L = center U S

def Maximum (T : Rel E M) (s r : ℕ) :=
  (∃ L, Section T L ∧ Clean L ∧ finrank (ZMod 2) L = s ∧ (active L).ncard = r) ∧
  ∀ L, Section T L → Clean L → finrank (ZMod 2) L ≤ s ∧
    (finrank (ZMod 2) L = s → (active L).ncard ≤ r)

def Enlarge : Prop :=
  ∀ {E M : Type} [Fintype E] [Fintype M] (T : Rel E M) (s r : ℕ),
    EvenMarks T → Maximum T s r →
    ∃ W, T ≤ W ∧ finrank (ZMod 2) W ≤ finrank (ZMod 2) T + 3*r ∧ PairGen W

end GroupOptimization.DeltaModularIP.Shared.Relations

end

/-! # Grouped sections and codes with minimum weight four -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Relations

open Finset Matrix Module Binary Function Block
open scoped Classical

variable {E M I : Type}

def pair (a b : M) : Bits M := Pi.single a 1 + Pi.single b 1

variable [Fintype M]

def parity (S : Set M) : Bits M →ₗ[ZMod 2] ZMod 2 where
  toFun z := ∑ a ∈ S.toFinset, z a
  map_add' x y := by simp [sum_add_distrib]
  map_smul' a x := by simp [mul_sum]

def collapse (g : M → I) : Bits M →ₗ[ZMod 2] Bits I :=
  LinearMap.pi fun i ↦ parity (fiber g i)

def codeMap (E : Type) (g : M → I) := (collapse g).comp (marks E M)

structure Grouped [Fintype I] (T L : Rel E M) (s r : ℕ) (g : M → I) (C : Space I) : Prop where
  sectioned : Section T L
  count : Fintype.card I = r
  cover : ∀ i, ∃ a ∈ active L, g a = i
  rank : finrank (ZMod 2) C = s
  full : ∀ i, ∃ c ∈ C, c i ≠ 0
  weight : ∀ c ∈ C, c ≠ 0 → 4 ≤ wt c
  inj : Set.InjOn (marks E M) (L : Set (Bits (E ⊕ M)))
  range : ∀ z : Bits M, (∃ x ∈ L, marks E M x = z) ↔ support z ⊆ active L ∧ collapse g z ∈ C

def Reps (L : Rel E M) (g : M → I) (f : I → M) :=
  (∀ i, f i ∈ active L) ∧ LeftInverse g f

def restricted (L : Rel E M) (D : Set M) : Rel E M := center L (Sum.inr '' Dᶜ)

def MaxGroup (T L : Rel E M) (s r : ℕ) :=
  ∀ {K : Type} [Fintype K] (L' : Rel E M) (g' : M → K) (C' : Space K),
    Grouped T L' s r g' C' → (active L').ncard ≤ (active L).ncard

end GroupOptimization.DeltaModularIP.Shared.Relations

end

/-! # Separating the part carrying new marks -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Relations

open Finset Matrix Module Binary Function Block
open scoped Classical

variable {I : Type}

def carrying (U : Space I) (F : Set I) :=
  {x | Pair.Elementary U x ∧ (support x ∩ F).Nonempty}

def region (U : Space I) (F : Set I) := ⋃ x ∈ carrying U F, support x

end GroupOptimization.DeltaModularIP.Shared.Relations

end

/-! # One-dimensional extensions of a grouped section -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Relations

open Finset Matrix Module Binary Function Block
open scoped Classical

variable {E M I : Type}

def bump (U : Space I) (v : Bits I) := U ⊔ Submodule.span (ZMod 2) {v}

def OneMore (T L : Rel E M) (y : Bits (E ⊕ M)) :=
  y ∈ T ∧ y ∉ L ∧ Section T (bump L y)

end GroupOptimization.DeltaModularIP.Shared.Relations

end

/-! # Reduction to a section using every marked coordinate -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Relations

open Finset Matrix Module Binary Function Block
open scoped Classical

variable {E M : Type}

def Faithful (T : Rel E M) := Set.InjOn (phys E M) (T : Set (Bits (E ⊕ M)))

def Repaired (T : Rel E M) (k : ℕ) : Prop :=
  ∃ W, T ≤ W ∧ finrank (ZMod 2) W ≤ finrank (ZMod 2) T + k ∧ PairGen W

def FullEnlarge : Prop :=
  ∀ {E M I : Type} [Fintype E] [Fintype M] [Fintype I]
    (T L : Rel E M) (s r : ℕ) (g : M → I) (C : Space I), EvenMarks T → Faithful T →
    Maximum T s r → 0 < s → Grouped T L s r g C → active L = Set.univ →
    Repaired T (3*r)

def ActiveEnlarge : Prop :=
  ∀ {E M I : Type} [Fintype E] [Fintype M] [Fintype I]
    (T L : Rel E M) (s r : ℕ) (g : M → I) (C : Space I), EvenMarks T → Faithful T →
    Maximum T s r → 0 < s → Grouped T L s r g C → active L = active T →
    Repaired T (3*r)

def FaithfulEnlarge : Prop :=
  ∀ {E M : Type} [Fintype E] [Fintype M] (T : Rel E M) (s r : ℕ),
    EvenMarks T → Faithful T → Maximum T s r → Repaired T (3*r)

end GroupOptimization.DeltaModularIP.Shared.Relations

end

/-! # Physical evaluations on grouped sections -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Relations

open Finset Matrix Module Binary Function Block
open scoped Classical

variable {E M I : Type}

def proper (g : M → I) (i : I) (F : Set M) :=
  F.Nonempty ∧ F ⊂ fiber g i

def Swaps (L : Rel E M) (a b : M) (x : Bits (E ⊕ M)) :=
  x ∈ L ∧ marks E M x = pair a b

def Detects (L : Rel E M) (d : E) (a b : M) :=
  ∃ x, Swaps L a b x ∧ x (.inl d) ≠ 0

variable [Fintype M]

def Pure (L : Rel E M) (g : M → I) (d : E) :=
  ∀ x ∈ L, codeMap E g x = 0 → x (.inl d) = 0

def Reads (L : Rel E M) (d : E) (F : Set M) :=
  ∀ x ∈ L, x (.inl d) = parity F (marks E M x)

def Literal (L : Rel E M) (g : M → I) (d : E) (i : I) (F : Set M) :=
  proper g i F ∧ Reads L d F

end GroupOptimization.DeltaModularIP.Shared.Relations

end

/-! # Transferring a proper subset between groups -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Relations

open Finset Matrix Module Binary Function Block
open scoped Classical

variable {E M I : Type}

def transfer (g : M → I) (F : Set M) (j : I) (a : M) := if a ∈ F then j else g a

def pivot (L : Rel E M) (y : Bits (E ⊕ M)) (d : E) :=
  center (bump L y) {Sum.inl d}

def rest (L : Rel E M) := {d : E | ∀ x ∈ L, x (.inl d) = 0}

variable [Fintype M]

def residual (d : E) (F : Set M) : Bits (E ⊕ M) →ₗ[ZMod 2] ZMod 2 :=
  LinearMap.proj (.inl d) + (parity F).comp (marks E M)

def pureSet (L : Rel E M) (g : M → I) := {d | Pure L g d ∧ d ∉ rest L}

end GroupOptimization.DeltaModularIP.Shared.Relations

end

/-! # Tracking literal readings through a transfer -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Relations

open Finset Matrix Module Binary Function Block
open scoped Classical

variable {E M I : Type}

def divides (g : M → I) (F : Set M) (i : I) :=
  ∃ a ∈ F, ∃ b ∉ F, g a = i ∧ g b = i

def thin (g : M → I) (F : Set M) := ∀ i j, divides g F i → divides g F j → i = j

def changeSet (G F : Set M) (t : ZMod 2) := if t = 0 then G else symmDiff G F

def Typed (L : Rel E M) [Fintype M] (g : M → I) (d : E) (F : Set M) :=
  Reads L d F ∧ (F = ∅ ∨ ∃ i, proper g i F)

end GroupOptimization.DeltaModularIP.Shared.Relations

end

/-! # Eliminating repeated copies of mark subsets -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Relations

open Finset Matrix Module Binary Function Block
open scoped Classical

variable {K X D J : Type}

/-- Coordinates outside S are pinned. Only copies in A must agree. -/
def signals (B : Space K) (q : Bits K →ₗ[ZMod 2] Bits X) (h : Bits K →ₗ[ZMod 2] Bits D)
    (p : D → J) (S : Set X) (A : Set D) : Space J where
  carrier := {z | ∃ x ∈ B, support (q x) ⊆ S ∧ ∀ d ∈ A, h x d = z (p d)}
  zero_mem' := ⟨0,B.zero_mem,by simp,by simp⟩
  add_mem' := by
    rintro u v ⟨x,hx,sx,ex⟩ ⟨y,hy,sy,ey⟩
    refine ⟨x+y,B.add_mem hx hy,?_,fun d hd ↦ by simp [ex d hd,ey d hd]⟩
    intro i hi
    by_contra n
    have xi : q x i = 0 := by_contra fun nz ↦ n (sx nz)
    have yi : q y i = 0 := by_contra fun nz ↦ n (sy nz)
    exact hi (by simp [xi,yi])
  smul_mem' := by
    rintro a u ⟨x,hx,sx,ex⟩
    refine ⟨a • x,B.smul_mem a hx,?_,fun d hd ↦ by simp [ex d hd]⟩
    intro i hi
    by_contra n
    have xi : q x i = 0 := by_contra fun nz ↦ n (sx nz)
    exact hi (by simp [xi])

structure Testbed (B : Space K) (q : Bits K →ₗ[ZMod 2] Bits X)
    (h : Bits K →ₗ[ZMod 2] Bits D) (p : D → J) : Prop where
  onto : Surjective p
  zero : ∀ x ∈ B, q x = 0 → h x = 0
  fewer : ∀ S A, A ≠ Set.univ → Generated (signals B q h p S A)

structure Isolated (B : Space K) (q : Bits K →ₗ[ZMod 2] Bits X)
    (h : Bits K →ₗ[ZMod 2] Bits D) (p : D → J) (v : Bits K) (z : Bits J) : Prop where
  mem : v ∈ B
  read : ∀ d, h v d = z (p d)
  heavy : 3 ≤ wt z
  line : ∀ x ∈ B, support (q x) ⊆ support (q v) → ∀ t : Bits J,
    (∀ d, h x d = t (p d)) → q x = 0 ∨ q x = q v

end GroupOptimization.DeltaModularIP.Shared.Relations

end

/-! # Thin readings after transfer

Every original group has a mark outside both sets. Such a mark stays
in that group and is absent from the changed reading, so every group
met by the changed reading is divided by it.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Relations

open Block Function

namespace ThinTransfer

variable {M I : Type} {g : M → I} {i k : I} {F G : Set M}

theorem outside (surj : Surjective g) (p : proper g i F) (q : proper g k G)
    (lam : F ⊆ G ∨ G ⊆ F ∨ Disjoint F G) (ne : G ≠ fiber g i \ F) (l : I) :
    ∃ b, g b = l ∧ b ∉ F ∧ b ∉ G := by
  by_cases li : l = i
  · subst l
    obtain ⟨b,hb,nb⟩ := Set.not_subset.mp p.2.2
    by_cases ik : i = k
    · subst k
      rcases lam with sub|sub|dis
      · obtain ⟨a,ha,na⟩ := Set.not_subset.mp q.2.2
        exact ⟨a,ha,fun h ↦ na (sub h),na⟩
      · exact ⟨b,hb,nb,fun h ↦ nb (sub h)⟩
      have strict : ¬ fiber g i \ F ⊆ G := by
        intro cover
        exact ne (Set.Subset.antisymm
          (fun _ h ↦ ⟨q.2.1 h,Set.disjoint_right.mp dis h⟩) cover)
      obtain ⟨a,⟨ha,off⟩,out⟩ := Set.not_subset.mp strict
      exact ⟨a,ha,off,out⟩
    exact ⟨b,hb,nb,fun h ↦ ik ((show g b = i from hb).symm.trans (q.2.1 h))⟩
  by_cases lk : l = k
  · subst l
    obtain ⟨b,hb,nb⟩ := Set.not_subset.mp q.2.2
    exact ⟨b,hb,fun h ↦ li ((show g b = k from hb).symm.trans (p.2.1 h)),nb⟩
  obtain ⟨b,hb⟩ := surj l
  exact ⟨b,hb,fun h ↦ li (hb.symm.trans (p.2.1 h)),fun h ↦ lk (hb.symm.trans (q.2.1 h))⟩

theorem single (h : thin g F) (miss : ∀ j, ∃ b ∉ F, g b = j) :
    F = ∅ ∨ ∃ i, proper g i F := by
  rcases F.eq_empty_or_nonempty with empty|⟨a,ha⟩
  · exact .inl empty
  have split (x) (hx : x ∈ F) : divides g F (g x) := by
    obtain ⟨b,hb,eq⟩ := miss (g x)
    exact ⟨x,hx,b,hb,rfl,eq⟩
  obtain ⟨b,hb,eq⟩ := miss (g a)
  exact .inr ⟨g a,⟨a,ha⟩,fun _ hx ↦ h _ _ (split _ hx) (split _ ha),fun sub ↦ hb (sub eq)⟩

end ThinTransfer

theorem thinTransfer :
    open Finset Matrix Module Binary in
    open scoped Classical in
    ∀ {M I : Type} (g : M → I) (i j k : I) (F G : Set M) (t : ZMod 2),
      Surjective g → proper g i F → proper g k G → (F ⊆ G ∨ G ⊆ F ∨ Disjoint F G) →
      G ≠ fiber g i \ F → thin (transfer g F j) (changeSet G F t) →
      changeSet G F t = ∅ ∨ ∃ l, proper (transfer g F j) l (changeSet G F t) := by
  intro M I g i j k F G t surj p q lam ne h
  refine ThinTransfer.single h fun l ↦ ?_
  obtain ⟨b,eq,hF,hG⟩ := ThinTransfer.outside surj p q lam ne l
  refine ⟨b,?_,(ite_eq_right hF).trans eq⟩
  unfold changeSet
  split
  · exact hG
  exact fun hit ↦ hit.elim (fun u ↦ hG u.1) (fun v ↦ hF v.1)

end GroupOptimization.DeltaModularIP.Shared.Relations

/-! # A cut separating marks from pure positions -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Relations

open Finset Matrix Module Binary Function Block
open scoped Classical

variable {E M I : Type}

def pinned (T : Rel E M) (D : Set E) : Rel E M :=
  center T (Sum.inl '' D)

def Isolates (T : Rel E M) (D R : Set E) :=
  ∀ x ∈ pinned T D, (∀ e ∈ R, x (.inl e) = 0) → x = 0

def Separates (T : Rel E M) (R : Set E) (b : ℕ) :=
  ∃ S : Set (E ⊕ M), Set.range Sum.inr ⊆ S ∧ Disjoint S (Sum.inl '' R) ∧ cutOrder T S ≤ b

variable [Fintype M] [Fintype I]

def MinimalPure (T L : Rel E M) (s r : ℕ) (g : M → I) (C : Space I) :=
  ∀ L' g', Grouped T L' s r g' C → active L' = Set.univ →
    (pureSet L g).ncard ≤ (pureSet L' g').ncard

def Stable (T L : Rel E M) (g : M → I) (D : Set E) :=
  ∀ d ∈ D, ∀ i F, Literal L g d i F → (¬ ∃ e, Literal L g e i (fiber g i \ F)) →
    ∀ x ∈ pinned T (D ∩ rest L), residual d F x = 0

end GroupOptimization.DeltaModularIP.Shared.Relations

end

/-! # Physical tests with arbitrary mark adjustments -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Relations

open Finset Matrix Module Binary Function Block
open scoped Classical

variable {E M I : Type} [Fintype M]

/-- Z pins exterior positions. D pins proper readings with their specified types. -/
def tests (T : Rel E M) (D Z : Set E) (P : E → Set M) : Space M where
  carrier := {z | ∃ x ∈ pinned T Z, ∀ d ∈ D, residual d (P d) x = parity (P d) z}
  zero_mem' := ⟨0,Submodule.zero_mem _,by simp⟩
  add_mem' := by
    rintro u v ⟨x,hx,ex⟩ ⟨y,hy,ey⟩
    exact ⟨x+y,Submodule.add_mem _ hx hy,fun d hd ↦ by rw [map_add,map_add,ex d hd,ey d hd]⟩
  smul_mem' := by
    rintro a u ⟨x,hx,ex⟩
    exact ⟨a • x,Submodule.smul_mem _ a hx,fun d hd ↦ by rw [map_smul,map_smul,ex d hd]⟩

def Valid (L : Rel E M) (g : M → I) (D Z : Set E) (P : E → Set M) :=
  Z ⊆ rest L ∧ ∀ d ∈ D, ∃ i, Literal L g d i (P d)

def Paired (g : M → I) (D : Set E) (P : E → Set M) :=
  ∀ d ∈ D, ∀ i, proper g i (P d) → ∃ e ∈ D, P e = fiber g i \ P d

variable [Fintype I]

def Smaller (T : Rel E M) (s r : ℕ) (C : Space I) (n : ℕ) :=
  ∀ L g, Grouped T L s r g C → active L = Set.univ →
    ∀ D Z P, Valid L g D Z P → D.ncard < n → Generated (tests T D Z P)

end GroupOptimization.DeltaModularIP.Shared.Relations

end

/-! # Pins and disjoint subset sums on the marks -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Relations

open Finset Matrix Module Binary Function Block
open scoped Classical

variable {J M : Type}

def Blocks (P : J → Set M) :=
  (∀ j, (P j).Nonempty) ∧ ∀ i j, i ≠ j → Disjoint (P i) (P j)

def sums [Fintype M] (P : J → Set M) : Bits M →ₗ[ZMod 2] Bits J :=
  LinearMap.pi fun j ↦ parity (P j)

end GroupOptimization.DeltaModularIP.Shared.Relations

end

/-! # Lists indexed by distinct proper readings -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Relations

open Finset Matrix Module Binary Function Block
open scoped Classical

variable {E M : Type}

def listMap (P : E → Set M) (D : Set E) (d : D) : ↥(P '' D) :=
  ⟨P d,Set.mem_image_of_mem P d.property⟩

def listed [Fintype M] (P : E → Set M) (D : Set E) :
    Bits (E ⊕ M) →ₗ[ZMod 2] Bits D :=
  LinearMap.pi fun d ↦ residual d.val (P d)

end GroupOptimization.DeltaModularIP.Shared.Relations

end

/-! # Opening a fully grouped section away from its pure positions -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Relations

open Finset Matrix Module Binary Function Block
open scoped Classical

variable {E M I : Type} [Fintype M]

def pattern (P : E → Set M) : Bits M →ₗ[ZMod 2] Bits (E ⊕ M) :=
  LinearMap.pi (Sum.elim (fun d ↦ parity (P d)) (fun a ↦ LinearMap.proj a))

def opened (T : Rel E M) (P : E → Set M) := T ⊔ LinearMap.range (pattern P)

def Readings (L : Rel E M) (g : M → I) (P : E → Set M) :=
  ∀ d ∉ pureSet L g, Typed L g d (P d)

end GroupOptimization.DeltaModularIP.Shared.Relations

end

/-! # Starting with singleton groups and maximizing active support -/

namespace GroupOptimization.DeltaModularIP.Shared.Relations

open Function Finset Module
open scoped Classical

variable {E M : Type} [Fintype E] [Fintype M] {T H : Rel E M} {s r : ℕ}

private theorem mark_inj (clean : Clean H) :
    Set.InjOn (marks E M) (H : Set (Bits (E ⊕ M))) := by
  intro x hx y hy eq
  by_contra ne
  have h := clean (x-y) (H.sub_mem hx hy) (sub_ne_zero.mpr ne)
  rw [map_sub,eq,sub_self] at h
  simp [wt] at h

private theorem inhabited_active (clean : Clean H) (pos : 0 < finrank (ZMod 2) H) :
    Nonempty ↥(active H) := by
  have ne : H ≠ ⊥ := by
    intro h
    subst H
    exact pos.ne (by simp)
  obtain ⟨x,hx,nz⟩ := Submodule.exists_mem_ne_zero_of_ne_bot ne
  have live : marks E M x ≠ marks E M 0 := fun h ↦ nz (mark_inj clean hx H.zero_mem h)
  rw [map_zero] at live
  obtain ⟨a,ha⟩ := Function.ne_iff.mp live
  exact ⟨⟨a,x,hx,ha⟩⟩

omit [Fintype E] in
private theorem read_active {g : M → ↥(active H)} (inv : LeftInverse g Subtype.val)
    {z : Bits M} (hz : support z ⊆ active H) (i : active H) :
    collapse g z i = z i.val := by
  change ∑ a ∈ (Block.fiber g i).toFinset, z a = z i.val
  rw [sum_eq_single_of_mem i.val (Set.mem_toFinset.mpr (inv i))]
  intro a ha ne
  by_contra nz
  let j : active H := ⟨a,hz nz⟩
  have h : g j.val = i := Set.mem_toFinset.mp ha
  exact ne (congrArg Subtype.val ((inv j).symm.trans h))

private theorem initial (sec : Section T H) (clean : Clean H)
    (rank : finrank (ZMod 2) H = s) (size : (active H).ncard = r) (pos : 0 < s) :
    ∃ (g : M → active H) (C : Space (active H)), Grouped T H s r g C := by
  have := inhabited_active clean (rank.symm ▸ pos)
  let g := invFun (Subtype.val : active H → M)
  have inv : LeftInverse g Subtype.val := leftInverse_invFun Subtype.val_injective
  have supp (x) (hx : x ∈ H) : support (marks E M x) ⊆ active H :=
    fun _ h ↦ ⟨x,hx,h⟩
  have recover {z w : Bits M} (hz : support z ⊆ active H) (hw : support w ⊆ active H)
      (eq : collapse g z = collapse g w) : z = w := by
    funext a
    by_cases ha : a ∈ active H
    · let i : active H := ⟨a,ha⟩
      exact (read_active inv hz i).symm.trans ((congrFun eq i).trans (read_active inv hw i))
    exact (not_ne_iff.mp fun h ↦ ha (hz h)).trans (not_ne_iff.mp fun h ↦ ha (hw h)).symm
  refine ⟨g,H.map (codeMap E g),sec,?_,fun i ↦ ⟨i.val,i.property,inv i⟩,?_,?_,?_,
    mark_inj clean,?_⟩
  · rwa [← Nat.card_eq_fintype_card,Nat.card_coe_set_eq]
  · have inj : Injective ((codeMap E g).comp H.subtype) := by
      intro x y eq
      exact Subtype.ext (mark_inj clean x.property y.property
        (recover (supp _ x.property) (supp _ y.property) eq))
    have h := LinearMap.finrank_range_of_inj inj
    rwa [LinearMap.range_comp,Submodule.range_subtype,rank] at h
  · intro i
    obtain ⟨x,hx,nz⟩ := i.property
    refine ⟨_,⟨x,hx,rfl⟩,?_⟩
    exact (read_active inv (supp _ hx) i).symm ▸ nz
  · rintro _ ⟨x,hx,rfl⟩ nz
    have nx : x ≠ 0 := by
      rintro rfl
      exact nz (map_zero _)
    have eq : Subtype.val '' support (codeMap E g x) = support (marks E M x) := by
      ext a
      constructor
      · rintro ⟨i,hi,rfl⟩
        change marks E M x i.val ≠ 0
        rw [← read_active inv (supp _ hx) i]
        exact hi
      intro h
      let i : active H := ⟨a,supp x hx h⟩
      refine ⟨i,?_,rfl⟩
      change collapse g (marks E M x) i ≠ 0
      rw [read_active inv (supp _ hx)]
      exact h
    have h := clean x hx nx
    rwa [wt,← eq,Set.ncard_image_of_injective _ Subtype.val_injective] at h
  · intro z
    constructor
    · rintro ⟨x,hx,rfl⟩
      exact ⟨supp x hx,x,hx,rfl⟩
    rintro ⟨hz,x,hx,eq⟩
    exact ⟨x,hx,recover (supp _ hx) hz eq⟩

theorem chooseGroups :
    open Matrix Binary Block in
    ∀ {E M : Type} [Fintype E] [Fintype M] (T : Rel E M) (s r : ℕ), Maximum T s r →
      0 < s → ∃ (I : Type) (_ : Fintype I) (L : Rel E M) (g : M → I) (C : Space I),
        Grouped T L s r g C ∧ MaxGroup T L s r := by
  intro E M _ _ T s r mx pos
  obtain ⟨H,sec,clean,rank,size⟩ := mx.1
  obtain ⟨g,C,start⟩ := initial sec clean rank size pos
  let feasible := univ.filter fun S : Set M ↦
    ∃ (I : Type) (_ : Fintype I) (L : Rel E M) (f : M → I) (V : Space I),
      Grouped T L s r f V ∧ active L = S
  have ne : feasible.Nonempty :=
    ⟨active H,mem_filter.mpr ⟨mem_univ _,active H,inferInstance,H,g,C,start,rfl⟩⟩
  obtain ⟨S,hs,best⟩ := feasible.exists_max_image Set.ncard ne
  obtain ⟨I,inst,L,f,V,groups,rfl⟩ := (mem_filter.mp hs).2
  refine ⟨I,inst,L,f,V,groups,?_⟩
  intro J _ L' f' V' groups'
  exact best _ (mem_filter.mpr ⟨mem_univ _,J,inferInstance,L',f',V',groups',rfl⟩)

end GroupOptimization.DeltaModularIP.Shared.Relations
