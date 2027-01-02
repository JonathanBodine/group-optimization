import GroupOptimization.DeltaModularIP.Shared.Block.Good

/-! # Representing the three boundary directions in an order-two block -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Wing

open Finset Matrix Module Binary Function Block
open scoped Classical

variable {ι C : Type} (U : Submodule (ZMod 2) (ι → ZMod 2))

/-- On U, a linear form is determined by its shore if it vanishes on
words zero there. U will typically be a cleared center. -/
def Reads (D : Set ι) (g : (ι → ZMod 2) →ₗ[ZMod 2] (ZMod 2)) : Prop :=
  ∀ x ∈ U, (∀ i ∈ D, x i = 0) → g x = 0

/-- Every nonzero form determined by D occurs among the coordinates in A. -/
def Shows (D A : Set ι) : Prop :=
  ∀ g, Reads U D g → (∃ x ∈ U, g x ≠ 0) → ∃ i ∈ A, ∀ x ∈ U, x i = g x

/-- The pair-sum version is convenient for pivoting. -/
def Sums (D A : Set ι) : Prop :=
  ∀ i ∈ D, ∀ j ∈ D, (∃ x ∈ U, x i ≠ x j) →
    ∃ k ∈ A, ∀ x ∈ U, x k = x i + x j

/-- A wing has positive private rank. -/
def Active (D : Set ι) : Prop :=
  3 ≤ Nat.card D ∧ cutOrder U D = 2 ∧ 0 < finrank (ZMod 2) (sectionSpace U D)

/-- Fibers not used as wings are empty or singletons. Larger wings
must expose all their own directions. A triple may use a supplier
anywhere on the cleared center. -/
structure System (P : Set ι → Prop) (p : ι → C) (I : Set ι) : Prop where
  parts : Partition U P 2 p
  pins : Pivots U p I
  wings : ∀ c, let D := fiber p c
               2 ≤ Nat.card D → Active U D ∧ Shows (center U I) D Set.univ ∧
                 (4 ≤ Nat.card D → Shows (center U I) D D)

def Exposure : Prop :=
  ∀ {ι : Type} [Fintype ι] (B : Submodule (ZMod 2) (ι → ZMod 2)) (D : Set ι),
    ThreeConnected B → Active B D → 4 ≤ Nat.card D →
    ∃ J, J ⊆ D ∧ Private B D J ∧ Shows (center B J) D D

def OrderTwo : Prop :=
  ∀ {ι : Type} [Fintype ι] (B : Submodule (ZMod 2) (ι → ZMod 2)) (P : Set ι → Prop),
    ThreeConnected B → Flag.Tangle B 2 P →
    ∃ (p : ι → ι) (I : Set ι), System B P p I ∧
      ∀ R, Simplifies (center B I) R → 4 ≤ Nat.card R →
        InternalFour (project (center B I) R)

end GroupOptimization.DeltaModularIP.Shared.Wing

end

/-! # Augmenting a projection by its three boundary directions -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Wing

open Finset Matrix Module Binary Function Block
open scoped Classical

variable {ι C : Type}

abbrev Ports (ι : Type) := Fin 3 → ((ι → ZMod 2) →ₗ[ZMod 2] (ZMod 2))

def mark (D : Set ι) (g : Ports ι) :
    (ι → ZMod 2) →ₗ[ZMod 2] (D ⊕ Fin 3 → ZMod 2) where
  toFun x := Sum.elim (restrictCoords (ZMod 2) D x) (fun i ↦ g i x)
  map_add' x y := by ext i; cases i <;> simp
  map_smul' a x := by ext i; cases i <;> simp

variable (U : Submodule (ZMod 2) (ι → ZMod 2))

/-- On the projected space the three bits have the private section
as their common kernel. Their image is the entire binary even plane. -/
structure Boundary (D : Set ι) (g : Ports ι) : Prop where
  kernel : ∀ x ∈ U, (∀ i, g i x = 0) ↔ restrictCoords (ZMod 2) D x ∈ sectionSpace U D
  triangle : Triangle (U.map (mark D g)) Sum.inr

def Augments (D : Set ι) : Prop :=
  ∃ g, Boundary U D g ∧ Regular (U.map (mark D g))

def BadWing (D : Set ι) : Prop := cutOrder U D = 2 ∧ ¬ Augments U D

end GroupOptimization.DeltaModularIP.Shared.Wing

end

/-! # Concentrating designated wings by a maximal free family -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Wing

open Finset Matrix Module Binary Function Block
open scoped Classical

variable {C : Type} [Fintype C]

/-- Conditions on the cuts that respect a partition into small blocks
of order at most two. L is an inclusive order budget. -/
structure Family (r : Finset C → ℕ) (P : Finset C → Prop) (L : ℕ) : Prop where
  empty : r ∅ = 0
  comp : ∀ S, r Sᶜ = r S
  submod : ∀ S T, r (S ∪ T) + r (S ∩ T) ≤ r S + r T
  orient : ∀ S, r S ≤ L → (P S ↔ ¬ P Sᶜ)
  bot : P ∅
  single : ∀ i, r {i} ≤ 2 ∧ P {i}
  down : ∀ S T, r S ≤ L → P S → T ⊆ S → r T ≤ L → P T
  join : ∀ S T, r S ≤ L → P S → r T ≤ L → P T → r (S ∪ T) ≤ L → P (S ∪ T)

def Linked (r : Finset C → ℕ) (T : Finset C) : Prop :=
  ∀ S, 2 * min (T ∩ S).card (T \ S).card ≤ r S

/-- A small union Y together with disjoint groups outside Y. Each
group raises the order of Y by exactly one. -/
structure Groups (r : Finset C → ℕ) (P : Finset C → Prop)
    (M Y : Finset C) (F : Finset (Finset C)) : Prop where
  small : P Y
  separate : ∀ A ∈ F, Disjoint Y A
  disjoint : ∀ A ∈ F, ∀ B ∈ F, A ≠ B → Disjoint A B
  tight : ∀ A ∈ F, P (Y ∪ A) ∧ r (Y ∪ A) = r Y + 1
  cover : ∀ c ∈ M, c ∉ Y → ∃ A ∈ F, c ∈ A

def order {ι : Type} (U : Submodule (ZMod 2) (ι → ZMod 2)) (p : ι → C)
    (S : Finset C) := cutOrder U (region p S)

/-- The marked-block assertion needed by order-two restoration. -/
def MarkBound : Prop :=
  ∀ k a : ℕ, ∃ b : ℕ, ∀ {ι C : Type} [Fintype ι] [Fintype C]
    (B : Submodule (ZMod 2) (ι → ZMod 2)) (P : Set ι → Prop)
    (p : ι → C) (I : Set ι) (M : Finset C),
      ThreeConnected B → Flag.nonregularity B ≤ k → System B P p I →
      regularDistance (center B I) ≤ a →
      (∀ c ∈ M, BadWing B (fiber p c)) → Linked (order B p) M → M.card ≤ b

end GroupOptimization.DeltaModularIP.Shared.Wing

end

/-! # Concentrating marked wings

A maximal free family either gives enough linked marks or lies inside a
small cut Y of order below twice the target. Each remaining mark can be
included for one extra unit of order. Submodularity makes the maximal
such extensions disjoint outside Y.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Wing

open Finset
open scoped Classical

namespace Concentration

variable {C : Type} [Fintype C] {r : Finset C → ℕ} {P : Finset C → Prop}
    {L : ℕ} {Q T Y : Finset C}

def Free (r : Finset C → ℕ) (P : Finset C → Prop) (L : ℕ) (Q : Finset C) : Prop :=
  ∀ S, r S ≤ L → P S → 2 * (Q ∩ S).card ≤ r S

theorem extend (G : Finset C → Prop) {S : Finset C} (good : G S) :
    ∃ T, S ⊆ T ∧ G T ∧ ∀ W, T ⊆ W → G W → W = T := by
  let F := univ.filter fun T ↦ S ⊆ T ∧ G T
  have ne : F.Nonempty := ⟨S,by simp [F,good]⟩
  obtain ⟨T,ht,best⟩ := F.exists_max_image card ne
  obtain ⟨sub,h⟩ := (mem_filter.mp ht).2
  refine ⟨T,sub,h,fun W tw hw ↦ ?_⟩
  exact (eq_of_subset_of_card_le tw
    (best W (mem_filter.mpr ⟨mem_univ _,sub.trans tw,hw⟩))).symm

theorem linked (h : Family r P L) (free : Free r P L Q) (sub : T ⊆ Q)
    (size : 2 * T.card ≤ L) : Linked r T := by
  intro S
  have bound (A : Finset C) (ha : r A ≤ L) (pa : P A) :
      2 * (T ∩ A).card ≤ r A := by
    have le : T ∩ A ⊆ Q ∩ A := fun _ hx ↦
      mem_inter.mpr ⟨sub (mem_inter.mp hx).1,(mem_inter.mp hx).2⟩
    exact (Nat.mul_le_mul_left _ (card_le_card le)).trans (free A ha pa)
  by_cases low : r S ≤ L
  · by_cases small : P S
    · have := bound S low small
      omega
    have other : P Sᶜ := by_contra fun no ↦ small ((h.orient S low).mpr no)
    have right := bound Sᶜ (by rw [h.comp]; exact low) other
    rw [h.comp,show T ∩ Sᶜ = T \ S by ext; simp] at right
    omega
  have := card_le_card (inter_subset_left (s₁ := T) (s₂ := S))
  omega

theorem small_union (h : Family r P L) (size : 2 * Q.card ≤ L) :
    P Q ∧ r Q ≤ 2 * Q.card := by
  induction Q using Finset.induction_on with
  | empty => exact ⟨h.bot,by simp [h.empty]⟩
  | @insert c Q hc ih =>
    rw [card_insert_of_notMem hc] at size ⊢
    obtain ⟨small,order⟩ := ih (by omega)
    obtain ⟨one,pc⟩ := h.single c
    have sub := h.submod {c} Q
    rw [singleton_union] at sub
    refine ⟨?_,by omega⟩
    rw [← singleton_union]
    exact h.join _ _ (by omega) pc (by omega) small (by rw [singleton_union]; omega)

/-- A small cut is maximal when every strict small enlargement raises its order. -/
def MaxCut (r : Finset C → ℕ) (P : Finset C → Prop) (Y : Finset C) : Prop :=
  ∀ Z, Y ⊆ Z → P Z → r Z ≤ r Y → Z = Y

theorem maximize (S : Finset C) (t : ℕ) (small : P S) (order : r S ≤ t) :
    ∃ Y, S ⊆ Y ∧ P Y ∧ r Y ≤ t ∧ MaxCut r P Y := by
  obtain ⟨Y,sub,⟨hy,le⟩,best⟩ := extend (fun W ↦ P W ∧ r W ≤ t) (S := S) ⟨small,order⟩
  exact ⟨Y,sub,hy,le,fun Z sz pz rz ↦ best Z sz ⟨pz,rz.trans le⟩⟩

structure Extension (r : Finset C → ℕ) (P : Finset C → Prop) (Y A : Finset C) : Prop where
  sub : Y ⊆ A
  small : P A
  order : r A = r Y + 1
  maximal : MaxCut r P A

theorem enlarge (h : Family r P L) (free : Free r P L Q)
    (sub : Q ⊆ Y) (small : P Y) (le : r Y ≤ 2 * Q.card)
    (best : MaxCut r P Y) (budget : 4 * (Q.card + 1) ≤ L)
    {c : C} (out : c ∉ Y) (fail : ¬ Free r P L (insert c Q)) :
    ∃ A, Extension r P Y A ∧ c ∈ A := by
  unfold Free at fail
  push Not at fail
  obtain ⟨S,ls,ps,low⟩ := fail
  have cs : c ∈ S := by
    by_contra away
    rw [show insert c Q ∩ S = Q ∩ S by ext; simp; grind] at low
    exact (free S ls ps).not_gt low
  have cq : c ∉ Q := fun hc ↦ out (sub hc)
  rw [show insert c Q ∩ S = insert c (Q ∩ S) by ext; simp; grind,
    card_insert_of_notMem (by simp [cq])] at low
  have card := card_le_card (show Q ∩ S ⊆ Q from inter_subset_left)
  have sm := h.submod Y S
  have li : r (Y ∩ S) ≤ L := by omega
  have lu : r (Y ∪ S) ≤ L := by omega
  have pi := h.down Y _ (by omega) small inter_subset_left li
  have pu := h.join Y S (by omega) small ls ps lu
  have lower := free (Y ∩ S) li pi
  rw [← inter_assoc, inter_eq_left.mpr sub] at lower
  obtain ⟨A,sa,pa,ra,maxA⟩ := maximize (r := r) (Y ∪ S) (r Y + 1) pu (by omega)
  have ya := (subset_union_left (s₂ := S)).trans sa
  have ca : c ∈ A := sa (mem_union_right _ cs)
  have strict : ¬ r A ≤ r Y := fun no ↦ out ((best A ya pa no) ▸ ca)
  exact ⟨A,⟨ya,pa,by omega,maxA⟩,ca⟩

theorem overlap (h : Family r P L) (best : MaxCut r P Y) (budget : 2 * (r Y + 1) ≤ L)
    {A B : Finset C} (a : Extension r P Y A) (b : Extension r P Y B)
    {c : C} (ca : c ∈ A) (cb : c ∈ B) (out : c ∉ Y) : A = B := by
  have := a.order
  have := b.order
  have := h.submod A B
  have pi := h.down A (A ∩ B) (by omega) a.small inter_subset_left (by omega)
  have pu := h.join A B (by omega) a.small (by omega) b.small (by omega)
  have lower : ¬ r (A ∩ B) ≤ r Y := by
    intro low
    have eq := best _ (subset_inter a.sub b.sub) pi low
    exact out (eq ▸ mem_inter.mpr ⟨ca,cb⟩)
  have left := a.maximal _ subset_union_left pu (by omega)
  have right := b.maximal _ subset_union_right pu (by omega)
  exact left.symm.trans right

theorem groups {M : Finset C} (h : Family r P L) (small : P Y) (best : MaxCut r P Y)
    (budget : 2 * (r Y + 1) ≤ L)
    (cover : ∀ c ∈ M, c ∉ Y → ∃ A, Extension r P Y A ∧ c ∈ A) :
    ∃ F, Groups r P M Y F := by
  let F := (univ.filter (Extension r P Y)).image fun A ↦ A \ Y
  have mem (T : Finset C) : T ∈ F ↔ ∃ A, Extension r P Y A ∧ A \ Y = T := by
    simp [F]
  refine ⟨F,small,?_,?_,?_,?_⟩
  · intro T ht
    obtain ⟨A,_,rfl⟩ := (mem T).mp ht
    exact disjoint_left.mpr fun _ hy ha ↦ (mem_sdiff.mp ha).2 hy
  · intro T ht W hw diff
    obtain ⟨A,a,rfl⟩ := (mem T).mp ht
    obtain ⟨B,b,rfl⟩ := (mem W).mp hw
    refine disjoint_left.mpr fun c ct cw ↦ ?_
    obtain ⟨ca,out⟩ := mem_sdiff.mp ct
    exact diff (congrArg (fun S ↦ S \ Y) (overlap h best budget a b ca (mem_sdiff.mp cw).1 out))
  · intro T ht
    obtain ⟨A,a,rfl⟩ := (mem T).mp ht
    rw [union_sdiff_of_subset a.sub]
    exact ⟨a.small,a.order⟩
  intro c cm out
  obtain ⟨A,a,ca⟩ := cover c cm out
  exact ⟨A \ Y,(mem _).mpr ⟨A,a,rfl⟩,mem_sdiff.mpr ⟨ca,out⟩⟩

end Concentration

open Concentration

theorem concentrate :
    open Matrix Module Binary Function Block in
    ∀ {C : Type} [Fintype C] (r : Finset C → ℕ) (P : Finset C → Prop)
      (M : Finset C) (n L : ℕ), 1 ≤ n → 4 * n ≤ L → Family r P L →
        (∃ T : Finset C, T ⊆ M ∧ T.card = n ∧ Linked r T) ∨
        ∃ Y F, r Y < 2 * n ∧ Groups r P M Y F := by
  intro C _ r P M n L _ large h
  have empty : Free r P L ∅ := by intro S _ _; simp
  obtain ⟨Q,_,⟨sub,free⟩,best⟩ := extend (fun T ↦ T ⊆ M ∧ Free r P L T)
    (S := ∅) ⟨empty_subset _,empty⟩
  by_cases enough : n ≤ Q.card
  · obtain ⟨T,ts,size⟩ := exists_subset_card_eq enough
    exact Or.inl ⟨T,ts.trans sub,size,linked h free ts (by omega)⟩
  obtain ⟨small,order⟩ := small_union (Q := Q) h (by omega)
  obtain ⟨Y,sy,py,ry,maxY⟩ := maximize Q _ small order
  have cover (c : C) (cm : c ∈ M) (out : c ∉ Y) : ∃ A, Extension r P Y A ∧ c ∈ A := by
    apply enlarge h free sy py ry maxY (by omega) out
    intro more
    have eq := best (insert c Q) (subset_insert _ _) ⟨insert_subset cm sub,more⟩
    exact out (sy (eq ▸ mem_insert_self c Q))
  obtain ⟨F,g⟩ := groups h py maxY (by omega) cover
  exact Or.inr ⟨Y,F,by omega,g⟩

end GroupOptimization.DeltaModularIP.Shared.Wing

/-! # Copies of triangle readings on the original labels -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Wing

open Finset Matrix Module Binary Function Block
open scoped Classical

variable {ι C : Type}

/-- The form depends only on D, including outside the feasible space. -/
def Local (D : Set ι) (g : Ports ι) : Prop :=
  ∀ x y : ι → ZMod 2, (∀ i ∈ D, x i = y i) → ∀ j, g j x = g j y

def GoodPorts (U : Submodule (ZMod 2) (ι → ZMod 2)) (D : Set ι) (g : Ports ι) : Prop :=
  Boundary U D g ∧ Local D g ∧ Regular (U.map (mark D g))

def packetMap (g : C → Ports ι) :
    (ι → ZMod 2) →ₗ[ZMod 2] (ι ⊕ C × Fin 3 → ZMod 2) where
  toFun x := Sum.elim x (fun cj ↦ g cj.1 cj.2 x)
  map_add' x y := by ext i; cases i <;> simp
  map_smul' a x := by ext i; cases i <;> simp

def packet (B : Submodule (ZMod 2) (ι → ZMod 2)) (g : C → Ports ι) :=
  B.map (packetMap g)

/-- Chopping can restrict a projection or enlarge a section. The
original private words and boundary readings still suffice. -/
def Between (B W : Submodule (ZMod 2) (ι → ZMod 2)) (D : Set ι) : Prop :=
  project W D ≤ project B D ∧ sectionSpace B D ≤ sectionSpace W D

end GroupOptimization.DeltaModularIP.Shared.Wing

end

/-! # Localizing triangle readings and finding copies in the center

Factor the three readings through the block projection. Clearing the
private slots of this block preserves the readings by the boundary
kernel identity. Clearing the remaining slots leaves the projection
unchanged, so each marker is still nonzero on the center.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Wing

open Block Binary
open scoped Classical

theorem localize :
    open Finset Matrix Module Function in
    ∀ {ι : Type} [Fintype ι] (B : Submodule (ZMod 2) (ι → ZMod 2)) (D : Set ι),
      Augments B D → ∃ g, GoodPorts B D g := by
  rintro ι _ B D ⟨g,hg,reg⟩
  let f : (ι → ZMod 2) →ₗ[ZMod 2] (Fin 3 → ZMod 2) := LinearMap.pi g
  have kill (x) (hx : x ∈ B) (zero : restrictCoords (ZMod 2) D x = 0) : f x = 0 := by
    exact funext ((hg.kernel x hx).mpr (by rw [zero]; exact Submodule.zero_mem _))
  obtain ⟨u,hu⟩ := Pair.CellMinor.factor kill
  let F := u.comp (restrictCoords (ZMod 2) D)
  let l : Ports ι := fun j ↦ (LinearMap.proj j).comp F
  have same (x) (hx : x ∈ B) (j) : l j x = g j x := congrFun (hu x hx) j
  have eq (x) (hx : x ∈ B) : mark D l x = mark D g x := by
    funext i
    cases i with
    | inl => rfl
    | inr j => exact same x hx j
  have image : B.map (mark D l) = B.map (mark D g) := by
    ext y
    constructor
    · rintro ⟨x,hx,rfl⟩
      exact ⟨x,hx,(eq x hx).symm⟩
    rintro ⟨x,hx,rfl⟩
    exact ⟨x,hx,eq x hx⟩
  refine ⟨l,⟨fun x hx ↦ ?_,by rw [image]; exact hg.triangle⟩,?_,by rw [image]; exact reg⟩
  · simp_rw [same x hx]
    exact hg.kernel x hx
  intro x y he j
  have restricted : restrictCoords (ZMod 2) D x = restrictCoords (ZMod 2) D y :=
    funext fun i ↦ he i i.property
  exact congrFun (congrArg u restricted) j

namespace CopyPorts

variable {ι C : Type} {B : Submodule (ZMod 2) (ι → ZMod 2)} {D I : Set ι}
    {g : Ports ι} {p : ι → C}

theorem live (b : Boundary B D g) (j : Fin 3) : ∃ x ∈ B, g j x = 1 := by
  obtain ⟨_,⟨x,hx,rfl⟩,x₀,_,x₂⟩ := (b.triangle.2 1 0 1).mpr (add_zero _).symm
  obtain ⟨_,⟨y,hy,rfl⟩,_,y₁,_⟩ := (b.triangle.2 0 1 1).mpr (zero_add _).symm
  fin_cases j
  · exact ⟨x,hx,x₀⟩
  · exact ⟨y,hy,y₁⟩
  exact ⟨x,hx,x₂⟩

theorem live_center [Fintype C] (hp : Pivots B p I) (hd : Whole p D)
    (b : Boundary B D g) (loc : Local D g) (j : Fin 3) :
    ∃ x ∈ center B I, g j x ≠ 0 := by
  obtain ⟨x,hx,one⟩ := live b j
  obtain ⟨z,hz,supp,eq⟩ := hp.clear_on hd x
  have privateWord : restrictCoords (ZMod 2) D z ∈ sectionSpace B D := by
    refine mem_sectionSpace.mpr ⟨z,hz,?_,rfl⟩
    exact funext fun i ↦ show z i = 0 from by_contra fun h ↦ i.property (supp h)
  have zero := (b.kernel z hz).mpr privateWord j
  have cleared : restrictCoords (ZMod 2) D (x - z) ∈ project (center B I) D := by
    rw [hp.project_center hd]
    refine ⟨mem_project.mpr ⟨_,B.sub_mem hx hz,rfl⟩,LinearMap.mem_ker.mpr ?_⟩
    exact funext fun i ↦ sub_eq_zero.mpr (eq _ i.property).symm
  obtain ⟨y,hy,read⟩ := mem_project.mp cleared
  have same := loc y (x - z) (fun i hi ↦ congrFun read ⟨i,hi⟩) j
  exact ⟨y,hy,by rw [same,map_sub,one,zero,sub_zero]; exact one_ne_zero⟩

end CopyPorts

theorem copyPorts :
    open Finset Matrix Module Function in
    ∀ {ι C : Type} [Fintype ι] [Fintype C] (B : Submodule (ZMod 2) (ι → ZMod 2))
      (p : ι → C) (P : Set ι → Prop) (T : Finset C) (I : Set ι) (g : ↥T → Ports ι),
      System B P p I → (∀ c : ↥T, 2 ≤ Nat.card (fiber p c.val)) →
      (∀ c : ↥T, GoodPorts B (fiber p c.val) (g c)) →
      ∃ r : (↥T × Fin 3) → ι, ∀ x ∈ center B I, ∀ c : ↥T, ∀ j,
        x (r (c,j)) = g c j x := by
  intro ι C _ _ B p P T I g sys large good
  have witness (c : ↥T) (j : Fin 3) :
      ∃ i, ∀ x ∈ center B I, x i = g c j x := by
    have whole : Whole p (fiber p c.val) := fun _ _ eq hi ↦ eq.symm.trans hi
    obtain ⟨boundary,loc,_⟩ := good c
    have read : Reads (center B I) (fiber p c.val) (g c j) := fun x _ h ↦
      (loc x 0 h j).trans (map_zero _)
    obtain ⟨i,_,hi⟩ := (sys.wings c.val (large c)).2.1 _ read
      (CopyPorts.live_center sys.pins whole boundary loc j)
    exact ⟨i,hi⟩
  choose r hr using witness
  exact ⟨fun cj ↦ r cj.1 cj.2,fun x hx c j ↦ hr c j x hx⟩

end GroupOptimization.DeltaModularIP.Shared.Wing

/-! # Selecting groups to pin after deleting a small shore -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Wing

open Finset Matrix Module Binary Function Block
open scoped Classical

variable {ι C : Type}

def rankOn (B : Submodule (ZMod 2) (ι → ZMod 2)) (p : ι → C) (S : Finset C) :=
  finrank (ZMod 2) (project B (region p S))

def packed (F : Finset (Finset C)) := F.biUnion id

/-- The selected union absorbs the marginal rank losses of
the remaining groups against the deleted set Y. -/
def Absorbs (r : Finset C → ℕ) (Y Z : Finset C) (F : Finset (Finset C)) : Prop :=
  ∀ A ∈ F, r (A ∪ Z) + r Y ≤ r (A ∪ Y) + r Z

/-- B with Z pinned and Y deleted, keeping zero labels in both places. -/
def chop (B : Submodule (ZMod 2) (ι → ZMod 2)) (Y Z : Set ι) :=
  keep (center B Z) Yᶜ

def smallBudget (n : ℕ) := 10 * (2 * n + 2) ^ 2

end GroupOptimization.DeltaModularIP.Shared.Wing

end

/-! # Changing private bases inside a wing -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Wing

open Finset Matrix Module Binary Function Block
open scoped Classical

variable {ι : Type}

/-- Only rows indexed by slots are used. Each is an original supported
word, normalized to read the identity on the chosen slots. -/
structure Chart (U : Submodule (ZMod 2) (ι → ZMod 2)) (D : Set ι) where
  slots : Set ι
  inside : slots ⊆ D
  basis : Private U D slots
  row : ι → ι → ZMod 2
  mem : ∀ i ∈ slots, row i ∈ U
  supp : ∀ i ∈ slots, support (row i) ⊆ D
  entry : ∀ i ∈ slots, ∀ j ∈ slots, row i j = if i = j then 1 else 0

variable {U : Submodule (ZMod 2) (ι → ZMod 2)} {D : Set ι}

def Chart.space (P : Chart U D) := center U P.slots

def Chart.Live (P : Chart U D) (e : ι) : Prop :=
  ∃ x ∈ P.space, x e ≠ 0

def Chart.Swap (P Q : Chart U D) (i e : ι) : Prop :=
  Q.slots = insert e (P.slots \ {i}) ∧ Q.row e = P.row i ∧
  (∀ j ∈ P.slots, j ≠ i → Q.row j = P.row j + P.row j e • P.row i) ∧
  (∀ x ∈ P.space, x + x e • P.row i ∈ Q.space) ∧
  (∀ y ∈ Q.space, ∃ x ∈ P.space, y = x + x e • P.row i)

end GroupOptimization.DeltaModularIP.Shared.Wing

end

/-! # Two live classes and zero-column paths -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Wing

open Finset Matrix Module Binary Function Block
open scoped Classical

variable {ι : Type} {U : Submodule (ZMod 2) (ι → ZMod 2)} {D : Set ι}

/-- On the cleared space each of I and J has a common reading.
These readings attain all pairs and the rest of D reads zero. -/
structure Classes (P : Chart U D) (I J : Set ι) : Prop where
  left : I ⊆ D
  right : J ⊆ D
  disjoint : Disjoint I J
  first : I.Nonempty
  second : J.Nonempty
  values : ∀ x ∈ P.space, ∃ a b : ZMod 2,
    ∀ i ∈ D, x i = if i ∈ I then a else if i ∈ J then b else 0
  attain : ∀ a b : ZMod 2, ∃ x ∈ P.space, (∀ i ∈ I, x i = a) ∧ (∀ j ∈ J, x j = b)

def Hits (P : Chart U D) (i : ι) (J : Set ι) : Prop := ∃ j ∈ J, P.row i j = 1

def Mixed (P : Chart U D) (i : ι) (I : Set ι) : Prop :=
  ∃ j ∈ I, ∃ k ∈ I, P.row i j ≠ P.row i k

/-- A step uses a zero column shared by consecutive private rows. -/
def Step (P : Chart U D) (I J : Set ι) (i j : ι) : Prop :=
  i ∈ P.slots ∧ j ∈ P.slots ∧ ∃ e ∈ D, e ∉ I ∧ e ∉ J ∧
    P.row i e = 1 ∧ P.row j e = 1

def Source (P : Chart U D) (I J : Set ι) (i : ι) : Prop :=
  ∃ j ∈ P.slots, Mixed P j I ∧ Relation.ReflTransGen (Step P I J) j i

def Unexposed (B : Submodule (ZMod 2) (ι → ZMod 2)) (X : Set ι) : Prop :=
  ∀ P : Chart B X, ¬ Shows P.space X X

end GroupOptimization.DeltaModularIP.Shared.Wing

end

/-! # Private words and exterior readings of an active triple

Three-connectivity rules out a nonzero word supported on two points.
Thus the private direction of a triple is its all-ones word. An exterior
reading kills this word, leaving only the three possible pair sums.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Wing

open Module Binary Function Block
open scoped Classical

variable {ι : Type} [Fintype ι] {U B : Submodule (ZMod 2) (ι → ZMod 2)} {D : Set ι}

namespace Triple

theorem no_pair (hc : ThreeConnected U) {S : Set ι} (size : Nat.card S = 2)
    {x : ι → ZMod 2} (hx : x ∈ U) (hs : support x ⊆ S) : x = 0 := by
  have total := Set.ncard_add_ncard_compl S
  rw [← Nat.card_coe_set_eq,← Nat.card_coe_set_eq,Nat.card_eq_fintype_card (α := ι)] at total
  have := hc.1
  have := hc.2 S
  have := cutOrder_add_finrank_sectionSpace U S
  have upper := (project U S).finrank_le
  rw [finrank_pi, ← Nat.card_eq_fintype_card] at upper
  have bot : sectionSpace U S = ⊥ := Submodule.finrank_eq_zero.mp (by omega)
  have pin : restrictCoords (ZMod 2) Sᶜ x = 0 :=
    funext fun i ↦ show x i = 0 from by_contra fun h ↦ i.property (hs h)
  have h : restrictCoords (ZMod 2) S x ∈ sectionSpace U S :=
    mem_sectionSpace.mpr ⟨x,hx,pin,rfl⟩
  rw [bot,Submodule.mem_bot] at h
  funext i
  by_cases hi : i ∈ S
  · exact congrFun h ⟨i,hi⟩
  exact congrFun pin ⟨i,hi⟩

theorem ranks (ha : Active U D) (hn : Nat.card D = 3) :
    project U D = ⊤ ∧ finrank (ZMod 2) (sectionSpace U D) = 1 := by
  have := cutOrder_add_finrank_sectionSpace U D
  have := ha.2.1
  have := ha.2.2
  have upper := (project U D).finrank_le
  rw [finrank_pi, ← Nat.card_eq_fintype_card] at upper
  refine ⟨Submodule.eq_of_le_of_finrank_eq le_top ?_,by omega⟩
  rw [finrank_top, finrank_pi, ← Nat.card_eq_fintype_card]
  omega

end Triple

theorem triple_section (hc : ThreeConnected U) (ha : Active U D) (hn : Nat.card D = 3) :
    project U D = ⊤ ∧ sectionSpace U D = Submodule.span (ZMod 2) {(1 : D → ZMod 2)} := by
  obtain ⟨top,rank⟩ := Triple.ranks ha hn
  have nonzero : sectionSpace U D ≠ ⊥ := by
    intro h
    rw [h,finrank_bot] at rank
    contradiction
  obtain ⟨z,hz,ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot nonzero
  have ones : z = 1 := by
    obtain ⟨x,hx,pin,rfl⟩ := mem_sectionSpace.mp hz
    funext i
    apply (by decide : ∀ a : ZMod 2, a ≠ 0 → a = 1)
    intro h
    have size : Nat.card ↥(D \ {i.val}) = 2 := by
      rw [Nat.card_coe_set_eq,Set.ncard_sdiff_singleton_of_mem i.property,
        ← Nat.card_coe_set_eq,hn]
    have supp : support x ⊆ D \ {i.val} := by
      intro j hj
      refine ⟨by_contra fun off ↦ hj (congrFun pin ⟨j,off⟩),?_⟩
      rintro (rfl : j = i.val)
      exact hj h
    exact ne (by rw [Triple.no_pair hc size hx supp,map_zero])
  rw [← ones]
  refine ⟨top, Eq.symm (Submodule.eq_of_le_of_finrank_eq
    (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hz)) ?_)⟩
  rw [finrank_span_singleton ne,rank]

theorem triple_pin (hc : ThreeConnected U) (ha : Active U D) (hn : Nat.card D = 3)
    (i : ι) (hi : i ∈ D) : Private U D {i} := by
  intro x
  have mem : (1 : D → ZMod 2) ∈ sectionSpace U D := by
    rw [(triple_section hc ha hn).2]
    exact Submodule.subset_span (Set.mem_singleton _)
  obtain ⟨z,hz,pin,one⟩ := mem_sectionSpace.mp mem
  have onD (j : ι) (hj : j ∈ D) : z j = 1 := congrFun one ⟨j,hj⟩
  have offD (j : ι) (hj : j ∉ D) : z j = 0 := congrFun pin ⟨j,hj⟩
  refine ⟨x i • z,⟨U.smul_mem _ hz,?_,?_⟩,?_⟩
  · intro j hj
    by_contra off
    exact hj (by simp [offD j off])
  · rintro j ⟨_,rfl : j = i⟩
    simp [onD j hi]
  rintro w ⟨hw,supp,val⟩
  have wmem : restrictCoords (ZMod 2) D w ∈ sectionSpace U D :=
    mem_sectionSpace.mpr ⟨w, hw, funext fun j ↦ show w j = 0 from
      by_contra fun h ↦ j.property (supp h), rfl⟩
  rw [(triple_section hc ha hn).2] at wmem
  obtain ⟨a,eq⟩ := Submodule.mem_span_singleton.mp wmem
  have const (j : ι) (hj : j ∈ D) : w j = a := by
    simpa using (congrFun eq ⟨j,hj⟩).symm
  have ai := (const i hi).symm.trans (val i ⟨hi,rfl⟩)
  funext j
  by_cases hj : j ∈ D
  · simp [onD j hj,const j hj,ai]
  have zero : w j = 0 := by_contra fun h ↦ hj (supp h)
  simp [zero,offD j hj]

namespace Triple

omit [Fintype ι] in
theorem failed_sum {i j k : ι} (live : ∃ x ∈ B, x k ≠ 0)
    (fail : ¬ ∀ x ∈ B, x k = x i + x j) :
    ∃ x ∈ B, x k = 1 ∧ x i = x j := by
  obtain ⟨a,ha,ne⟩ := live
  have one : a k = 1 := (by decide : ∀ v : ZMod 2, v ≠ 0 → v = 1) _ ne
  by_cases eq : a i = a j
  · exact ⟨a,ha,one,eq⟩
  push Not at fail
  obtain ⟨x,hx,bad⟩ := fail
  by_cases zero : x k = 0
  · refine ⟨a + x,B.add_mem ha hx,by simp [one,zero],?_⟩
    rw [zero] at bad
    exact (by decide : ∀ a b c d : ZMod 2, a ≠ b → 0 ≠ c + d → a + c = b + d)
      _ _ _ _ eq bad
  exact ⟨x,hx,(by decide : ∀ v : ZMod 2, v ≠ 0 → v = 1) _ zero,
    (by decide : ∀ a b c : ZMod 2, a ≠ 0 → a ≠ b + c → b = c) _ _ _ zero bad⟩

omit [Fintype ι] in
theorem witness {i j l k : ι} (live : ∃ x ∈ B, x k ≠ 0)
    (h1 : D.indicator (1 : ι → ZMod 2) ∈ B) (hk : k ∉ D)
    (read : Reads B D (LinearMap.proj k)) (shape : D = {i,j,l})
    (fail : ¬ ∀ x ∈ B, x k = x j + x l) :
    ∃ x ∈ B, x k = 1 ∧ x i = 1 ∧ x j = 0 ∧ x l = 0 := by
  obtain ⟨y,hy,yk,eq⟩ := failed_sum live fail
  let x := y - y j • D.indicator (1 : ι → ZMod 2)
  have hx := B.sub_mem hy (B.smul_mem (y j) h1)
  have xk : x k = 1 := by simp [x,hk,yk]
  have xj : x j = 0 := by simp [x,shape]
  have xl : x l = 0 := by simp [x,shape,eq]
  refine ⟨x,hx,xk,?_,xj,xl⟩
  apply (by decide : ∀ a : ZMod 2, a ≠ 0 → a = 1)
  intro xi
  apply one_ne_zero (xk.symm.trans (read x hx ?_))
  rw [shape]
  simp [xi,xj,xl]

end Triple

theorem pair_reading (hn : Nat.card D = 3) (h1 : D.indicator (1 : ι → ZMod 2) ∈ B)
    (k : ι) (hk : k ∉ D) (hread : Reads B D (LinearMap.proj k))
    (hlive : ∃ x ∈ B, x k ≠ 0) :
    ∃ i j l : ι, D = {i,j,l} ∧ i ≠ j ∧ i ≠ l ∧ j ≠ l ∧ ∀ x ∈ B, x k = x j + x l := by
  rw [Nat.card_coe_set_eq] at hn
  obtain ⟨i,j,l,ij,il,jl,shape⟩ := Set.ncard_eq_three.mp hn
  have shape' : D = {j,i,l} := by rw [shape,Set.insert_comm]
  have shape'' : D = {l,i,j} := by rw [shape]; ext; simp; tauto
  by_cases a : ∀ x ∈ B, x k = x j + x l
  · exact ⟨i,j,l,shape,ij,il,jl,a⟩
  by_cases b : ∀ x ∈ B, x k = x i + x l
  · exact ⟨j,i,l,shape',ij.symm,jl,il,b⟩
  refine ⟨l,i,j,shape'',il.symm,jl.symm,ij,?_⟩
  by_contra c
  obtain ⟨x,hx,xk,xi,xj,xl⟩ := Triple.witness hlive h1 hk hread shape a
  obtain ⟨y,hy,yk,yj,yi,yl⟩ := Triple.witness hlive h1 hk hread shape' b
  obtain ⟨z,hz,zk,zl,zi,zj⟩ := Triple.witness hlive h1 hk hread shape'' c
  let w := x + y + z - D.indicator (1 : ι → ZMod 2)
  have hw : w ∈ B := B.sub_mem (B.add_mem (B.add_mem hx hy) hz) h1
  have wk : w k = 0 := by
    apply hread w hw
    rw [shape]
    simp [w,shape,xi,xj,xl,yi,yj,yl,zi,zj,zl]
  simp [w,hk,xk,yk,zk] at wk
  exact (by decide : (1 : ZMod 2) + 1 + 1 ≠ 0) wk

end GroupOptimization.DeltaModularIP.Shared.Wing

/-! # Pivoting along a shortest path of zero columns

If the initial mixed row meets a later step column, the path can skip
straight to that step. Otherwise exchanging the first step column into
the basis preserves the remaining path and moves the mixed row one
step closer to the other class.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Wing

namespace Path

variable {ι : Type} {U : Submodule (ZMod 2) (ι → ZMod 2)} {D I J : Set ι}
    {P Q : Chart U D} {i e t : ι}

/-- A path of exactly n steps ending at a row that hits J. -/
def Escape (P : Chart U D) (I J : Set ι) : ℕ → ι → Prop
  | 0, i => Hits P i J
  | n+1, i => ∃ t, Step P I J i t ∧ Escape P I J n t

theorem prepend (h : Relation.ReflTransGen (Step P I J) i t) :
    ∀ n, Escape P I J n t → ∃ m, Escape P I J m i := by
  induction h with
  | refl => exact fun n hn ↦ ⟨n,hn⟩
  | tail _ step ih => exact fun n hn ↦ ih (n+1) ⟨_,step,hn⟩

theorem sameClasses (swap : P.Swap Q i e) (cl : Classes P I J)
    (he : e ∈ D) (left : e ∉ I) (right : e ∉ J) : Classes Q I J := by
  have zero (x) (hx : x ∈ P.space) : x e = 0 := by
    obtain ⟨a,b,eq⟩ := cl.values x hx
    simpa [left,right] using eq e he
  have eq : P.space = Q.space := by
    ext x
    constructor
    · intro hx
      simpa [zero _ hx] using swap.2.2.2.1 x hx
    intro hx
    obtain ⟨y,hy,rfl⟩ := swap.2.2.2.2 x hx
    simpa [zero _ hy] using hy
  refine ⟨cl.left,cl.right,cl.disjoint,cl.first,cl.second,?_,?_⟩
  · rw [← eq]
    exact cl.values
  rw [← eq]
  exact cl.attain

theorem kept (swap : P.Swap Q i e) (ht : t ∈ P.slots) (ne : t ≠ i) : t ∈ Q.slots := by
  rw [swap.1]
  exact .inr ⟨ht,ne⟩

theorem move (swap : P.Swap Q i e) (ht : t ∈ P.slots) (ne : t ≠ i)
    (hit : P.row t e = 1) (mix : Mixed P i I) (flat : ¬ Mixed P t I) : Mixed Q t I := by
  obtain ⟨j,hj,k,hk,diff⟩ := mix
  have same : P.row t j = P.row t k := by_contra fun bad ↦ flat ⟨j,hj,k,hk,bad⟩
  refine ⟨j,hj,k,hk,?_⟩
  rw [swap.2.2.1 t ht ne,hit,one_smul,Pi.add_apply,Pi.add_apply,same]
  exact fun eq ↦ diff (add_left_cancel eq)

/-- A shorter suffix survives the pivot. Any step affected by elimination
would supply a shortcut from the original pivot row. -/
theorem carry (swap : P.Swap Q i e) (hi : i ∈ P.slots)
    (n : ℕ) (short : ∀ m ≤ n, ¬ Escape P I J m i) (ht : t ∈ P.slots)
    (path : Escape P I J n t) : Escape Q I J n t := by
  have zero (z) (nz : P.row i z ≠ 1) : P.row i z = 0 :=
    (by decide : ∀ a : ZMod 2, a ≠ 1 → a = 0) _ nz
  have preserve (s) (hs : s ∈ P.slots) (ne : s ≠ i) (z) (hz : P.row i z = 0) :
      Q.row s z = P.row s z := by
    simp [swap.2.2.1 s hs ne,hz]
  induction n generalizing t with
  | zero =>
    have ne : t ≠ i := fun eq ↦ short 0 le_rfl (eq ▸ path)
    obtain ⟨j,hj,hit⟩ := path
    have hz := zero j (fun h ↦ short 0 le_rfl ⟨j,hj,h⟩)
    exact ⟨j,hj,(preserve t ht ne j hz).trans hit⟩
  | succ n ih =>
    obtain ⟨s,⟨_,hs,z,hz,left,right,a,b⟩,rest⟩ := path
    have miss := zero z (fun h ↦ short (n+1) le_rfl
      ⟨s,⟨hi,hs,z,hz,left,right,h,b⟩,rest⟩)
    have nt : t ≠ i := by rintro rfl; exact zero_ne_one (miss.symm.trans a)
    have ns : s ≠ i := by rintro rfl; exact zero_ne_one (miss.symm.trans b)
    exact ⟨s,⟨kept swap ht nt,kept swap hs ns,z,hz,left,right,
      (preserve t ht nt z miss).trans a,(preserve s hs ns z miss).trans b⟩,
      ih (fun m hm ↦ short m (Nat.le_succ_of_le hm)) hs rest⟩

theorem impossible [Fintype ι] (ex : (
    open Finset Matrix Module Binary Function Block in
    open scoped Classical in
    ∀ {ι : Type} (B : Submodule (ZMod 2) (ι → ZMod 2)) (S : Set ι) (P : Chart B S)
      (i e : ι), i ∈ P.slots → e ∈ S → e ∉ P.slots → P.row i e = 1 →
      ∃ Q, P.Swap Q i e)) (nm : (
    open Finset Matrix Module Binary Function Block in
    open scoped Classical in
    ∀ {ι : Type} [Fintype ι] (B : Submodule (ZMod 2) (ι → ZMod 2)) (X : Set ι)
      (P : Chart B X) (I J : Set ι), cutOrder B X = 2 → Unexposed B X →
        Classes P I J → ∀ i ∈ P.slots, Mixed P i I → ¬ Hits P i J))
    (order : Binary.cutOrder U D = 2) (un : Unexposed U D) (n : ℕ)
    (cl : Classes P I J) (hi : i ∈ P.slots) (mix : Mixed P i I) :
    ¬ Escape P I J n i := by
  induction n using Nat.strong_induction_on generalizing P i with
  | ind n ih =>
    cases n with
    | zero => exact nm U D P I J order un cl i hi mix
    | succ n =>
      intro path
      obtain ⟨t,⟨_,ht,e,he,left,right,a,b⟩,rest⟩ := path
      have ne : t ≠ i := fun eq ↦ ih n (Nat.lt_succ_self n) cl hi mix (eq ▸ rest)
      have flat : ¬ Mixed P t I := fun h ↦ ih n (Nat.lt_succ_self n) cl ht h rest
      have out : e ∉ P.slots := by
        intro slot
        have same : t = e := by
          by_contra bad
          simp [P.entry t ht e slot,bad] at b
        subst e
        simp [P.entry i hi t slot,Ne.symm ne] at a
      obtain ⟨Q,swap⟩ := ex U D P i e hi he out a
      exact ih n (Nat.lt_succ_self n) (sameClasses swap cl he left right)
        (kept swap ht ne) (move swap ht ne b mix flat)
        (carry swap hi n (fun m hm ↦ ih m (Nat.lt_succ_of_le hm) cl hi mix) ht rest)

end Path

theorem noPath_of_exchange (ex : (
    open Finset Matrix Module Binary Function Block in
    open scoped Classical in
    ∀ {ι : Type} (B : Submodule (ZMod 2) (ι → ZMod 2)) (S : Set ι) (P : Chart B S)
      (i e : ι), i ∈ P.slots → e ∈ S → e ∉ P.slots → P.row i e = 1 →
      ∃ Q, P.Swap Q i e)) (nm : (
    open Finset Matrix Module Binary Function Block in
    open scoped Classical in
    ∀ {ι : Type} [Fintype ι] (B : Submodule (ZMod 2) (ι → ZMod 2)) (X : Set ι)
      (P : Chart B X) (I J : Set ι), cutOrder B X = 2 → Unexposed B X →
        Classes P I J → ∀ i ∈ P.slots, Mixed P i I → ¬ Hits P i J)) :
    open Finset Matrix Module Binary Function Block in
    open scoped Classical in
    ∀ {ι : Type} [Fintype ι] (B : Submodule (ZMod 2) (ι → ZMod 2)) (X : Set ι)
      (P : Chart B X) (I J : Set ι), cutOrder B X = 2 → Unexposed B X →
        Classes P I J → ∀ i ∈ P.slots, Source P I J i → ¬ Hits P i J := by
  rintro ι _ U D P I J order un cl t _ ⟨i,hi,mix,path⟩ hit
  obtain ⟨n,escape⟩ := Path.prepend path 0 hit
  exact Path.impossible ex nm order un n cl hi mix escape

end GroupOptimization.DeltaModularIP.Shared.Wing

/-! # Lifting a violating cut of a simplified center

A gain in private rank on each side forces both sides to be larger
than their order. Three-connectivity forces order two. Equality of the
two cut orders then forces equality in both projection rank bounds.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Wing

open Binary Module Block
open scoped Classical

theorem violating {ι : Type} [Fintype ι] {B : Submodule (ZMod 2) (ι → ZMod 2)}
    (h : ¬ InternalFour B) (h4 : 4 ≤ Nat.card ι) :
    ∃ A : Set ι, cutOrder B A ≤ 2 ∧ 2 ^ cutOrder B A ≤ Nat.card A ∧
      2 ^ cutOrder B A ≤ Nat.card ↥(Aᶜ : Set ι) := by
  rw [Nat.card_eq_fintype_card] at h4
  by_contra bad
  apply h
  refine ⟨h4,fun A ↦ ⟨?_,?_⟩⟩
  · by_contra! low
    rw [lt_min_iff,lt_min_iff] at low
    have small := low.1
    refine bad ⟨A,small.le,?_,?_⟩ <;>
      interval_cases t : cutOrder B A <;> simp only [pow_zero,pow_one] <;> omega
  intro large large'
  by_contra! low
  have exp := Nat.pow_le_pow_right (n := 2) (by decide)
    (show cutOrder B A ≤ 2 by omega)
  exact bad ⟨A,by omega,exp.trans large,exp.trans large'⟩

namespace Cut

variable {ι : Type} [Fintype ι] {U : Submodule (ZMod 2) (ι → ZMod 2)}
    {R X : Set ι} {A : Set R}

theorem bigger (pos : 0 < finrank (ZMod 2) (sectionSpace U X)) :
    cutOrder U X < Nat.card X := by
  have rank := (project U X).finrank_le
  rw [finrank_pi] at rank
  rw [Nat.card_eq_fintype_card]
  have := cutOrder_add_finrank_sectionSpace U X
  omega

/-- When the ranks are equal, zero on the lifted shore also forces zero
on each label of the original simplified shore. -/
theorem reverse (hd : Determines U A X)
    (eq : finrank (ZMod 2) (project U X) =
      finrank (ZMod 2) (project (project U R) A)) :
    ∀ j ∈ A, Reads U X (LinearMap.proj j.val) := by
  let f := (restrictCoords (ZMod 2) A).comp (restrictCoords (ZMod 2) R)
  let g := restrictCoords (ZMod 2) X
  have sub : U ⊓ LinearMap.ker f ≤ U ⊓ LinearMap.ker g := by
    rintro x ⟨hx,zero⟩
    refine ⟨hx,LinearMap.mem_ker.mpr (funext fun i ↦ hd x hx ?_ i i.property)⟩
    exact fun j hj ↦ congrFun (LinearMap.mem_ker.mp zero) ⟨j,hj⟩
  have same : U ⊓ LinearMap.ker f = U ⊓ LinearMap.ker g := by
    apply Submodule.eq_of_le_of_finrank_eq sub
    have := finrank_map_add_finrank_inf_ker U f
    have := finrank_map_add_finrank_inf_ker U g
    rw [project,project,project,← Submodule.map_comp] at eq
    change finrank (ZMod 2) (U.map g) = finrank (ZMod 2) (U.map f) at eq
    omega
  intro j hj x hx zero
  have mem : x ∈ U ⊓ LinearMap.ker f := by
    rw [same]
    exact ⟨hx,LinearMap.mem_ker.mpr (funext fun i ↦ zero _ i.property)⟩
  exact congrFun (LinearMap.mem_ker.mp mem.2) ⟨j,hj⟩

end Cut

theorem strict_lift {ι C : Type} [Fintype ι] [Fintype C]
    {U : Submodule (ZMod 2) (ι → ZMod 2)} {p : ι → C} {I R : Set ι} {A : Set R} {X : Set ι}
    (h3 : ThreeConnected U) (hp : Pivots U p I) (hr : Simplifies (center U I) R)
    (hs : Whole p X) (hX : PrivateGain U I X) (hY : PrivateGain U I Xᶜ)
    (hd : Determines (center U I) A X) (he : Determines (center U I) Aᶜ Xᶜ)
    (ht : cutOrder (project (center U I) R) A ≤ 2) :
    Active U X ∧ Active U Xᶜ ∧ cutOrder (project (center U I) R) A = 2 ∧
      ∀ j ∈ A, Reads (center U I) X (LinearMap.proj j.val) := by
  have pos : 0 < finrank (ZMod 2) (sectionSpace U X) := (Nat.zero_le _).trans_lt hX
  have pos' : 0 < finrank (ZMod 2) (sectionSpace U Xᶜ) := (Nat.zero_le _).trans_lt hY
  have left := Cut.bigger pos
  have right := Cut.bigger pos'
  rw [cutOrder_compl] at right
  have low : 2 ≤ cutOrder U X := by
    have := h3.2 X
    omega
  have a := cutOrder_add_finrank (center U I) X
  rw [(clear_eq U p I X hp hs).2] at a
  have b := cutOrder_add_finrank (project (center U I) R) A
  rw [hr.rank] at b
  have := hd.rank
  have := he.rank
  have eq : cutOrder U X = 2 := by omega
  refine ⟨⟨by omega,eq,pos⟩,⟨by omega,(cutOrder_compl U X).trans eq,pos'⟩,
    by omega,Cut.reverse hd ?_⟩
  omega

end GroupOptimization.DeltaModularIP.Shared.Wing

/-! # Clearing private slots after modifying the ambient space

The projection containment supplies a word of the original space with
the same local readings. The opposite containment of sections lets us
apply an original private correction in the modified space.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Wing.OpenPorts

open Binary Block Function

variable {ι : Type} {B W : Submodule (ZMod 2) (ι → ZMod 2)}
    {D I K : Set ι} {g : Ports ι}

theorem lift (bw : Between B W D) {x : ι → ZMod 2} (hx : x ∈ W) :
    ∃ a ∈ B, ∀ i ∈ D, a i = x i := by
  obtain ⟨a,ha,agree⟩ := mem_project.mp (bw.1 (mem_project.mpr ⟨x,hx,rfl⟩))
  exact ⟨a,ha,fun i hi ↦ congrFun agree ⟨i,hi⟩⟩

private theorem transfer (bw : Between B W D) {z : ι → ZMod 2}
    (hz : z ∈ B) (sub : support z ⊆ D) :
    z ∈ W ∧ restrictCoords (ZMod 2) D z ∈ sectionSpace B D := by
  have out (i : ι) (hi : i ∉ D) : z i = 0 := by_contra fun hn ↦ hi (sub hn)
  have sec : restrictCoords (ZMod 2) D z ∈ sectionSpace B D :=
    mem_sectionSpace.mpr ⟨z,hz,funext fun i ↦ out i i.property,rfl⟩
  obtain ⟨w,hw,zero,eq⟩ := mem_sectionSpace.mp (bw.2 sec)
  have same : w = z := by
    funext i
    by_cases hi : i ∈ D
    · exact congrFun eq ⟨i,hi⟩
    exact (congrFun zero ⟨i,hi⟩).trans (out i hi).symm
  exact ⟨same ▸ hw,sec⟩

theorem prepare (hp : Private B D I) (bw : Between B W D) (good : GoodPorts B D g)
    (dis : Disjoint D K) {x : ι → ZMod 2} (hx : x ∈ center W K) :
    ∃ y ∈ center W (K ∪ (D ∩ I)), (∀ i ∉ D, y i = x i) ∧ ∀ j, g j y = g j x := by
  obtain ⟨z,⟨hz,sub,agree⟩,_⟩ := hp x
  obtain ⟨hw,sec⟩ := transfer bw hz sub
  have out (i : ι) (hi : i ∉ D) : z i = 0 := by_contra fun hn ↦ hi (sub hn)
  refine ⟨x - z,⟨W.sub_mem hx.1 hw,LinearMap.mem_ker.mpr ?_⟩,?_,?_⟩
  · funext i
    change x i - z i = 0
    apply sub_eq_zero.mpr
    rcases i.property with hi | hi
    · exact (congrFun (LinearMap.mem_ker.mp hx.2) ⟨i,hi⟩).trans
        (out i (fun hd ↦ Set.disjoint_left.mp dis hd hi)).symm
    exact (agree i hi).symm
  · exact fun i hi ↦ by simp [out i hi]
  intro j
  rw [map_sub,(good.1.kernel _ hz).mpr sec j,sub_zero]

theorem difference (bw : Between B W D) (good : GoodPorts B D g)
    {a y : ι → ZMod 2} (ha : a ∈ B) (hy : y ∈ W) (eq : ∀ j, g j a = g j y) :
    restrictCoords (ZMod 2) D (a - y) ∈ sectionSpace W D := by
  obtain ⟨b,hb,agree⟩ := lift bw hy
  have same : restrictCoords (ZMod 2) D y = restrictCoords (ZMod 2) D b :=
    funext fun i ↦ (agree i i.property).symm
  rw [map_sub,same,← map_sub]
  apply bw.2
  apply (good.1.kernel _ (B.sub_mem ha hb)).mp
  intro j
  rw [map_sub,eq j,good.2.1 b y agree j,sub_eq_zero]

end GroupOptimization.DeltaModularIP.Shared.Wing.OpenPorts

/-! # From concentrated marks to groups of order at most one -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Wing

open Finset Matrix Module Binary Function Block
open scoped Classical

variable {ι C : Type}

/-- On the retained labels, the disjoint groups contain every surviving
bad wing. All other wings can be attached by a triangle. -/
structure Pruned (B : Submodule (ZMod 2) (ι → ZMod 2)) (p : ι → C)
    (Y Z : Finset C) (F : Finset (Finset C)) : Prop where
  apart : Disjoint Y Z
  separate : ∀ A ∈ F, Disjoint A (Y ∪ Z)
  disjoint : ∀ A ∈ F, ∀ B ∈ F, A ≠ B → Disjoint A B
  good : ∀ c, c ∉ Y ∪ Z → c ∉ packed F → ¬ BadWing B (fiber p c)
  groups : ∀ A ∈ F,
    let W := chop B (region p Y) (region p Z)
    cutOrder W (region p A) ≤ 1 ∧ Flag.Small W (region p A)

end GroupOptimization.DeltaModularIP.Shared.Wing

end

/-! # Recovering the center after grouping wings -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Wing

open Finset Matrix Module Binary Function Block
open scoped Classical

variable {ι C : Type}

def Slots (W : Submodule (ZMod 2) (ι → ZMod 2)) (p : ι → C) (I J : Set ι)
    (F : Finset (Finset C)) : Prop :=
  J ⊆ region p (packed F) ∧ I ∩ region p (packed F) ⊆ J ∧
    ∀ A ∈ F, Private W (region p A) J

end GroupOptimization.DeltaModularIP.Shared.Wing

end
