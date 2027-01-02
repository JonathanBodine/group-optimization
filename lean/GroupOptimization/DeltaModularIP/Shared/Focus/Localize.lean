import GroupOptimization.DeltaModularIP.Shared.Clique.Clean
import GroupOptimization.DeltaModularIP.Shared.Focus.ContactsWire

/-! # Projecting away the private coordinates of a partition -/

namespace GroupOptimization.DeltaModularIP.Shared.Focus.Clearing

open Binary Relations Block Function
open scoped Classical

variable {E C : Type} {U : Space E} {p : E → C} {D S : Set E}

theorem localMap (priv : Private U S D) :
    ∃ f : Bits E →ₗ[ZMod 2] Bits E, ∀ x, f x ∈ U ∧ support (f x) ⊆ S ∧
      ∀ i ∈ S ∩ D, f x i = x i := by
  choose f spec using fun x ↦ (priv x).exists
  have outside (x : Bits E) (i) (hi : i ∉ S) : f x i = 0 :=
    by_contra fun nz ↦ hi ((spec x).2.1 nz)
  refine ⟨{ toFun := f, map_add' := ?_, map_smul' := ?_ },spec⟩
  · intro x y
    refine (priv _).unique (spec _) ⟨U.add_mem (spec x).1 (spec y).1,?_,?_⟩
    · intro i nz
      by_contra out
      exact nz (by simp [outside _ i out])
    intro i hi
    rw [Pi.add_apply,(spec x).2.2 i hi,(spec y).2.2 i hi,Pi.add_apply]
  intro a x
  rw [RingHom.id_apply]
  refine (priv _).unique (spec _) ⟨U.smul_mem a (spec x).1,?_,?_⟩
  · intro i nz
    by_contra out
    exact nz (by simp [outside _ i out])
  intro i hi
  rw [Pi.smul_apply,(spec x).2.2 i hi,Pi.smul_apply]

theorem projection [Fintype C] (hp : Pivots U p D) :
    ∃ g : Bits E →ₗ[ZMod 2] Bits E,
      (∀ x ∈ U, g x ∈ center U D) ∧
      (∀ x ∈ center U D, g x = x) ∧
      (∀ x c, Set.EqOn (g x) 0 (fiber p c) ↔ (fiber p c).indicator x ∈ U) ∧
      (∀ c, ∀ z ∈ U, support z ⊆ fiber p c → g z = 0) := by
  choose f spec using fun c ↦ localMap (hp c)
  let g := LinearMap.id - ∑ c, f c
  have value (x : Bits E) (i : E) (c : C) (hi : i ∈ fiber p c) :
      g x i = x i - f c x i := by
    simp only [g,LinearMap.sub_apply,LinearMap.id_apply,Pi.sub_apply,LinearMap.sum_apply,
      Finset.sum_apply]
    rw [Fintype.sum_eq_single c]
    exact fun d ne ↦ by_contra fun nz ↦ ne
      ((show p i = d from (spec d x).2.1 nz).symm.trans hi)
  have block (x : Bits E) (c : C) :
      Set.EqOn (g x) 0 (fiber p c) ↔ (fiber p c).indicator x ∈ U := by
    constructor
    · intro hz
      have eq : (fiber p c).indicator x = f c x := by
        funext i
        by_cases hi : i ∈ fiber p c
        · rw [Set.indicator_of_mem hi]
          exact sub_eq_zero.mp ((value x i c hi).symm.trans (hz hi))
        rw [Set.indicator_of_notMem hi]
        exact Eq.symm (by_contra fun nz ↦ hi ((spec c x).2.1 nz))
      rw [eq]
      exact (spec c x).1
    intro mem
    have eq := (hp c x).unique (spec c x) ⟨mem,Set.support_indicator_subset,
      fun _ hi ↦ Set.indicator_of_mem hi.1 x⟩
    intro i hi
    rw [value x i c hi,eq,Set.indicator_of_mem hi,sub_self]
    rfl
  refine ⟨g,?_,?_,block,?_⟩
  · intro x hx
    refine Wing.mem_center_iff.mpr ⟨U.sub_mem hx ?_,?_⟩
    · rw [LinearMap.sum_apply]
      exact U.sum_mem fun c _ ↦ (spec c x).1
    intro i hi
    rw [value x i (p i) rfl,(spec (p i) x).2.2 i ⟨rfl,hi⟩,sub_self]
  · intro x hx
    have zero (c) : f c x = 0 :=
      (hp c x).unique (spec c x) ⟨U.zero_mem,by simp,
        fun i hi ↦ ((Wing.mem_center_iff.mp hx).2 i hi.2).symm⟩
    simp [g,LinearMap.sum_apply,zero]
  intro c z hz sub
  funext i
  apply (block z (p i)).mpr _ (show i ∈ fiber p (p i) from rfl)
  by_cases eq : p i = c
  · have same : (fiber p (p i)).indicator z = z := by
      funext j
      by_cases hj : j ∈ fiber p (p i)
      · exact Set.indicator_of_mem hj z
      rw [Set.indicator_of_notMem hj]
      exact Eq.symm (by_contra fun nz ↦ hj (eq.symm ▸ sub nz))
    rwa [same]
  have zero : (fiber p (p i)).indicator z = 0 := by
    funext j
    by_cases hj : j ∈ fiber p (p i)
    · rw [Set.indicator_of_mem hj]
      exact by_contra fun nz ↦ eq ((show p j = p i from hj).symm.trans (sub nz))
    exact Set.indicator_of_notMem hj z
  rw [zero]
  exact U.zero_mem

end GroupOptimization.DeltaModularIP.Shared.Focus.Clearing

/-! # A simplified center gives a view of the partition -/

namespace GroupOptimization.DeltaModularIP.Shared.Focus

open Binary Relations Function Block

theorem ports_zero {E : Type} {U : Space E} {R : Set E} (hr : Simplifies U R)
    (S : Set E) {x : Bits E} (hx : x ∈ U) :
    Set.EqOn (restrictCoords (ZMod 2) R x) 0 (ports U S R) ↔ Set.EqOn x 0 S := by
  refine ⟨?_,fun zero j hj ↦ hj x hx zero⟩
  intro zero i hi
  rcases hr.cover i with dead|⟨j,hj,same⟩
  · exact dead x hx
  have port : (⟨j,hj⟩ : R) ∈ ports U S R :=
    fun y hy vanish ↦ (same y hy).symm.trans (vanish hi)
  exact (same x hx).trans (zero port)

theorem viewCenter :
    open Finset Matrix Module Cap Saturation in
    open scoped Classical in
    open GroupOptimization.DeltaModularIP.Shared.Flag in
    ∀ {E C : Type} [Fintype E] [Fintype C] (U : Space E) (p : E → C) (D R : Set E),
      Pivots U p D → Simplifies (center U D) R →
        ∃ f, View U (project (center U D) R) p
          (fun c ↦ ports (center U D) (fiber p c) R) f := by
  intro E C _ _ U p D R hp hr
  obtain ⟨g,into,fixed,block,kill⟩ := Clearing.projection hp
  refine ⟨(restrictCoords (ZMod 2) R).comp g,?_,?_,?_⟩
  · have eq : U.map g = center U D := by
      refine le_antisymm ?_ (fun x hx ↦ ⟨x,hx.1,fixed x hx⟩)
      rintro _ ⟨x,hx,rfl⟩
      exact into x hx
    rw [Submodule.map_comp,eq]
    rfl
  · intro j
    exact ⟨p j.val,fun _ _ zero ↦ zero rfl⟩
  intro x hx c
  rw [LinearMap.comp_apply,ports_zero hr _ (into x hx),block]
  refine ⟨fun mem ↦ ⟨mem,LinearMap.mem_ker.mpr ?_⟩,fun h ↦ h.1⟩
  rw [LinearMap.comp_apply,kill c _ mem Set.support_indicator_subset,map_zero]

end GroupOptimization.DeltaModularIP.Shared.Focus

/-! # Small unions of blocks in a view -/

namespace GroupOptimization.DeltaModularIP.Shared.Focus

open Binary Module Block
open scoped Classical

theorem smallUnion_of_order (ord : (
    open Finset Matrix Function Cap Saturation in
    open Relations GroupOptimization.DeltaModularIP.Shared.Flag in
    ∀ {E M C : Type} [Fintype E] [Fintype M] [Fintype C] (U : Space E) (Z : Space M)
      (p : E → C) (q : C → Set M) (f : Bits E →ₗ[ZMod 2] Bits M),
      View U Z p q f → ∀ A : Set C,
        cutOrder U (p ⁻¹' A) ≤ finrank (ZMod 2) (project Z (seen q A)))) :
    open Finset Matrix Function Cap Saturation in
    open Relations GroupOptimization.DeltaModularIP.Shared.Flag in
    ∀ {E M C : Type} [Fintype E] [Fintype M] [Fintype C] (U : Space E) (Z : Space M)
      (p : E → C) (q : C → Set M) (f : Bits E →ₗ[ZMod 2] Bits M),
      View U Z p q f → ∀ P, Tangle U 10 P → (∀ c, P (fiber p c)) →
      ∀ A : Set C, (seen q A).ncard ≤ 10 → P (p ⁻¹' A) := by
  intro E M C _ _ _ U Z p q f view P tan small A few
  have low (B : Set C) (sub : B ⊆ A) : cutOrder U (p ⁻¹' B) ≤ 10 := by
    have incl : seen q B ⊆ seen q A := by
      rintro j ⟨c,hc,hj⟩
      exact ⟨c,sub hc,hj⟩
    have rank := (project Z (seen q B)).finrank_le
    rw [finrank_pi,← Nat.card_eq_fintype_card,Nat.card_coe_set_eq] at rank
    exact (ord _ _ _ _ _ view B).trans (rank.trans ((Set.ncard_le_ncard incl).trans few))
  suffices all : ∀ B ⊆ A, P (p ⁻¹' B) from all A Set.Subset.rfl
  intro B
  induction B, B.toFinite using Set.Finite.induction_on with
  | empty =>
    intro _
    rw [Set.preimage_empty]
    exact tan.empty
  | @insert c B _ _ ih =>
    intro sub
    have parts := Set.insert_subset_iff.mp sub
    have order := low (insert c B) sub
    rw [Set.insert_eq,Set.preimage_union] at order ⊢
    exact tan.union (low {c} (Set.singleton_subset_iff.mpr parts.1)) (low B parts.2)
      (small c) (ih parts.2) order

theorem many_of_order (ord : (
    open Finset Matrix Function Cap Saturation in
    open Relations GroupOptimization.DeltaModularIP.Shared.Flag in
    ∀ {E M C : Type} [Fintype E] [Fintype M] [Fintype C] (U : Space E) (Z : Space M)
      (p : E → C) (q : C → Set M) (f : Bits E →ₗ[ZMod 2] Bits M),
      View U Z p q f → ∀ A : Set C,
        cutOrder U (p ⁻¹' A) ≤ finrank (ZMod 2) (project Z (seen q A)))) :
    open Finset Matrix Function Cap Saturation in
    open Relations GroupOptimization.DeltaModularIP.Shared.Flag in
    ∀ {E M C : Type} [Fintype E] [Fintype M] [Fintype C] (U : Space E) (Z : Space M)
      (p : E → C) (q : C → Set M) (f : Bits E →ₗ[ZMod 2] Bits M),
      View U Z p q f → ∀ P, Tangle U 10 P → (∀ c, P (fiber p c)) → 11 ≤ Fintype.card M := by
  intro E M C _ _ _ U Z p q f view P tan small
  by_contra! few
  have size : (seen q Set.univ).ncard ≤ 10 := by
    apply (Set.ncard_le_ncard (Set.subset_univ _)).trans
    rw [Set.ncard_univ,Nat.card_eq_fintype_card]
    omega
  have all := smallUnion_of_order ord U Z p q f view P tan small Set.univ size
  rw [Set.preimage_univ] at all
  exact tan.not_univ all

end GroupOptimization.DeltaModularIP.Shared.Focus

/-! # An internally four-connected regular center with all block readings -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Focus

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Block GroupOptimization.DeltaModularIP.Shared.Flag

variable {E M I J C : Type} {U : Space E} {Z : Space M} {X : Space I} {x y : Bits E}
    {S T D R : Set E} {p : E → C} {q : C → Set M} {f : Bits E →ₗ[ZMod 2] Bits M}
    {P : Set E → Prop} {A : Set C} {c : C} {b k : ℕ}

theorem viewOrder :
    ∀ {E M C : Type} [Fintype E] [Fintype M] [Fintype C] (U : Space E) (Z : Space M)
      (p : E → C) (q : C → Set M) (f : Bits E →ₗ[ZMod 2] Bits M),
      View U Z p q f → ∀ A : Set C,
        cutOrder U (p ⁻¹' A) ≤ finrank (ZMod 2) (project Z (seen q A)) := viewOrder_of_parts wholeView
theorem unitOrder :
    ∀ {E M : Type} [Fintype E] [Fintype M] (U : Space E) (Z : Space M)
      (p : E → M) (f : Bits E →ₗ[ZMod 2] Bits M), View U Z p (units M) f →
      ∀ A : Set M, cutOrder U (p ⁻¹' A) ≤ cutOrder Z A := unitOrder_of_parts wholeView
theorem smallUnion :
    ∀ {E M C : Type} [Fintype E] [Fintype M] [Fintype C] (U : Space E) (Z : Space M)
      (p : E → C) (q : C → Set M) (f : Bits E →ₗ[ZMod 2] Bits M),
      View U Z p q f → ∀ P, Tangle U 10 P → (∀ c, P (fiber p c)) →
      ∀ A : Set C, (seen q A).ncard ≤ 10 → P (p ⁻¹' A) := smallUnion_of_order viewOrder
theorem many :
    ∀ {E M C : Type} [Fintype E] [Fintype M] [Fintype C] (U : Space E) (Z : Space M)
      (p : E → C) (q : C → Set M) (f : Bits E →ₗ[ZMod 2] Bits M),
      View U Z p q f → ∀ P, Tangle U 10 P → (∀ c, P (fiber p c)) → 11 ≤ Fintype.card M := many_of_order viewOrder
theorem coalesce :
    ∀ {E M C : Type} [Fintype E] [Fintype M] [Fintype C] (U : Space E) (Z : Space M)
      (p : E → C) (q : C → Set M) (f : Bits E →ₗ[ZMod 2] Bits M),
      View U Z p q f → ∀ P, Tangle U 10 P → (∀ c, P (fiber p c)) →
      (∀ c, (q c).Subsingleton) →
        ∃ a : E → M, View U Z a (units M) f ∧ Tangle Z 10 (fun A ↦ P (a ⁻¹' A)) := coalesce_of_parts merge unitOrder smallUnion many

theorem clear_regular [Fintype E] (reg : Regular U) (D : Set E) :
    Regular (center U D) :=
  regularDistance_eq_zero_iff.mp
    (Nat.eq_zero_of_le_zero ((Wing.center_distance _ D).trans_eq reg.zero))

theorem firstCenter :
    ∀ {E : Type} [Fintype E] (U : Space E) (P : Set E → Prop), Regular U → Tangle U 10 P →
      ∃ (M : Type) (_ : Fintype M) (a : E → M) (Z : Space M)
        (f : Bits E →ₗ[ZMod 2] Bits M), View U Z a (units M) f ∧
          Tangle Z 10 (fun A ↦ P (a ⁻¹' A)) ∧ ThreeConnected Z ∧ Regular Z := by
  intro E _ U P reg t
  obtain ⟨p,D,parts,pins,conn⟩ := orderOne U P (t.lower (by decide))
  obtain ⟨⟨R,hr⟩,_⟩ := simplify_eq U D
  obtain ⟨f,h⟩ := viewCenter U p D R pins hr
  have small (c) := (parts c).2
  have size := many _ _ _ _ _ h P t small
  obtain ⟨a,view,tan⟩ := coalesce _ _ _ _ _ h P t small (fun c ↦
    portSmall _ _ _ hr ((pins.fiber_rank c).trans_le (parts c).1))
  exact ⟨R,inferInstance,a,_,f,view,tan,conn R hr (by rw [Nat.card_eq_fintype_card]; omega),
    (clear_regular reg D).project _⟩

theorem secondCenter :
    ∀ {E : Type} [Fintype E] (U : Space E) (P : Set E → Prop),
      Regular U → Tangle U 10 P → ThreeConnected U →
      ∃ (M : Type) (_ : Fintype M) (p : E → E) (q : E → Set M) (Z : Space M)
        (f : Bits E →ₗ[ZMod 2] Bits M), View U Z p q f ∧ (∀ c, P (fiber p c)) ∧
          (∀ c, Device.Shape Z (q c)) ∧ 11 ≤ Fintype.card M ∧ InternalFour Z ∧ Regular Z := by
  intro E _ U P reg t three
  obtain ⟨p,D,sys,conn⟩ := Wing.orderTwo U P three (t.lower (by decide))
  obtain ⟨⟨R,hr⟩,_⟩ := simplify_eq U D
  obtain ⟨f,h⟩ := viewCenter U p D R sys.pins hr
  have small (c) := (sys.parts c).2
  have size := many _ _ _ _ _ h P t small
  refine ⟨R,inferInstance,p,_,_,f,h,small,?_,size,
    conn R hr (by rw [Nat.card_eq_fintype_card]; omega),(clear_regular reg D).project _⟩
  intro c
  apply portShape _ _ _ hr ((sys.pins.fiber_rank c).trans_le (sys.parts c).1)
  by_cases large : 2 ≤ Nat.card (fiber p c)
  · exact .inr ((sys.wings c large).2.1)
  left
  refine ((sys.pins.fiber_rank c).trans_le (cutOrder_le_card _ _)).trans ?_
  rw [← Nat.card_eq_fintype_card]
  omega

theorem core :
    ∀ {E : Type} [Fintype E] (U : Space E) (P : Set E → Prop), Regular U → Tangle U 10 P →
      ∃ (M C : Type) (_ : Fintype M) (_ : Fintype C) (p : E → C) (q : C → Set M)
        (Z : Space M) (f : Bits E →ₗ[ZMod 2] Bits M), View U Z p q f ∧
          (∀ c, P (fiber p c)) ∧ (∀ c, Device.Shape Z (q c)) ∧
          11 ≤ Fintype.card M ∧ InternalFour Z ∧ Regular Z := by
  intro E _ U P reg t
  obtain ⟨M,_,a,Z,f,view,tan,conn,r⟩ := firstCenter _ _ reg t
  obtain ⟨I,_,p,q,X,g,h,small,shape,n,four,r'⟩ := secondCenter _ _ r tan conn
  exact ⟨I,M,inferInstance,inferInstance,p ∘ a,q,X,g.comp f,
    combined _ _ _ _ _ _ _ _ view h,small,shape,n,four,r'⟩

end GroupOptimization.DeltaModularIP.Shared.Focus

end

/-! # Lifting each block of a pasted word independently -/

namespace GroupOptimization.DeltaModularIP.Shared.Focus

open Binary Relations Function Block
open scoped Classical

theorem localize :
    open Finset Matrix Module Cap Saturation in
    open GroupOptimization.DeltaModularIP.Shared.Flag in
    ∀ {E M C : Type} [Fintype E] [Fintype M] [Fintype C] (U : Space E) (Z : Space M)
      (p : E → C) (q : C → Set M) (f : Bits E →ₗ[ZMod 2] Bits M),
      View U Z p q f → ∃ (A : Space E) (r : Bits E →ₗ[ZMod 2] (C → Bits M)),
        U ≤ A ∧ Clique.Independent A p ∧
        ∀ x ∈ A, ∀ c, ∃ y ∈ U, Set.EqOn y x (fiber p c) ∧ r x c = f y := by
  intro E M C _ _ _ U Z p q f _
  let paste : (C → U) →ₗ[ZMod 2] Bits E := {
    toFun := fun y i ↦ (y (p i)).val i
    map_add' := fun _ _ ↦ rfl
    map_smul' := fun _ _ ↦ rfl }
  obtain ⟨lift,right⟩ :=
    paste.rangeRestrict.exists_rightInverse_of_surjective paste.range_rangeRestrict
  obtain ⟨extn,agrees⟩ := lift.exists_extend
  let r : Bits E →ₗ[ZMod 2] (C → Bits M) := {
    toFun := fun x c ↦ f (extn x c).val
    map_add' := by intro x y; funext c; simp
    map_smul' := by intro a x; funext c; simp }
  refine ⟨LinearMap.range paste,r,fun x hx ↦ ⟨fun _ ↦ ⟨x,hx⟩,rfl⟩,?_,?_⟩
  · rintro S _ ⟨y,rfl⟩
    refine ⟨S.indicator y,?_⟩
    funext i
    change (S.indicator y (p i)).val i = _
    by_cases hi : p i ∈ S
    · rw [Set.indicator_of_mem hi,Set.indicator_of_mem (show i ∈ p ⁻¹' S from hi)]
      rfl
    rw [Set.indicator_of_notMem hi,Set.indicator_of_notMem (show i ∉ p ⁻¹' S from hi)]
    rfl
  intro x hx c
  have back : paste (extn x) = x := by
    have eq : extn x = lift ⟨x,hx⟩ := DFunLike.congr_fun agrees ⟨x,hx⟩
    rw [eq]
    exact congrArg Subtype.val (DFunLike.congr_fun right ⟨x,hx⟩)
  refine ⟨_,(extn x c).property,?_,rfl⟩
  intro i hi
  have same : (extn x (p i)).val i = x i := congrFun back i
  rwa [show p i = c from hi] at same

namespace Local

variable {E M C : Type} {U A : Space E} {Z : Space M} {p : E → C} {q : C → Set M}
    {f : Bits E →ₗ[ZMod 2] Bits M} {r : Bits E →ₗ[ZMod 2] (C → Bits M)}

def Lifts (A U : Space E) (p : E → C) (f : Bits E →ₗ[ZMod 2] Bits M)
    (r : Bits E →ₗ[ZMod 2] (C → Bits M)) :=
  ∀ x ∈ A, ∀ c, ∃ y ∈ U, Set.EqOn y x (fiber p c) ∧ r x c = f y

theorem recover [Fintype C] (view : View U Z p q f) (lift : Lifts A U p f r)
    {x : Bits E} (hx : x ∈ A) {z : Bits M} (hz : z ∈ Z)
    (agree : ∀ c, Set.EqOn (r x c) z (q c)) : x ∈ U := by
  obtain ⟨w,hw,rfl⟩ := view.lift hz
  have each (c : C) : (fiber p c).indicator (x-w) ∈ U := by
    obtain ⟨y,hy,eq,read⟩ := lift x hx c
    have same : (fiber p c).indicator (x-w) = (fiber p c).indicator (y-w) :=
      Set.indicator_congr fun i hi ↦ by rw [Pi.sub_apply,Pi.sub_apply,eq hi]
    rw [same]
    apply ((view.remove (y-w) (U.sub_mem hy hw) c).mp ?_).1
    rw [map_sub,← read]
    exact fun i hi ↦ sub_eq_zero.mpr (agree c hi)
  have diff : x-w ∈ U := by
    rw [← Terminal.sum_pieces p (x-w)]
    exact U.sum_mem fun c _ ↦ each c
  simpa using U.add_mem diff hw

end Local

end GroupOptimization.DeltaModularIP.Shared.Focus

/-! # A consistency test on the local readings gives a cell model -/

namespace GroupOptimization.DeltaModularIP.Shared.Focus

open Binary Relations Function Block
open scoped Classical

namespace Local

variable {E M C B : Type} {U A : Space E} {Z : Space M} {p : E → C} {q : C → Set M}
    {f : Bits E →ₗ[ZMod 2] Bits M} {r : Bits E →ₗ[ZMod 2] (C → Bits M)}
    {g : (C → Bits M) →ₗ[ZMod 2] Bits B}

theorem parity [Fintype B] [Fintype C] (contact : Contact Z g) (x : C → Bits M)
    (mem : ∀ c, x c ∈ Z) : ∑ j, g x j = 0 := by
  have parts : (∑ c, isolate c (x c)) = x := by
    funext i
    rw [Finset.sum_apply]
    simp [isolate]
  rw [← parts,map_sum]
  simp only [Finset.sum_apply]
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro c _
  obtain ⟨_,_,ok⟩ := contact c
  exact (ok _ (mem c)).2

theorem single (view : View U Z p q f) (lift : Lifts A U p f r) (use : Use q g)
    {x : Bits E} (hx : x ∈ A) {c : C} (sub : support x ⊆ fiber p c) :
    g (r x) = g (isolate c (r x c)) := by
  apply use
  intro d
  by_cases eq : d = c
  · subst d
    rw [isolate,ite_eq_left rfl]
    exact fun _ _ ↦ rfl
  rw [isolate,ite_eq_right eq]
  obtain ⟨y,hy,same,read⟩ := lift x hx d
  rw [read]
  refine view.off hy d ?_
  intro i hi
  rw [same hi]
  exact by_contra fun nz ↦ eq ((show p i = d from hi).symm.trans (sub nz))

end Local

theorem modelOfTest :
    open Finset Matrix Module Cap Saturation in
    open GroupOptimization.DeltaModularIP.Shared.Flag in
    ∀ {E M C : Type} [Fintype E] [Fintype M] [Fintype C] (U : Space E) (Z : Space M)
      (p : E → C) (q : C → Set M) (f : Bits E →ₗ[ZMod 2] Bits M),
      View U Z p q f → ∀ {B : Type} [Fintype B] (g : (C → Bits M) →ₗ[ZMod 2] Bits B),
      Use q g → Accept Z q g → Contact Z g → Model U p := by
  intro E M C _ _ _ U Z p q f view B _ g use accept contact
  obtain ⟨A,r,le,ind,lift⟩ := localize _ _ _ _ _ view
  have mem (x) (hx : x ∈ A) (c) : r x c ∈ Z := by
    obtain ⟨y,hy,_,eq⟩ := lift x hx c
    rw [eq]
    exact view.maps hy
  refine ⟨B,inferInstance,A,g.comp r,le_antisymm ?_ ?_,ind,?_,?_⟩
  · intro x hx
    refine ⟨le hx,LinearMap.mem_ker.mpr ((accept _ (mem x (le hx))).mpr
      ⟨_,view.maps hx,?_⟩)⟩
    intro c
    obtain ⟨y,hy,same,eq⟩ := lift x (le hx) c
    rw [eq]
    exact view.same hy hx same
  · rintro x ⟨hx,hz⟩
    obtain ⟨z,ok,agree⟩ := (accept _ (mem x hx)).mp (LinearMap.mem_ker.mp hz)
    exact Local.recover view lift hx ok agree
  · exact fun x hx ↦ Local.parity contact _ (mem x hx)
  intro c
  obtain ⟨W,small,ok⟩ := contact c
  refine ⟨W,small,?_⟩
  intro x hx sub
  rw [LinearMap.comp_apply,Local.single view lift use hx (c := c) sub]
  exact (ok _ (mem x hx c)).1

end GroupOptimization.DeltaModularIP.Shared.Focus

/-! # Grouping cographic readings by the centers of their stars -/

namespace GroupOptimization.DeltaModularIP.Shared.Focus

open Binary Block Function
open scoped Classical

namespace Regrouping

variable {M V : Type} {G : Mark.Ends M V} {H : Set V} {i : M} {v : V}

theorem left : i ∈ packet G H (.inl v) ↔ v ∈ H ∧ Mark.Incident G i v := by
  by_cases t : G.tail i ∈ H <;> by_cases h : G.head i ∈ H <;>
    simp [packet,first,last,owner,t,h,Mark.Incident] <;> grind

theorem right {j : M} :
    i ∈ packet G H (.inr j) ↔ i = j ∧ G.tail i ∉ H ∧ G.head i ∉ H := by
  by_cases t : G.tail i ∈ H <;> by_cases h : G.head i ∈ H <;>
    simp [packet,first,last,owner,t,h]

theorem incident {e : Fin 3 → M} {a : Fin 3 → V} (star : Mark.IsStar G e v a) :
    Set.range e = {i | Mark.Incident G i v} := by
  apply Set.Subset.antisymm _ (fun i hi ↦ star.2.2.2 i hi)
  rintro _ ⟨j,rfl⟩
  rcases star.2.2.1 j with hit | hit
  · exact Or.inl hit.1
  exact Or.inr hit.2

theorem size [Fintype M] (stars : Stars G H) (j : V ⊕ M) :
    (packet G H j).ncard ≤ 3 := by
  cases j with
  | inl v =>
    by_cases hv : v ∈ H
    · obtain ⟨e,a,inj,star⟩ := stars v hv
      have sub : packet G H (.inl v) ⊆ Set.range e := fun i hi ↦
        star.2.2.2 i (left.mp hi).2
      apply (Set.ncard_le_ncard sub).trans
      rw [Set.ncard_range_of_injective inj,Nat.card_fin]
    have empty : packet G H (.inl v) = ∅ := Set.eq_empty_of_forall_notMem
      fun i hi ↦ hv (left.mp hi).1
    simp [empty]
  | inr j =>
    have sub : packet G H (.inr j) ⊆ {j} := fun _ hi ↦ (right.mp hi).1
    apply (Set.ncard_le_ncard sub).trans
    rw [Set.ncard_singleton]
    decide

theorem choose [Fintype M] [Fintype V] (large : 11 ≤ Fintype.card M)
    (four : InternalFour (dual (Mark.tension G))) {S : Set M}
    (shape : Device.Shape (dual (Mark.tension G)) S) :
    ∃ b : V ⊕ M,
      (∀ v, b = .inl v → (∃ e a, Injective e ∧ Mark.IsStar G e v a) ∧
        S = {i | Mark.Incident G i v}) ∧
      (∀ i, b = .inr i → S ⊆ {i}) := by
  rcases shape with sub | ⟨e,inj,rfl,par⟩
  · obtain ⟨i,hi⟩ : ∃ i : M, S ⊆ {i} := by
      by_cases h : S.Nonempty
      · obtain ⟨i,hi⟩ := h
        exact ⟨i,fun _ hj ↦ sub hj hi⟩
      obtain ⟨i⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card M by omega)
      exact ⟨i,fun j hj ↦ (h ⟨j,hj⟩).elim⟩
    exact ⟨.inr i,by simp,by simpa using hi⟩
  have primal : InternalFour (Mark.tension G) := by
    simpa only [InternalFour,cutOrder_dual] using four
  obtain ⟨v,a,star⟩ := Mark.star G e primal large (triangleTest _ e four inj par)
  refine ⟨.inl v,?_,by simp⟩
  intro w hw
  obtain rfl := Sum.inl.inj hw
  exact ⟨⟨e,a,inj,star⟩,incident star⟩

end Regrouping

theorem regroup :
    open Finset Matrix Module Cap Saturation in
    open Relations GroupOptimization.DeltaModularIP.Shared.Flag in
    ∀ {M V C : Type} [Fintype M] [Fintype V] [Fintype C] (G : Mark.Ends M V)
      (q : C → Set M), (∀ i, ∃ c, i ∈ q c) →
      (∀ c, Device.Shape (dual (Mark.tension G)) (q c)) →
      11 ≤ Fintype.card M → InternalFour (dual (Mark.tension G)) →
      ∃ (H : Set V) (d : C → V ⊕ M), Stars G H ∧
        (∀ j, seen q (fiber d j) = packet G H j) ∧ ∀ j, (packet G H j).ncard ≤ 3 := by
  intro M V C _ _ _ G q cover shape large four
  choose b center edge using fun c ↦ Regrouping.choose large four (shape c)
  let H : Set V := {v | ∃ c, b c = .inl v}
  let d : C → V ⊕ M := Sum.elim Sum.inl (first G H) ∘ b
  have stars : Stars G H := by
    rintro v ⟨c,hc⟩
    exact (center c v hc).1
  refine ⟨H,d,stars,?_,Regrouping.size stars⟩
  intro j
  ext i
  constructor
  · rintro ⟨c,hc,hi⟩
    change d c = j at hc
    subst j
    unfold d
    rw [comp_apply]
    cases eq : b c with
    | inl v =>
      rw [(center c v eq).2] at hi
      exact Regrouping.left.mpr ⟨⟨c,eq⟩,hi⟩
    | inr k =>
      have same : i = k := edge c k eq hi
      subst k
      exact Or.inl rfl
  intro mem
  cases j with
  | inl v =>
    obtain ⟨⟨c,hc⟩,hit⟩ := Regrouping.left.mp mem
    refine ⟨c,show d c = .inl v by simp [d,hc],?_⟩
    rw [(center c v hc).2]
    exact hit
  | inr k =>
    obtain ⟨rfl,tail,head⟩ := Regrouping.right.mp mem
    obtain ⟨c,hc⟩ := cover i
    refine ⟨c,?_,hc⟩
    change d c = .inr i
    cases eq : b c with
    | inl v =>
      have hv : v ∈ H := ⟨c,eq⟩
      rw [(center c v eq).2] at hc
      rcases hc with h | h
      · exact (tail (h.symm ▸ hv)).elim
      exact (head (h.symm ▸ hv)).elim
    | inr j =>
      have same : i = j := edge c j eq hc
      subst j
      simp [d,eq,first,owner,tail,head]

end GroupOptimization.DeltaModularIP.Shared.Focus
