import GroupOptimization.DeltaModularIP.Shared.Clique.Spokes
import GroupOptimization.DeltaModularIP.Shared.Device.StarSlots
import GroupOptimization.DeltaModularIP.Shared.Focus.Localize

/-! # Local equations for a graphic center

Singleton potentials outside a block's contacts vanish on every edge
seen by that block, so their lifts pair trivially with local equations.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Focus

open Binary Block Function Relations
open scoped Classical

theorem graphModel_of_parts (evals : (
    open Finset Matrix Module Cap Saturation in
    open GroupOptimization.DeltaModularIP.Shared.Flag in
    ∀ {E M C V : Type} [Fintype E] [Fintype M] [Fintype C] [Fintype V]
      (U : Space E) (G : Mark.Ends M V) (p : E → C) (q : C → Set M)
      (f : Bits E →ₗ[ZMod 2] Bits M),
      View U (Mark.tension G) p q f →
        let A := dual (U ⊓ LinearMap.ker f)
        ∃ g : Bits E →ₗ[ZMod 2] Bits V,
          dual U = A ⊓ LinearMap.ker g ∧
          ∀ x ∈ A, ∀ y ∈ U, ∀ z : Bits V, f y = G.diff z → x ⬝ᵥ y = g x ⬝ᵥ z)) (contacts : (
    open Finset Matrix Module Cap Saturation in
    open GroupOptimization.DeltaModularIP.Shared.Flag in
    ∀ {M V : Type} [Fintype M] [Fintype V] (G : Mark.Ends M V) (S : Set M),
      InternalFour (Mark.tension G) → Device.Shape (Mark.tension G) S →
        ∃ T : Set V, Nat.card T ≤ 3 ∧ ∀ i ∈ S, G.head i ∈ T ∧ G.tail i ∈ T)) :
    open Finset Matrix Module Cap Saturation in
    open GroupOptimization.DeltaModularIP.Shared.Flag in
    ∀ {E M C V : Type} [Fintype E] [Fintype M] [Fintype C] [Fintype V]
      (U : Space E) (G : Mark.Ends M V) (p : E → C) (q : C → Set M)
      (f : Bits E →ₗ[ZMod 2] Bits M),
      View U (Mark.tension G) p q f → (∀ c, Device.Shape (Mark.tension G) (q c)) →
      InternalFour (Mark.tension G) → Model (dual U) p := by
  intro E M C V _ _ _ _ U G p q f view shape four
  obtain ⟨g,eq,eval⟩ := evals U G p q f view
  refine ⟨V,inferInstance,dual (U ⊓ LinearMap.ker f),g,eq,?_,?_,?_⟩
  · intro T x hx
    refine mem_dual.mpr fun y hy ↦ ?_
    rw [Device.Words.dot]
    apply mem_dual.mp hx
    exact (wholeView U _ p q f view y hy.1 T).mp
      (fun _ _ ↦ congrFun (LinearMap.mem_ker.mp hy.2) _)
  · intro x hx
    have zero : f 0 = G.diff (fun _ ↦ 1) := by
      rw [map_zero]
      funext i
      exact (sub_self (1 : ZMod 2)).symm
    simpa [dotProduct] using (eval x hx 0 U.zero_mem _ zero).symm
  intro c
  obtain ⟨T,size,ends⟩ := contacts G (q c) four (shape c)
  refine ⟨T,size,?_⟩
  intro x hx localx v hv
  by_contra outside
  let z : Bits V := Pi.single v 1
  have mem : G.diff z ∈ U.map f := by
    rw [view.image]
    exact ⟨z,rfl⟩
  obtain ⟨y,hy,read⟩ := mem
  have off : Set.EqOn (f y) 0 (q c) := by
    rw [read]
    intro j hj
    obtain ⟨head,tail⟩ := ends j hj
    have h : G.head j ≠ v := fun e ↦ outside (e ▸ head)
    have t : G.tail j ≠ v := fun e ↦ outside (e ▸ tail)
    change z (G.head j) - z (G.tail j) = 0
    simp [z,h,t]
  have keep : (fiber p c).indicator x = x := by
    funext i
    by_cases hi : i ∈ fiber p c
    · exact Set.indicator_of_mem hi _
    rw [Set.indicator_of_notMem hi]
    exact (of_not_not fun nz ↦ hi (localx nz) : x i = 0).symm
  have zero := mem_dual.mp hx _ ((view.remove y hy c).mp off)
  rw [← Device.Words.dot,keep,dotProduct_comm,eval x hx y hy z read] at zero
  exact hv (by simpa [z,dotProduct_single] using zero)

end GroupOptimization.DeltaModularIP.Shared.Focus

/-! # Cell partitions at a tangle in a regular space -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Focus

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Block GroupOptimization.DeltaModularIP.Shared.Flag

variable {E M I J C : Type} {U : Space E} {Z : Space M} {X : Space I} {x y : Bits E}
    {S T D R : Set E} {p : E → C} {q : C → Set M} {f : Bits E →ₗ[ZMod 2] Bits M}
    {P : Set E → Prop} {A : Set C} {c : C} {b k : ℕ}
    {V : Type} {G : Mark.Ends M V}

theorem graphModel :
    ∀ {E M C V : Type} [Fintype E] [Fintype M] [Fintype C] [Fintype V]
      (U : Space E) (G : Mark.Ends M V) (p : E → C) (q : C → Set M)
      (f : Bits E →ₗ[ZMod 2] Bits M),
      View U (Mark.tension G) p q f → (∀ c, Device.Shape (Mark.tension G) (q c)) →
      InternalFour (Mark.tension G) → Model (dual U) p := graphModel_of_parts evaluation graphContacts

theorem Model.order [Fintype E] (h : Model U p) (c : C) : cutOrder U (fiber p c) ≤ 2 := by
  obtain ⟨V,_,A,g,rfl,cells⟩ := h
  exact Pair.Cells.cutOrder_le cells c

theorem Model.partitions [Fintype E] [Fintype C] (h : Model U p)
    (small : ∀ c, P (fiber p c)) : Partitions U P :=
  ⟨C,inferInstance,p,fun c ↦ ⟨h.order c,small c⟩,h⟩

theorem flowModel :
    ∀ {E M C V : Type} [Fintype E] [Fintype M] [Fintype C] [Fintype V]
      (U : Space E) (G : Mark.Ends M V) (p : E → C) (q : C → Set M)
      (f : Bits E →ₗ[ZMod 2] Bits M),
      View U (dual (Mark.tension G)) p q f →
      (∀ c, Device.Shape (dual (Mark.tension G)) (q c)) →
      11 ≤ Fintype.card M → InternalFour (dual (Mark.tension G)) →
      ∀ P, Tangle U 10 P → (∀ c, P (fiber p c)) → Partitions U P := by
  intro E M C V _ _ _ _ U G p q f h shape large four P tan small
  obtain ⟨H,d,stars,eq,size⟩ := regroup G q h.cover shape large four
  have m := merge _ _ _ _ _ h d
  rw [show (fun j ↦ seen q (fiber d j)) = packet G H from funext eq] at m
  obtain ⟨uses,ok⟩ := wireTest G H
  have out := modelOfTest _ _ _ _ _ m _ uses ok (wireContacts G H stars)
  apply out.partitions
  intro j
  exact smallUnion _ _ _ _ _ h P tan small (fiber d j) (by rw [eq]; exact (size _).trans (by decide))

theorem regularCells :
    ∀ {E : Type} [Fintype E] (U : Space E) (P : Set E → Prop), Regular U → Tangle U 10 P →
      Partitions U P ∨ Partitions (dual U) P := by
  intro E _ U P reg tan
  obtain ⟨M,C,_,_,p,q,Z,f,model,small,shape,large,four,r⟩ := core U P reg tan
  obtain ⟨v,G,h|h⟩ := Mark.classify Z r four large
  · subst Z
    exact .inr ((graphModel U G p q f model shape four).partitions small)
  have hz : Z = dual (Mark.tension G) := by rw [← h,dual_dual]
  subst Z
  exact .inl (flowModel U G p q f model shape large four P tan small)

end GroupOptimization.DeltaModularIP.Shared.Focus

end

/-! # Moving a tangle to a nearby regular representative -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Focus

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Block GroupOptimization.DeltaModularIP.Shared.Flag

variable {E M I J C : Type} {U W R : Space E} {Z : Space M} {X : Space I} {x y : Bits E}
    {S T D : Set E} {p : E → C} {q : C → Set M} {f : Bits E →ₗ[ZMod 2] Bits M}
    {P : Set E → Prop} {A : Set C} {c : C} {b k : ℕ}

theorem transport :
    ∀ {E : Type} [Fintype E] (U R : Space E) (t a : ℕ) (P : Set E → Prop),
      distance U R ≤ t → Tangle U (2*t+a) P → Tangle R a P := by
  intro E _ U R t a P dist tan
  have lift (S : Set E) (ord : cutOrder R S ≤ a) : cutOrder U S ≤ 2*t+a := by
    have := cutOrder_le_add_two_mul_distance U R S
    omega
  exact ⟨fun S h ↦ tan.orient S (lift S h),
    fun X Y Z hx hy hz ↦ tan.avoid X Y Z (lift X hx) (lift Y hy) (lift Z hz),tan.single⟩

theorem liftOrder [Fintype E] {t : ℕ} (dist : distance U R ≤ t) (part : Partition R P 2 p) :
    Partition U P (2*t+2) p := by
  intro c
  obtain ⟨order,small⟩ := part c
  have := cutOrder_le_add_two_mul_distance U R (fiber p c)
  exact ⟨by omega,small⟩

theorem nearCells :
    ∀ {E : Type} [Fintype E] (U R : Space E) (t : ℕ) (P : Set E → Prop),
      Regular R → distance U R ≤ t → Tangle U (2*t+10) P →
      ∃ (W : Space E) (C : Type) (_ : Fintype C) (p : E → C),
        (W = R ∨ W = dual R) ∧ Partition R P 2 p ∧ Partition U P (2*t+2) p ∧ Model (dual W) p := by
  intro E _ U R t P reg dist tan
  rcases regularCells R P reg (transport U R t 10 P dist tan) with lhs | rhs
  · obtain ⟨C,_,p,part,model⟩ := lhs
    exact ⟨dual R,C,inferInstance,p,.inr rfl,part,liftOrder dist part,by rwa [dual_dual]⟩
  obtain ⟨C,_,p,part,model⟩ := rhs
  have rp : Partition R P 2 p := fun c ↦ by simpa only [cutOrder_dual] using part c
  exact ⟨R,C,inferInstance,p,.inl rfl,rp,liftOrder dist rp,model⟩

end GroupOptimization.DeltaModularIP.Shared.Focus

end

/-! # Restricting a cell model to the dual of the supported sections -/

namespace GroupOptimization.DeltaModularIP.Shared.Focus

open Relations Binary Block
open scoped Classical

theorem pieceMembership :
    open Finset Matrix Module Function Cap Saturation in
    open GroupOptimization.DeltaModularIP.Shared.Flag in
    ∀ {E C : Type} [Fintype E] [Fintype C] (W : Space E) (p : E → C) (x : Bits E),
      x ∈ pieces W p ↔ ∀ c, (fiber p c).indicator x ∈ W := by
  intro E C _ _ W p x
  refine ⟨fun hx c ↦ hx {c},?_⟩
  intro localMem B
  have mem := Table.on_union (T := B.toFinset) (x := x) (p := p) (U := W)
    (fun c ↦ localMem c.val)
  simpa [Block.region] using mem

variable {E C : Type} {W : Space E} {p : E → C}

theorem pieces_le (W : Space E) (p : E → C) : pieces W p ≤ W := by
  intro x hx
  simpa using hx Set.univ

theorem pieces_independent (W : Space E) (p : E → C) : Clique.Independent (pieces W p) p := by
  intro A x hx B
  have eq : (p ⁻¹' B).indicator ((p ⁻¹' A).indicator x) = (p ⁻¹' (B ∩ A)).indicator x := by
    funext i
    by_cases hi : p i ∈ B <;> simp [Set.indicator,hi]
  rw [eq]
  exact hx _

theorem independent_dual [Fintype E] (ind : Clique.Independent W p) :
    Clique.Independent (dual W) p := by
  intro B x hx
  refine mem_dual.mpr fun y hy ↦ ?_
  rw [Device.Words.dot]
  exact mem_dual.mp hx _ (ind B y hy)

theorem canonicalModel :
    open Finset Matrix Module Function Cap Saturation in
    open GroupOptimization.DeltaModularIP.Shared.Flag in
    ∀ {E C : Type} [Fintype E] [Fintype C] (W : Space E) (p : E → C),
      Model (dual W) p →
      let A := dual (pieces W p)
      ∃ (V : Type) (_ : Fintype V) (g : Bits E →ₗ[ZMod 2] Bits V),
        dual W = A ⊓ LinearMap.ker g ∧ Pair.Cells A p g := by
  rintro E C _ _ W p ⟨V,inst,B,g,eq,cells⟩
  have lower : dual W ≤ B := eq.le.trans inf_le_left
  have sub : dual B ≤ W := (dual_antitone lower).trans_eq (dual_dual W)
  have inside : dual B ≤ pieces W p :=
    fun _ hx A ↦ sub (independent_dual (p := p) cells.1 A _ hx)
  have upper : dual (pieces W p) ≤ B := (dual_antitone inside).trans_eq (dual_dual B)
  refine ⟨V,inst,g,?_,independent_dual (pieces_independent W p),?_,?_⟩
  · exact le_antisymm (le_inf (dual_antitone (pieces_le W p)) (eq.le.trans inf_le_right))
      ((inf_le_inf upper le_rfl).trans_eq eq.symm)
  · exact fun x hx ↦ cells.2.1 x (upper hx)
  intro c
  obtain ⟨S,size,ok⟩ := cells.2.2 c
  exact ⟨S,size,fun x hx ↦ ok x (upper hx)⟩

end GroupOptimization.DeltaModularIP.Shared.Focus

/-! # Potentials for the elementary tests of a pair map -/

namespace GroupOptimization.DeltaModularIP.Shared.Focus

open Binary Matrix Relations
open scoped Classical

variable {E V : Type} [Fintype V] {A : Space E} {g : Bits E →ₗ[ZMod 2] Bits V}

/-- The extra vertex allows a zero test to be a loop even when the original
vertex set is empty. -/
private theorem endpoints (mapping : Pair.Mapping A g) (z : ListIndex A) :
    ∃ a b : Option V, ∀ y : Bits (Option V), g z.val ⬝ᵥ (y ∘ some) = y a + y b := by
  by_cases zero : g z.val = 0
  · refine ⟨none,none,fun y ↦ ?_⟩
    rw [zero,zero_dotProduct]
    exact (by decide : ∀ t : ZMod 2, 0 = t + t) _
  obtain ⟨v,_⟩ := Function.ne_iff.mp zero
  let : Nonempty V := ⟨v⟩
  have small : wt (g z.val) ≤ 2 := by
    rw [wt,← Nat.card_coe_set_eq]
    exact mapping.2 _ z.property
  obtain ⟨a,b,eq⟩ := Clique.Vertices.as_pair (mapping.1 _ z.property.1) small
  refine ⟨some a,some b,fun y ↦ ?_⟩
  rw [eq,Clique.ScalarChoices.pair_dot]
  rfl

theorem testGraph :
    open Finset Module Function Cap Saturation in
    open Block GroupOptimization.DeltaModularIP.Shared.Flag in
    ∀ {E V : Type} [Fintype E] [Fintype V] (A : Space E) (g : Bits E →ₗ[ZMod 2] Bits V),
      Pair.Mapping A g → Clique.Graphical ((dual (A ⊓ LinearMap.ker g)).map (tests A)) := by
  intro E V _ _ A g mapping
  choose a b read using endpoints mapping
  refine ⟨Option V,inferInstance,a,b,le_antisymm ?_ ?_⟩
  · rintro _ ⟨x,hx,rfl⟩
    let l := dotProductBilin (ZMod 2) (ZMod 2) x
    have kill (z) (hz : z ∈ A) (zero : g z = 0) : l z = 0 :=
      (dotProduct_comm x z).trans (mem_dual.mp hx z ⟨hz,LinearMap.mem_ker.mpr zero⟩)
    obtain ⟨y,hy⟩ := Clique.Scalar.potential kill
    let p : Bits (Option V) := fun i ↦ i.elim 0 y
    refine ⟨p,?_⟩
    funext z
    change p (a z) + p (b z) = z.val ⬝ᵥ x
    rw [← read z p,dotProduct_comm z.val x]
    exact (hy _ z.property.1).symm
  rintro _ ⟨y,rfl⟩
  let l := (dotProductBilin (ZMod 2) (ZMod 2) (y ∘ some)).comp g
  have kill (z) (_ : z ∈ A) (zero : (LinearMap.id : Bits E →ₗ[ZMod 2] Bits E) z = 0) :
      l z = 0 := by
    change z = 0 at zero
    rw [zero,map_zero]
  obtain ⟨x,hx⟩ := Clique.Scalar.potential kill
  have eq (z) (hz : z ∈ A) : z ⬝ᵥ x = g z ⬝ᵥ (y ∘ some) :=
    (hx z hz).symm.trans (dotProduct_comm _ _)
  refine ⟨x,mem_dual.mpr ?_,?_⟩
  · rintro z ⟨hz,hk⟩
    rw [eq z hz,LinearMap.mem_ker.mp hk,zero_dotProduct]
  funext z
  exact (eq z.val z.property.1).trans (read z y)

end GroupOptimization.DeltaModularIP.Shared.Focus

/-! # Graphic list at a tangle in a space close to regular -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Focus

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Block GroupOptimization.DeltaModularIP.Shared.Flag

variable {E M I J C : Type} {U W R : Space E} {Z : Space M} {X : Space I} {x y : Bits E}
    {S T D : Set E} {p : E → C} {q : C → Set M} {f : Bits E →ₗ[ZMod 2] Bits M}
    {P : Set E → Prop} {A : Set C} {c : C} {b k : ℕ}

theorem Model.graph [Fintype E] [Fintype C] (h : Model (dual W) p) :
    Clique.Graphical (W.map (tests (dual (pieces W p)))) := by
  obtain ⟨V,_,g,eq,cells⟩ := canonicalModel W p h
  have out := testGraph _ _ (Pair.Cells.mapping cells)
  rw [← eq,dual_dual] at out
  exact out

theorem graphicList :
    ∀ {E : Type} [Fintype E] (U R : Space E) (t : ℕ) (P : Set E → Prop),
      Regular R → distance U R ≤ t → Tangle U (2*t+10) P →
      ∃ (W : Space E) (C : Type) (_ : Fintype C) (p : E → C),
        (W = R ∨ W = dual R) ∧ Partition R P 2 p ∧ Partition U P (2*t+2) p ∧
        Clique.Graphical (W.map (tests (dual (pieces W p)))) := by
  intro E _ U R t P reg dist tan
  obtain ⟨W,C,_,p,polarity,rpart,upart,cells⟩ := nearCells U R t P reg dist tan
  exact ⟨W,C,inferInstance,p,polarity,rpart,upart,cells.graph⟩

end GroupOptimization.DeltaModularIP.Shared.Focus

end
