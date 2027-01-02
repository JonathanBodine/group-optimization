import GroupOptimization.DeltaModularIP.Shared.Journey.Posts

/-! # Binary paths with prescribed ends -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Angular

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations WallGraph Traversal Journey PairRepair Transport

variable {E V F I J K M X Y Z : Type} {d h m n t k l r b : ℕ}

def Sends [Fintype E] (a b : E → V) (z : Bits E) (x y : V) :=
  ∀ w : Bits V, Clique.cuts a b w ⬝ᵥ z = w x + w y

def Inside (a b : E → V) (z : Bits E) (A : Set V) :=
  ∀ e, z e ≠ 0 → a e ∈ A ∧ b e ∈ A

end GroupOptimization.DeltaModularIP.Shared.Angular

end

/-! # Face potentials in an annulus -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Angular

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations WallGraph Traversal Journey PairRepair Transport

variable {E V F I J K M X Y Z : Type} {d h m n t k l r b : ℕ}

def incident (a b : E → V) (x : V) (e : E) := a e = x ∨ b e = x

def uniform (a b : E → V) (c d : E → F) (x : V) (f : Bits F) (z : ZMod 2) :=
  ∀ e, incident a b x e → f (c e) = z ∧ f (d e) = z

structure Atlas [Fintype E] [Fintype V] [Fintype F] (a b : E → V)
    (p : Fin (m+1) → V) (y : Fin (n+1) → V) (c d : E → F)
    (q : Fin (m+1) → F) (r : Fin (n+1) → F) : Prop where
  sphere : Sphere (starts a (Sum.elim p y)) (ends b (Sum.elim p y) (after m) (after n))
    (faces c (Sum.elim q r)) (caps _ _ d)
  fan : ∀ (x : V) (f : Bits F), (∀ e, incident a b x e → f (c e) = f (d e)) →
    ∃ z, uniform a b c d x f z ∧ ∀ j, p j = x → f (q j) = z

def fence (a b : E → V) (c d : E → F) (q : I → F) (r : J → F) (R : Set V) :=
  ∃ f : Bits F, f ∘ q = 1 ∧ f ∘ r = 0 ∧ Inside a b (Clique.cuts c d f) R

end GroupOptimization.DeltaModularIP.Shared.Angular

end

/-! # Opening and closing a boundary step by face potentials -/

namespace GroupOptimization.DeltaModularIP.Shared.Angular

open Relations Matrix Binary WallGraph PairRepair Transport

variable {E V F : Type} [Fintype E] [Fintype V] [Fintype F] {m n : ℕ}
    {a b : E → V} {p : Fin (m+1) → V} {y : Fin (n+1) → V} {c d : E → F}
    {q : Fin (m+1) → F} {r : Fin (n+1) → F}

private theorem face_test (atlas : Atlas a b p y c d q r) (i : Fin (m+1))
    (z : Bits E) (w : Bits (Fin (n+1))) :
    Sum.elim z (Sum.elim (Pi.single i 1) w) ∈ graph (faces c (Sum.elim q r)) (caps _ _ d) ↔
    ∀ x : Bits V, Clique.cuts a b x ⬝ᵥ z =
      (x (p i) + x (p (after m i))) + cyclic n (x ∘ y) ⬝ᵥ w := by
  have eq := congrArg dual ((sphereDual _ _ _ _).mp atlas.sphere)
  rw [dual_dual] at eq
  rw [← eq,mem_dual]
  have eval (x : Bits V) :
      Clique.cuts (starts a (Sum.elim p y)) (ends b (Sum.elim p y) (after m) (after n)) x
        ⬝ᵥ Sum.elim z (Sum.elim (Pi.single i 1) w) =
        Clique.cuts a b x ⬝ᵥ z + ((x (p i) + x (p (after m i))) +
          cyclic n (x ∘ y) ⬝ᵥ w) := by
    rw [dotProduct,Fintype.sum_sum_type,Fintype.sum_sum_type]
    change Clique.cuts a b x ⬝ᵥ z +
      (cyclic m (x ∘ p) ⬝ᵥ Pi.single i 1 + cyclic n (x ∘ y) ⬝ᵥ w) = _
    rw [dotProduct_single,mul_one]
    rfl
  have zero : ∀ a b : ZMod 2, a + b = 0 ↔ a = b := by decide
  constructor
  · intro h x
    have h' := h _ ⟨x,rfl⟩
    rwa [eval,zero] at h'
  rintro h _ ⟨x,rfl⟩
  rw [eval,zero]
  exact h x

theorem openFace :
    open Finset Module Function Cap Saturation in
    open scoped Classical in
    open Traversal Journey in
    ∀ {E V F : Type} [Fintype E] [Fintype V] [Fintype F] {m n : ℕ}
      {a b : E → V} {p : Fin (m+1) → V} {y : Fin (n+1) → V} {c d : E → F}
      {q : Fin (m+1) → F} {r : Fin (n+1) → F}, Atlas a b p y c d q r →
      ∀ i j k (z w : Bits E), Sends a b z (p i) (y j) →
        Sends a b w (p (after m i)) (y k) →
        ∃ f : Bits F, f ∘ q = Pi.single i 1 ∧ Clique.cuts c d f = z + w := by
  intro E V F _ _ _ m n a b p y c d q r atlas i j k z w hz hw
  let atPos (i : Fin (n+1)) : Bits (Fin (n+1)) →ₗ[ZMod 2] ZMod 2 := LinearMap.proj i
  let diff := atPos j + atPos k
  have kill (x) (_ : x ∈ (⊤ : Space (Fin (n+1)))) (h : cyclic n x = 0) : diff x = 0 := by
    obtain ⟨v,constant⟩ := (cycleLaws n).1 x h
    change x j + x k = 0
    rw [constant,constant,CharTwo.add_self_eq_zero]
  obtain ⟨u,read⟩ := descendDot ⊤ (cyclic n) diff kill
  have mem := (face_test atlas i (z+w) u).mpr (by
    intro x
    rw [dotProduct_add,hz x,hw x,← read (x ∘ y) trivial]
    change _ = _ + (x (y j) + x (y k))
    ac_rfl)
  obtain ⟨g,eq⟩ := mem
  refine ⟨fun v ↦ g (.inl v) + g (.inr false),?_,?_⟩
  · exact funext fun l ↦ congrFun eq (.inr (.inl l))
  funext e
  change (g (.inl (c e)) + g (.inr false)) + (g (.inl (d e)) + g (.inr false)) = _
  rw [add_add_add_comm,CharTwo.add_self_eq_zero,add_zero]
  exact congrFun eq (.inl e)

theorem closeFace :
    open Finset Module Function Cap Saturation in
    open scoped Classical in
    open Traversal Journey in
    ∀ {E V F : Type} [Fintype E] [Fintype V] [Fintype F] {m n : ℕ}
      {a b : E → V} {p : Fin (m+1) → V} {y : Fin (n+1) → V} {c d : E → F}
      {q : Fin (m+1) → F} {r : Fin (n+1) → F}, Atlas a b p y c d q r →
      ∀ i (f : Bits F), f ∘ q = Pi.single i 1 → f ∘ r = 0 →
      Sends a b (Clique.cuts c d f) (p i) (p (after m i)) := by
  intro E V F _ _ _ m n a b p y c d q r atlas i f outer inner
  have mem : Sum.elim (Clique.cuts c d f) (Sum.elim (Pi.single i 1) (0 : Bits (Fin (n+1)))) ∈
      graph (faces c (Sum.elim q r)) (caps _ _ d) := by
    refine ⟨Sum.elim f 0,?_⟩
    funext e
    rcases e with e | (j | k)
    · rfl
    · exact (add_zero (f (q j))).trans (congrFun outer j)
    exact (add_zero (f (r k))).trans (congrFun inner k)
  intro x
  simpa only [dotProduct_zero,add_zero] using (face_test atlas i _ _).mp mem x

end GroupOptimization.DeltaModularIP.Shared.Angular

/-! # Connecting two paths across a selected ring -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Angular

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations WallGraph Traversal Journey PairRepair Transport

variable {E V F I J K M X Y Z : Type} {d h m n t k l r b : ℕ}

def internal (a b : E → V) (A : Set V) := {e | a e ∈ A ∧ b e ∈ A}

structure Bridge (a b : E → V) (Z : Set E) (A B C : Set V) : Prop where
  tied : Tied a b Z C
  start : meets A C
  stop : Disjoint C B
  last : ∃ x ∈ C, ∃ y ∈ B, Adj a b Z x y ∧ Tied a b Z (insert y (C \ A))

end GroupOptimization.DeltaModularIP.Shared.Angular

end

/-! # Joining two sets using only the selected edges -/

namespace GroupOptimization.DeltaModularIP.Shared.Angular

open WallGraph Traversal

private theorem singleton {E V : Type} (a b : E → V) (Z : Set E) (x : V) :
    Tied a b Z {x} := by
  rintro w _ u (rfl : u = x) v (rfl : v = u)
  rfl

theorem bridgeCut :
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open Relations Journey PairRepair Transport in
    ∀ {E V : Type} (a b : E → V) (Z : Set E) (A B S : Set V), Disjoint A B →
      Tied a b (Z ∪ internal a b A ∪ internal a b B) S → meets A S → meets B S →
      ∃ C, Bridge a b Z A B C := by
  rintro E V a b Z A B S apart tied ⟨s,sa,ss⟩ ⟨t,tb,ts⟩
  by_contra no
  -- The last visit to A starts a fresh segment. Its tail stays connected
  -- after appending any next vertex along a selected edge.
  let K : Set V := {x | ∃ C, x ∈ C ∧ Tied a b Z C ∧ meets A C ∧ Disjoint C B ∧
    ∀ y, Adj a b Z x y → Tied a b Z (insert y (C \ A))}
  have base (x : V) (hx : x ∈ A) : x ∈ K := by
    have sub : ({x} : Set V) ⊆ A := Set.singleton_subset_iff.mpr hx
    refine ⟨{x},Set.mem_singleton x,singleton a b Z x,⟨x,hx,Set.mem_singleton x⟩,
      apart.mono_left sub,?_⟩
    intro y _
    rw [Set.sdiff_eq_empty.mpr sub]
    simpa using singleton a b Z y
  have all : S ⊆ K := by
    apply tied.closed K ss (base s sa)
    rintro x _ ⟨C,hx,connected,start,stop,tail⟩ y _ ⟨e,he,link⟩
    by_cases ha : y ∈ A
    · exact base y ha
    have xb := Set.disjoint_left.mp stop hx
    have edge : Adj a b Z x y := by
      rcases he with (hz | inside) | inside
      · exact ⟨e,hz,link⟩
      · rcases link with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
        · exact (ha inside.2).elim
        exact (ha inside.1).elim
      rcases link with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · exact (xb inside.1).elim
      exact (xb inside.2).elim
    have extend := tail y edge
    have yb : y ∉ B := fun h ↦ no ⟨C,connected,start,stop,x,hx,y,h,edge,extend⟩
    obtain ⟨u,hu,cu⟩ := start
    refine ⟨insert y C,Set.mem_insert _ _,connected.adjoin hx edge,
      ⟨u,hu,Set.mem_insert_of_mem _ cu⟩,?_,?_⟩
    · apply Set.disjoint_left.mpr
      rintro z (rfl|hz)
      · exact yb
      exact Set.disjoint_left.mp stop hz
    intro z adj
    have eq : insert y C \ A = insert y (C \ A) := by
      ext w
      simp only [Set.mem_sdiff,Set.mem_insert_iff]
      grind
    rw [eq]
    exact extend.adjoin (Set.mem_insert _ _) adj
  obtain ⟨C,hc,_,_,stop,_⟩ := all ts
  exact Set.disjoint_left.mp stop hc tb

theorem bridgeEdge :
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open Relations Journey PairRepair Transport in
    ∀ {E V : Type} {a b : E → V} {Z : Set E} {A B C : Set V},
      Bridge a b Z A B C → C ⊆ vertices a b Z := by
  intro E V a b Z A B C bridge
  obtain ⟨x,hx,y,_,⟨e,he,link⟩,_⟩ := bridge.last
  have start : x ∈ vertices a b Z := by
    rcases link with ⟨h,_⟩ | ⟨_,h⟩
    · exact Or.inl ⟨e,he,h⟩
    exact Or.inr ⟨e,he,h⟩
  apply bridge.tied.closed _ hx start
  rintro i _ _ j _ ⟨f,hf,⟨_,h⟩ | ⟨h,_⟩⟩
  · exact Or.inr ⟨f,hf,h⟩
  exact Or.inl ⟨f,hf,h⟩

end GroupOptimization.DeltaModularIP.Shared.Angular

/-! # A face potential for each pair of neighboring paths -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Angular

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations WallGraph Traversal Journey PairRepair Transport

variable {E V F I J K M X Y Z : Type} {d h m n t k l r b : ℕ}

def cutOut (a b : E → V) (c d : E → F) (f : Bits F) (R : Set V) :=
  {e | e ∈ internal a b R ∧ f (c e) = 1 ∧ f (d e) = 1}

def tracks {a b : E → V} {p : Fin (m+1) → V} {Y : Set V}
    (Q : Family a b p Y) (i : Fin (m+1)) := (Q.line i).used

def off (i j : Fin (m+1)) := i ≠ j ∧ after m i ≠ j

structure Sector (a b : E → V) (c d : E → F) (P : Fin (m+1) → Set V)
    (q : Fin (m+1) → F) (i : Fin (m+1)) (f : Bits F) : Prop where
  atRim : f ∘ q = Pi.single i 1
  change : ∀ e, f (c e) ≠ f (d e) →
    e ∈ internal a b (P i) ∨ e ∈ internal a b (P (after m i))
  dark : ∀ j, off i j → ∀ x ∈ P j, uniform a b c d x f 0

end GroupOptimization.DeltaModularIP.Shared.Angular

end

/-! # Sending binary edge vectors and detecting their connected supports -/

namespace GroupOptimization.DeltaModularIP.Shared.Angular

open Relations WallGraph Traversal
open scoped Classical

theorem send :
    open Finset Matrix Module Binary Function Cap Saturation in
    open Journey PairRepair Transport in
    ∀ {E V : Type} [Fintype E] (a b : E → V) (A : Set V),
      whole a b A → ∀ x ∈ A, ∀ y ∈ A, ∃ z, Sends a b z x y ∧ Inside a b z A := by
  intro E V _ a b A tied x hx y hy
  let S := {v | ∃ z, Sends a b z x v ∧ Inside a b z A}
  have start : x ∈ S := by
    refine ⟨0,?_,?_⟩
    · intro w
      rw [dotProduct_zero,CharTwo.add_self_eq_zero]
    · exact fun _ h ↦ (h rfl).elim
  apply Tied.closed tied S hx start _ hy
  rintro u hu ⟨z,hz,inside⟩ v hv ⟨e,_,edge⟩
  refine ⟨z + Pi.single e 1,?_,?_⟩
  · intro w
    have step : Clique.cuts a b w e = w u + w v := by
      change w (a e) + w (b e) = _
      rcases edge with ⟨l,r⟩ | ⟨l,r⟩
      · rw [l,r]
      · rw [l,r,add_comm]
    rw [dotProduct_add,hz,dotProduct_single,mul_one,step,← add_assoc,
      add_assoc (w x),CharTwo.add_self_eq_zero,add_zero]
  · intro i hit
    by_cases eq : i = e
    · subst i
      rcases edge with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · exact ⟨hu,hv⟩
      · exact ⟨hv,hu⟩
    · exact inside i (by simpa only [Pi.add_apply,Pi.single_eq_of_ne eq,add_zero] using hit)

theorem follow :
    open Finset Matrix Module Binary Function Cap Saturation in
    open Journey PairRepair Transport in
    ∀ {E V : Type} [Fintype E] (a b : E → V) (z : Bits E) (x y : V),
      Sends a b z x y → ∃ A, Tied a b {e | z e ≠ 0} A ∧ x ∈ A ∧ y ∈ A := by
  intro E V _ a b z x y sends
  let X := {e | z e ≠ 0}
  let A := sector a b X Set.univ {x}
  have seed : Tied a b X {x} := by
    rintro w _ _ rfl _ rfl
    rfl
  have component := makeComponent a b X Set.univ {x} (Set.subset_univ _) seed
  have hx : x ∈ A := component.contains (Set.mem_singleton _)
  refine ⟨A,component.tied,hx,?_⟩
  by_contra hy
  let w : Bits V := fun v ↦ if v ∈ A then 1 else 0
  have zero : Clique.cuts a b w ⬝ᵥ z = 0 := by
    refine Finset.sum_eq_zero ?_
    intro e _
    by_cases h : z e = 0
    · rw [h,mul_zero]
    have step : Adj a b X (a e) (b e) := ⟨e,h,.inl ⟨rfl,rfl⟩⟩
    have eq : a e ∈ A ↔ b e ∈ A :=
      ⟨fun ha ↦ component.extend _ ha _ trivial step,
       fun hb ↦ component.extend _ hb _ trivial step.flip⟩
    change (w (a e) + w (b e)) * z e = 0
    simp only [w,eq,CharTwo.add_self_eq_zero,zero_mul]
  rw [sends w] at zero
  simp [w,hx,hy] at zero

end GroupOptimization.DeltaModularIP.Shared.Angular

/-! # The sector opened by two neighboring tracks -/

namespace GroupOptimization.DeltaModularIP.Shared.Angular

open Relations WallGraph Traversal Journey PairRepair
open scoped Classical

variable {E V F : Type} {m n : ℕ} {a b : E → V} {p : Fin (m+1) → V}
    {y : Fin (n+1) → V} {c d : E → F} {q : Fin (m+1) → F} {r : Fin (n+1) → F}

private theorem connected {Y : Set V} (Q : Family a b p Y) (i : Fin (m+1)) :
    Tied a b Set.univ (tracks Q i) := by
  have full : Set.Icc 0 (Fin.last (Q.line i).n) = Set.univ :=
    Set.eq_univ_of_forall fun _ ↦ ⟨Fin.zero_le _,Fin.le_last _⟩
  have path := traceWalk a b Set.univ _ _ (Q.line i).walk 0 _ (Fin.zero_le (Fin.last _))
  rw [full,Set.image_univ] at path
  exact path

private theorem on_track [Fintype E] (Q : Family a b p (Set.range y)) (i : Fin (m+1)) :
    ∃ j z, Sends a b z (p i) (y j) ∧ Inside a b z (tracks Q i) := by
  obtain ⟨j,eq⟩ := Q.finish i
  exact ⟨j,send a b _ (connected Q i) _ ⟨0,Q.start i⟩ _ ⟨_,eq.symm⟩⟩

private theorem unlit [Fintype E] [Fintype V] [Fintype F]
    (atlas : Atlas a b p y c d q r) (Q : Family a b p (Set.range y))
    (i : Fin (m+1)) (f : Bits F) (rim : f ∘ q = Pi.single i 1)
    (change : ∀ e, f (c e) ≠ f (d e) →
      e ∈ internal a b (tracks Q i) ∨ e ∈ internal a b (tracks Q (after m i)))
    (j : Fin (m+1)) (apart : off i j) :
    ∀ x ∈ tracks Q j, uniform a b c d x f 0 := by
  have localFan (x : V) (hx : x ∈ tracks Q j) :
      ∃ z, uniform a b c d x f z ∧ ∀ k, p k = x → f (q k) = z := by
    apply atlas.fan
    intro e hit
    have avoid (k) (ne : k ≠ j) (he : e ∈ internal a b (tracks Q k)) : False := by
      apply Set.disjoint_right.mp (Q.dis ne) hx
      rcases hit with rfl | rfl
      · exact he.1
      · exact he.2
    exact by_contra fun ne ↦ (change e ne).elim (avoid _ apart.1) (avoid _ apart.2)
  have start : p j ∈ tracks Q j := ⟨0,Q.start j⟩
  have dark : uniform a b c d (p j) f 0 := by
    obtain ⟨z,hz,eq⟩ := localFan _ start
    have zero : z = 0 :=
      (eq j rfl).symm.trans ((congrFun rim j).trans (Pi.single_eq_of_ne apart.1.symm _))
    exact zero ▸ hz
  apply (connected Q j).closed {x | uniform a b c d x f 0} start dark
  rintro x _ (hx : uniform a b c d x f 0) w hw ⟨e,_,edge⟩
  obtain ⟨z,hz,_⟩ := localFan w hw
  have hit : incident a b x e ∧ incident a b w e := by
    rcases edge with ⟨l,r⟩ | ⟨l,r⟩
    · exact ⟨.inl l,.inr r⟩
    · exact ⟨.inr r,.inl l⟩
  have zero := (hz e hit.2).1.symm.trans (hx e hit.1).1
  exact zero ▸ hz

theorem sectorsOf (openFace : (
    open Finset Matrix Module Binary Function Cap Saturation in
    open Transport in
    ∀ {E V F : Type} [Fintype E] [Fintype V] [Fintype F] {m n : ℕ}
      {a b : E → V} {p : Fin (m+1) → V} {y : Fin (n+1) → V} {c d : E → F}
      {q : Fin (m+1) → F} {r : Fin (n+1) → F}, Atlas a b p y c d q r →
      ∀ i j k (z w : Bits E), Sends a b z (p i) (y j) →
        Sends a b w (p (after m i)) (y k) →
        ∃ f : Bits F, f ∘ q = Pi.single i 1 ∧ Clique.cuts c d f = z + w)) :
    open Finset Matrix Module Binary Function Cap Saturation in
    open Transport in
    ∀ {E V F : Type} [Fintype E] [Fintype V] [Fintype F] {m n : ℕ}
      {a b : E → V} {p : Fin (m+1) → V} {y : Fin (n+1) → V} {c d : E → F}
      {q : Fin (m+1) → F} {r : Fin (n+1) → F}, Atlas a b p y c d q r →
      ∀ (Q : Family a b p (Set.range y)) i, ∃ f, Sector a b c d (tracks Q) q i f := by
  intro E V F _ _ _ m n a b p y c d q r atlas Q i
  obtain ⟨j,z,sendZ,insideZ⟩ := on_track Q i
  obtain ⟨k,w,sendW,insideW⟩ := on_track Q (after m i)
  obtain ⟨f,rim,eq⟩ := openFace atlas i j k z w sendZ sendW
  have change (e) (ne : f (c e) ≠ f (d e)) :
      e ∈ internal a b (tracks Q i) ∨ e ∈ internal a b (tracks Q (after m i)) := by
    by_cases h : z e = 0
    · right
      apply insideW
      intro zero
      have val : f (c e) + f (d e) = z e + w e := congrFun eq e
      rw [h,zero,add_zero] at val
      exact ne ((by decide : ∀ x y : ZMod 2, x + y = 0 → x = y) _ _ val)
    · exact .inl (insideZ e h)
  exact ⟨f,rim,change,unlit atlas Q i f rim change⟩

end GroupOptimization.DeltaModularIP.Shared.Angular

/-! # Cutting a bridge from the product of the fence and sector potentials -/

namespace GroupOptimization.DeltaModularIP.Shared.Angular

open Relations WallGraph PairRepair

theorem crossingOf (bridgeCut : (
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open Traversal Journey Transport in
    ∀ {E V : Type} (a b : E → V) (Z : Set E) (A B S : Set V), Disjoint A B →
      Tied a b (Z ∪ internal a b A ∪ internal a b B) S → meets A S → meets B S →
      ∃ C, Bridge a b Z A B C)) :
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open Traversal Journey Transport in
    ∀ {E V F : Type} [Fintype E] [Fintype V] [Fintype F] {m n : ℕ}
      {a b : E → V} {p : Fin (m+1) → V} {y : Fin (n+1) → V} {c d : E → F}
      {q : Fin (m+1) → F} {r : Fin (n+1) → F}, Atlas a b p y c d q r →
      ∀ (Q : Family a b p (Set.range y)) (R : Set V), fence a b c d q r R →
      ∀ i f, Sector a b c d (tracks Q) q i f → i ≠ after m i →
        ∃ C, Bridge a b (cutOut a b c d f R) (tracks Q i) (tracks Q (after m i)) C := by
  rintro E V F _ _ _ m n a b p y c d q r atlas Q R ⟨g,outer,inner,inside⟩ i f sector ne
  have atQ : (f * g) ∘ q = Pi.single i 1 := by
    change (f ∘ q) * (g ∘ q) = _
    rw [outer,mul_one,sector.atRim]
  have atR : (f * g) ∘ r = 0 := by
    change (f ∘ r) * (g ∘ r) = _
    rw [inner,mul_zero]
  have sends := closeFace atlas i (f * g) atQ atR
  obtain ⟨S,tied,left,right⟩ := follow a b _ _ _ sends
  have start (j) : p j ∈ tracks Q j := ⟨0,Q.start j⟩
  refine bridgeCut a b _ _ _ S (Q.dis ne) (tied.more ?_)
    ⟨_,start i,left⟩ ⟨_,start (after m i),right⟩
  intro e he
  by_cases same : f (c e) = f (d e)
  · change f (c e) * g (c e) + f (d e) * g (d e) ≠ 0 at he
    rw [← same] at he
    have bits : ∀ t x y : ZMod 2, t * x + t * y ≠ 0 → t = 1 ∧ x + y ≠ 0 := by decide
    obtain ⟨lit,hit⟩ := bits _ _ _ he
    exact .inl (.inl ⟨inside e hit,lit,same.symm.trans lit⟩)
  exact (sector.change e same).imp Or.inr id

end GroupOptimization.DeltaModularIP.Shared.Angular

/-! # Excluding other tracks and propagating zero face values -/

namespace GroupOptimization.DeltaModularIP.Shared.Angular

open PairRepair

theorem avoid :
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open Relations WallGraph Traversal Journey Transport in
    ∀ {E V F : Type} {m : ℕ} {a b : E → V} {c d : E → F}
      {q : Fin (m+1) → F} {P : Fin (m+1) → Set V} {i : Fin (m+1)} {f : Bits F}
      {R C : Set V}, Sector a b c d P q i f →
      Bridge a b (cutOut a b c d f R) (P i) (P (after m i)) C →
      C ⊆ R ∧ ∀ j, i ≠ j → Disjoint C (P j) := by
  intro E V F m a b c d q P i f R C sector bridge
  have edge (x) (hx : x ∈ C) : ∃ e ∈ cutOut a b c d f R, incident a b x e := by
    rcases bridgeEdge bridge hx with ⟨e,he,h⟩ | ⟨e,he,h⟩
    · exact ⟨e,he,.inl h⟩
    exact ⟨e,he,.inr h⟩
  constructor
  · intro x hx
    obtain ⟨e,he,rfl|rfl⟩ := edge x hx
    · exact he.1.1
    exact he.1.2
  intro j ne
  by_cases next : after m i = j
  · exact next ▸ bridge.stop
  apply Set.disjoint_left.mpr
  intro x hx hp
  obtain ⟨e,he,touch⟩ := edge x hx
  exact one_ne_zero (he.2.1.symm.trans (sector.dark j ⟨ne,next⟩ x hp e touch).1)

theorem propagate :
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open Relations WallGraph Traversal Journey Transport in
    ∀ {E V F : Type} [Fintype E] [Fintype V] [Fintype F] {m n : ℕ}
      {a b : E → V} {p : Fin (m+1) → V} {y : Fin (n+1) → V} {c d : E → F}
      {q : Fin (m+1) → F} {r : Fin (n+1) → F}, Atlas a b p y c d q r →
      ∀ {P : Fin (m+1) → Set V} {i : Fin (m+1)} {f : Bits F},
      Sector a b c d P q i f → ∀ {Z : Set E} {A : Set V},
      Tied a b Z A → Disjoint A (P i) → Disjoint A (P (after m i)) →
      (∃ x ∈ A, uniform a b c d x f 0) → ∀ x ∈ A, uniform a b c d x f 0 := by
  rintro E V F _ _ _ m n a b p y c d q r atlas P i f sector Z A tied left right ⟨x,hx,start⟩
  have same (v) (hv : v ∈ A) (e) (touch : incident a b v e) : f (c e) = f (d e) := by
    by_contra ne
    rcases sector.change e ne with h | h
    · apply Set.disjoint_left.mp left hv
      rcases touch with rfl | rfl
      · exact h.1
      exact h.2
    apply Set.disjoint_left.mp right hv
    rcases touch with rfl | rfl
    · exact h.1
    exact h.2
  refine fun v hv ↦ tied.closed {u | uniform a b c d u f 0} hx start ?_ hv
  rintro u _ (zero : uniform a b c d u f 0) v hv ⟨e,_,link⟩
  have touch : incident a b u e ∧ incident a b v e := by
    rcases link with ⟨l,r⟩ | ⟨l,r⟩
    · exact ⟨.inl l,.inr r⟩
    exact ⟨.inr r,.inl l⟩
  obtain ⟨z,value,_⟩ := atlas.fan v f (same v hv)
  have eq := (value e touch.2).1.symm.trans (zero e touch.1).1
  exact eq ▸ value

theorem distinct :
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open Relations WallGraph Traversal Journey Transport in
    ∀ {m : ℕ}, 2 ≤ m → ∀ i : Fin (m+1), i ≠ after m i ∧
      ∀ j, i ≠ j → off j i ∨ off j (after m i) := by
  intro m size i
  have step (t : Fin (m+1)) : (after m t).val = t.val + 1 ∨
      (t.val = m ∧ (after m t).val = 0) := by
    cases t using Fin.lastCases <;> simp [after]
  have si := step i
  constructor
  · omega
  intro j ne
  have sj := step j
  unfold off
  omega

end GroupOptimization.DeltaModularIP.Shared.Angular

/-! # Distinct sectors have disjoint bridges -/

namespace GroupOptimization.DeltaModularIP.Shared.Angular

open PairRepair

theorem separateOf (avoid : (
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open Relations WallGraph Traversal Journey Transport in
    ∀ {E V F : Type} {m : ℕ} {a b : E → V} {c d : E → F}
      {q : Fin (m+1) → F} {P : Fin (m+1) → Set V} {i : Fin (m+1)} {f : Bits F}
      {R C : Set V}, Sector a b c d P q i f →
      Bridge a b (cutOut a b c d f R) (P i) (P (after m i)) C →
      C ⊆ R ∧ ∀ j, i ≠ j → Disjoint C (P j))) (propagate : (
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open Relations WallGraph Traversal Journey Transport in
    ∀ {E V F : Type} [Fintype E] [Fintype V] [Fintype F] {m n : ℕ}
      {a b : E → V} {p : Fin (m+1) → V} {y : Fin (n+1) → V} {c d : E → F}
      {q : Fin (m+1) → F} {r : Fin (n+1) → F}, Atlas a b p y c d q r →
      ∀ {P : Fin (m+1) → Set V} {i : Fin (m+1)} {f : Bits F},
      Sector a b c d P q i f → ∀ {Z : Set E} {A : Set V},
      Tied a b Z A → Disjoint A (P i) → Disjoint A (P (after m i)) →
      (∃ x ∈ A, uniform a b c d x f 0) → ∀ x ∈ A, uniform a b c d x f 0)) (distinct : (
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open Relations WallGraph Traversal Journey Transport in
    ∀ {m : ℕ}, 2 ≤ m → ∀ i : Fin (m+1), i ≠ after m i ∧
      ∀ j, i ≠ j → off j i ∨ off j (after m i))) :
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open Relations WallGraph Traversal Journey Transport in
    ∀ {E V F : Type} [Fintype E] [Fintype V] [Fintype F] {m n : ℕ}
      {a b : E → V} {p : Fin (m+1) → V} {y : Fin (n+1) → V} {c d : E → F}
      {q : Fin (m+1) → F} {r : Fin (n+1) → F}, Atlas a b p y c d q r →
      2 ≤ m → ∀ {P : Fin (m+1) → Set V}, Pairwise (fun i j ↦ Disjoint (P i) (P j)) →
      ∀ {R C D : Set V} {i j : Fin (m+1)} {f g : Bits F}, i ≠ j →
      Sector a b c d P q i f → Sector a b c d P q j g →
      Bridge a b (cutOut a b c d f R) (P i) (P (after m i)) C →
      Bridge a b (cutOut a b c d g R) (P j) (P (after m j)) D →
      Disjoint C D := by
  intro E V F _ _ _ m n a b p y c d q r atlas size P apart R C D i j f g ne si sj ci dj
  have away := (avoid si ci).2
  apply Set.disjoint_left.mpr
  intro x xc xd
  have dark : uniform a b c d x g 0 := by
    rcases (distinct size i).2 j ne with left | right
    · obtain ⟨z,zi,zc⟩ := ci.start
      exact propagate atlas sj ci.tied (away j ne) (away _ left.2.symm)
        ⟨z,zc,sj.dark i left z zi⟩ x xc
    obtain ⟨_,_,z,zi,_,tail⟩ := ci.last
    have dis (k) (hk : k ≠ after m i) : Disjoint (insert z (C \ P i)) (P k) := by
      apply Set.disjoint_left.mpr
      rintro w (rfl | hw) wk
      · exact Set.disjoint_left.mp (apart hk) wk zi
      by_cases eq : i = k
      · exact hw.2 (eq.symm ▸ wk)
      exact Set.disjoint_left.mp (away k eq) hw.1 wk
    have miss := Set.disjoint_left.mp ((avoid sj dj).2 i ne.symm) xd
    exact propagate atlas sj tail (dis j right.1) (dis _ right.2)
      ⟨z,Set.mem_insert _ _,sj.dark _ right z zi⟩ x (Set.mem_insert_of_mem _ ⟨xc,miss⟩)
  have lit : ∃ e, incident a b x e ∧ g (c e) = 1 := by
    rcases bridgeEdge dj xd with ⟨e,he,h⟩ | ⟨e,he,h⟩
    · exact ⟨e,Or.inl h,he.2.1⟩
    exact ⟨e,Or.inr h,he.2.1⟩
  obtain ⟨e,inc,one⟩ := lit
  exact zero_ne_one ((dark e inc).1.symm.trans one)

end GroupOptimization.DeltaModularIP.Shared.Angular

/-! # Simultaneous connections in the sectors of an annulus -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Angular

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations WallGraph Traversal Journey PairRepair Transport

variable {E V F I J K M X Y Z : Type} {d h m n t k l r b : ℕ}

theorem sectors :
    ∀ {E V F : Type} [Fintype E] [Fintype V] [Fintype F] {m n : ℕ}
      {a b : E → V} {p : Fin (m+1) → V} {y : Fin (n+1) → V} {c d : E → F}
      {q : Fin (m+1) → F} {r : Fin (n+1) → F}, Atlas a b p y c d q r →
      ∀ (Q : Family a b p (Set.range y)) i, ∃ f, Sector a b c d (tracks Q) q i f := sectorsOf openFace

theorem crossing :
    ∀ {E V F : Type} [Fintype E] [Fintype V] [Fintype F] {m n : ℕ}
      {a b : E → V} {p : Fin (m+1) → V} {y : Fin (n+1) → V} {c d : E → F}
      {q : Fin (m+1) → F} {r : Fin (n+1) → F}, Atlas a b p y c d q r →
      ∀ (Q : Family a b p (Set.range y)) (R : Set V), fence a b c d q r R →
      ∀ i f, Sector a b c d (tracks Q) q i f → i ≠ after m i →
        ∃ C, Bridge a b (cutOut a b c d f R) (tracks Q i) (tracks Q (after m i)) C := crossingOf bridgeCut

theorem connectOf (distinct : (
    ∀ {m : ℕ}, 2 ≤ m → ∀ i : Fin (m+1), i ≠ after m i ∧
      ∀ j, i ≠ j → off j i ∨ off j (after m i))) (avoid : (
    ∀ {E V F : Type} {m : ℕ} {a b : E → V} {c d : E → F}
      {q : Fin (m+1) → F} {P : Fin (m+1) → Set V} {i : Fin (m+1)} {f : Bits F}
      {R C : Set V}, Sector a b c d P q i f →
      Bridge a b (cutOut a b c d f R) (P i) (P (after m i)) C →
      C ⊆ R ∧ ∀ j, i ≠ j → Disjoint C (P j))) (separate : (
    ∀ {E V F : Type} [Fintype E] [Fintype V] [Fintype F] {m n : ℕ}
      {a b : E → V} {p : Fin (m+1) → V} {y : Fin (n+1) → V} {c d : E → F}
      {q : Fin (m+1) → F} {r : Fin (n+1) → F}, Atlas a b p y c d q r →
      2 ≤ m → ∀ {P : Fin (m+1) → Set V}, Pairwise (fun i j ↦ Disjoint (P i) (P j)) →
      ∀ {R C D : Set V} {i j : Fin (m+1)} {f g : Bits F}, i ≠ j →
      Sector a b c d P q i f → Sector a b c d P q j g →
      Bridge a b (cutOut a b c d f R) (P i) (P (after m i)) C →
      Bridge a b (cutOut a b c d g R) (P j) (P (after m j)) D →
      Disjoint C D)) :
    ∀ {E V F : Type} [Fintype E] [Fintype V] [Fintype F] {m n : ℕ}
      {a b : E → V} {p : Fin (m+1) → V} {y : Fin (n+1) → V} {c d : E → F}
      {q : Fin (m+1) → F} {r : Fin (n+1) → F}, Atlas a b p y c d q r →
      2 ≤ m → ∀ (Q : Family a b p (Set.range y)) (R : Set V), fence a b c d q r R →
      ∃ C, Links Q R C := by
  intro E V F _ _ _ m n a b p y c d q r chart big Q R ring
  choose f good using sectors chart Q
  choose C ok using fun i ↦ crossing chart Q R ring i (f i) (good i) (distinct big i).1
  have stays := fun i ↦ avoid (good i) (ok i)
  refine ⟨C,fun i ↦ (stays i).1,fun i ↦ (ok i).tied.more (Set.subset_univ _),?_,
    fun i ↦ (ok i).start,?_,fun i ↦ (stays i).2⟩
  · intro i j ne
    exact separate chart big Q.dis ne (good i) (good j) (ok i) (ok j)
  intro i
  obtain ⟨x,hx,z,hz,⟨e,he,edge⟩,_⟩ := (ok i).last
  refine ⟨x,hx,z,⟨?_,hz⟩,e,Set.mem_univ _,edge⟩
  rcases edge with ⟨_,rfl⟩|⟨rfl,_⟩
  · exact he.1.2
  · exact he.1.1

end GroupOptimization.DeltaModularIP.Shared.Angular

end

/-! # Assembling a rooted cylinder from ordered roads and ring connections -/

namespace GroupOptimization.DeltaModularIP.Shared.Angular

open Journey Traversal

theorem tubeOf (connect : (
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open Relations WallGraph PairRepair Transport in
    ∀ {E V F : Type} [Fintype E] [Fintype V] [Fintype F] {m n : ℕ}
      {a b : E → V} {p : Fin (m+1) → V} {y : Fin (n+1) → V} {c d : E → F}
      {q : Fin (m+1) → F} {r : Fin (n+1) → F}, Atlas a b p y c d q r →
      2 ≤ m → ∀ (Q : Family a b p (Set.range y)) (R : Set V), fence a b c d q r R →
      ∃ C, Links Q R C)) :
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open Relations WallGraph PairRepair Transport in
    ∀ {E V F : Type} [Fintype E] [Fintype V] [Fintype F] {m n : ℕ}
      {a b : E → V} {p : Fin (m+1) → V} {y : Fin (n+1) → V} {c d : E → F}
      {q : Fin (m+1) → F} {r : Fin (n+1) → F}, Atlas a b p y c d q r →
      2 ≤ m → ∀ {h k : ℕ} (R : Fin k → Set V),
      Nest a b p (Set.range y) R → (∀ i, fence a b c d q r (R i)) →
      Paths a b p (Set.range y) → (m+3)*(h+1) ≤ k →
      ∃ B : Cylinder.Site m h → Set V, Model a b Set.univ Cylinder.origin Cylinder.dest B ∧
        ∀ i, p i ∈ B (Cylinder.contacts h i) := by
  intro E V F _ _ _ m n a b p y c d q r atlas size h k R nest fences paths large
  obtain ⟨Q,s,proper⟩ := ordered (t := h+1) a b p _ R nest paths large
  choose C links using fun j : Fin (h+1) ↦ connect atlas size Q (R (s j)) (fences (s j))
  have hit (i) (j : Fin (h+1)) : meets ((R ∘ s) j) (Q.line i).used := by
    obtain ⟨x,hx,hc⟩ := (links j).first i
    exact ⟨x,(links j).onRing i hc,hx⟩
  obtain ⟨A,posts⟩ := radial Q (R ∘ s) hit proper
  exact assemble Q (R ∘ s) A C posts (fun _ _ ne ↦ nest.apart (s.injective.ne ne)) links

theorem diskOf (tube : (
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open Relations WallGraph PairRepair Transport in
    ∀ {E V F : Type} [Fintype E] [Fintype V] [Fintype F] {m n : ℕ}
      {a b : E → V} {p : Fin (m+1) → V} {y : Fin (n+1) → V} {c d : E → F}
      {q : Fin (m+1) → F} {r : Fin (n+1) → F}, Atlas a b p y c d q r →
      2 ≤ m → ∀ {h k : ℕ} (R : Fin k → Set V),
      Nest a b p (Set.range y) R → (∀ i, fence a b c d q r (R i)) →
      Paths a b p (Set.range y) → (m+3)*(h+1) ≤ k →
      ∃ B : Cylinder.Site m h → Set V, Model a b Set.univ Cylinder.origin Cylinder.dest B ∧
        ∀ i, p i ∈ B (Cylinder.contacts h i))) :
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open Relations WallGraph PairRepair Transport in
    ∀ {E V F : Type} [Fintype E] [Fintype V] [Fintype F] {m n : ℕ}
      {a b : E → V} {p : Fin (m+1) → V} {y : Fin (n+1) → V} {c d : E → F}
      {q : Fin (m+1) → F} {r : Fin (n+1) → F}, Atlas a b p y c d q r →
      ∀ {t k : ℕ} (R : Fin k → Set V),
      Nest a b p (Set.range y) R → (∀ i, fence a b c d q r (R i)) →
      Paths a b p (Set.range y) → (m+3)*(t+2) ≤ k → Cylinder.linkedDisk a b p t := by
  intro E V F _ _ _ m n a b p y c d q r atlas t k R nest fences paths large size
  exact tube atlas (by omega) (h := t+1) R nest fences paths large

end GroupOptimization.DeltaModularIP.Shared.Angular

/-! # A rooted cylinder from finite annulus data -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Angular

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

theorem separate :
    open Relations WallGraph Traversal Journey PairRepair Transport in
    ∀ {E V F : Type} [Fintype E] [Fintype V] [Fintype F] {m n : ℕ}
      {a b : E → V} {p : Fin (m+1) → V} {y : Fin (n+1) → V} {c d : E → F}
      {q : Fin (m+1) → F} {r : Fin (n+1) → F}, Atlas a b p y c d q r →
      2 ≤ m → ∀ {P : Fin (m+1) → Set V}, Pairwise (fun i j ↦ Disjoint (P i) (P j)) →
      ∀ {R C D : Set V} {i j : Fin (m+1)} {f g : Bits F}, i ≠ j →
      Sector a b c d P q i f → Sector a b c d P q j g →
      Bridge a b (cutOut a b c d f R) (P i) (P (after m i)) C →
      Bridge a b (cutOut a b c d g R) (P j) (P (after m j)) D →
      Disjoint C D := separateOf avoid propagate distinct

theorem connect :
    open Relations WallGraph Traversal Journey PairRepair Transport in
    ∀ {E V F : Type} [Fintype E] [Fintype V] [Fintype F] {m n : ℕ}
      {a b : E → V} {p : Fin (m+1) → V} {y : Fin (n+1) → V} {c d : E → F}
      {q : Fin (m+1) → F} {r : Fin (n+1) → F}, Atlas a b p y c d q r →
      2 ≤ m → ∀ (Q : Family a b p (Set.range y)) (R : Set V), fence a b c d q r R →
      ∃ C, Links Q R C := connectOf distinct avoid separate

theorem tube :
    open Relations WallGraph Traversal Journey PairRepair Transport in
    ∀ {E V F : Type} [Fintype E] [Fintype V] [Fintype F] {m n : ℕ}
      {a b : E → V} {p : Fin (m+1) → V} {y : Fin (n+1) → V} {c d : E → F}
      {q : Fin (m+1) → F} {r : Fin (n+1) → F}, Atlas a b p y c d q r →
      2 ≤ m → ∀ {h k : ℕ} (R : Fin k → Set V),
      Nest a b p (Set.range y) R → (∀ i, fence a b c d q r (R i)) →
      Paths a b p (Set.range y) → (m+3)*(h+1) ≤ k →
      ∃ B : Cylinder.Site m h → Set V, Model a b Set.univ Cylinder.origin Cylinder.dest B ∧
        ∀ i, p i ∈ B (Cylinder.contacts h i) := tubeOf connect

theorem disk :
    open Relations WallGraph Traversal Journey PairRepair Transport in
    ∀ {E V F : Type} [Fintype E] [Fintype V] [Fintype F] {m n : ℕ}
      {a b : E → V} {p : Fin (m+1) → V} {y : Fin (n+1) → V} {c d : E → F}
      {q : Fin (m+1) → F} {r : Fin (n+1) → F}, Atlas a b p y c d q r →
      ∀ {t k : ℕ} (R : Fin k → Set V),
      Nest a b p (Set.range y) R → (∀ i, fence a b c d q r (R i)) →
      Paths a b p (Set.range y) → (m+3)*(t+2) ≤ k → Cylinder.linkedDisk a b p t := diskOf tube

end GroupOptimization.DeltaModularIP.Shared.Angular

end
