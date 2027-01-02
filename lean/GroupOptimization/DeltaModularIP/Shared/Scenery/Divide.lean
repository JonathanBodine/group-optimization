import GroupOptimization.DeltaModularIP.Shared.BoxGrid.BoxSeries
import GroupOptimization.DeltaModularIP.Shared.IntegerProgramming.GridBounds
import GroupOptimization.DeltaModularIP.Shared.ReturnTest.ReturnCut

/-! # Graphs with extra boundary readings and private variables -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Scenery

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Block PairRepair Exterior Transport Strip Linkage Cylinder ReturnTest

variable {I J K X Y E M N F R C S T W V H L : Type}
    {d h k m n p r s t l b : ℕ}

structure Scene (E V : Type) where
  a : E → V
  b : E → V
  graph : Set E
  rim : Set V
  extra : Bits V →ₗ[ZMod 2] Bits E
  hidden : Space E
  quiet : ∀ x, ∀ e ∈ graph, extra x e = 0
  privateZero : ∀ z ∈ hidden, ∀ e ∈ graph, z e = 0
  outside : ∀ (x : Bits V) (c : ZMod 2), (∀ v ∈ rim, x v = c) → extra x = 0

def wave (G : Scene E V) (A : Set E) (x : Bits V) (z : Bits E) : Bits E :=
  fun e ↦ if e ∈ A then x (G.a e) + x (G.b e) else G.extra x e + z e

def input (G : Scene E V) (A : Set E) (i : F → E) (p : M → V) :
    Bits V × G.hidden →ₗ[ZMod 2] Bits (F ⊕ M) where
  toFun x := Sum.elim (wave G A x.1 x.2.val ∘ i) (x.1 ∘ p)
  map_add' x y := by
    funext j
    cases j <;> simp [wave]
    split <;> abel
  map_smul' c x := by
    funext j
    cases j <;> simp [wave]
    split <;> simp [mul_add]

def view (G : Scene E V) (A : Set E) (i : F → E) (p : M → V) :=
  LinearMap.range (input G A i p)

def total (G : Scene E V) :=
  domain (view G G.graph id (id : V → V))

end GroupOptimization.DeltaModularIP.Shared.Scenery

end

/-! # Reading the physical labels and boundary potentials of a scene -/

namespace GroupOptimization.DeltaModularIP.Shared.Scenery

open Relations PairRepair Function

theorem viewSpec :
    open Finset Matrix Module Binary Cap Saturation in
    open scoped Classical in
    open Block Exterior Transport Strip Linkage Cylinder ReturnTest in
    ∀ {E V F M : Type} (G : Scene E V) (A : Set E) (i : F → E) (p : M → V)
      (u : Bits F) (y : Bits M), Sum.elim u y ∈ view G A i p ↔
      ∃ x z, z ∈ G.hidden ∧ wave G A x z ∘ i = u ∧ x ∘ p = y := by
  intro E V F M G A i p u y
  constructor
  · rintro ⟨⟨x,z⟩,eq⟩
    exact ⟨x,z.val,z.property,funext fun j ↦ congrFun eq (.inl j),
      funext fun j ↦ congrFun eq (.inr j)⟩
  rintro ⟨x,z,hz,rfl,rfl⟩
  exact ⟨(x,⟨z,hz⟩),rfl⟩

theorem totalSpec :
    open Finset Matrix Module Binary Cap Saturation in
    open scoped Classical in
    open Block Exterior Transport Strip Linkage Cylinder ReturnTest in
    ∀ {E V : Type} (G : Scene E V) (u : Bits E),
      u ∈ total G ↔ ∃ x z, z ∈ G.hidden ∧ wave G G.graph x z = u := by
  intro E V G u
  constructor
  · rintro ⟨_,⟨⟨x,z⟩,rfl⟩,eq⟩
    exact ⟨x,z.val,z.property,eq⟩
  rintro ⟨x,z,hz,rfl⟩
  exact ⟨_,⟨(x,⟨z,hz⟩),rfl⟩,rfl⟩

theorem viewInputs :
    open Finset Matrix Module Binary Cap Saturation in
    open scoped Classical in
    open Block Exterior Transport Strip Linkage Cylinder ReturnTest in
    ∀ {E V F M : Type} (G : Scene E V) (A : Set E) (i : F → E) (p : M → V),
      translation (view G A i p) ∧ (Injective p → freeInput (view G A i p)) := by
  intro E V F M G A i p
  constructor
  · refine (viewSpec G A i p 0 1).mpr ⟨1,0,G.hidden.zero_mem,?_,rfl⟩
    have off : G.extra 1 = 0 := G.outside 1 1 (fun _ _ ↦ rfl)
    funext j
    have two : (1 : ZMod 2) + 1 = 0 := by decide
    simp [wave,off,two]
  intro inj
  apply top_unique
  intro y _
  exact ⟨_,⟨(extend p y 0,0),rfl⟩,funext fun j ↦ inj.extend_apply y 0 j⟩

end GroupOptimization.DeltaModularIP.Shared.Scenery

/-! # Separating the inside from the exterior -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Scenery

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Block PairRepair Exterior Transport Strip Linkage Cylinder ReturnTest

variable {I J K X Y E M N F R C S T W V H L : Type}
    {d h k m n p r s t l b : ℕ}

def shore (G : Scene E V) (S : Set E) (p : M → V) :=
  view G (G.graph \ S) id p

structure Divide (G : Scene E V) (S : Set E) (p : M → V) (D : Set V) : Prop where
  edges : S ⊆ G.graph
  roots : Injective p
  miss : ∀ i, p i ∉ D
  border : G.rim ⊆ D ∪ Set.range p
  inner : ∀ e ∈ S, G.a e ∉ D ∧ G.b e ∉ D
  outer : ∀ e ∈ G.graph \ S, G.a e ∈ D ∪ Set.range p ∧ G.b e ∈ D ∪ Set.range p

end GroupOptimization.DeltaModularIP.Shared.Scenery

end

/-! # Recombining the two views of a scene along their common boundary -/

namespace GroupOptimization.DeltaModularIP.Shared.Scenery

open Relations PairRepair
open scoped Classical

theorem boundaryValues :
    open Finset Matrix Module Binary Function Cap Saturation in
    open Block Exterior Transport Strip Linkage Cylinder ReturnTest in
    ∀ {E V : Type} (G : Scene E V) (x y : Bits V),
      (∀ i ∈ G.rim, x i = y i) → G.extra x = G.extra y := by
  intro E V G x y h
  apply sub_eq_zero.mp
  rw [← map_sub]
  exact G.outside (x-y) 0 (fun i hi ↦ sub_eq_zero.mpr (h i hi))

variable {E V M : Type} {G : Scene E V} {S : Set E} {p : M → V} {D : Set V}

private theorem read_shore (spec : (
    open Finset Matrix Module Binary Function Cap Saturation in
    open Block Exterior Transport Strip Linkage Cylinder ReturnTest in
    ∀ {E V F M : Type} (G : Scene E V) (A : Set E) (i : F → E) (p : M → V)
      (u : Bits F) (y : Bits M), Sum.elim u y ∈ view G A i p ↔
      ∃ x z, z ∈ G.hidden ∧ wave G A x z ∘ i = u ∧ x ∘ p = y)) {u : Bits (E ⊕ M)} (hu : u ∈ shore G S p) :
    ∃ y z, z ∈ G.hidden ∧ wave G (G.graph \ S) y z = phys E M u ∧
      y ∘ p = marks E M u := by
  apply (spec G (G.graph \ S) id p (phys E M u) (marks E M u)).mp
  have eq : Sum.elim (phys E M u) (marks E M u) = u := by
    funext i
    cases i <;> rfl
  rwa [eq]

private theorem wave_add (d : Divide G S p D) (x y t : Bits V) (z : Bits E)
    (hz : z ∈ G.hidden) (inside : ∀ v ∉ D, t v = x v)
    (outside : ∀ v ∈ D ∪ Set.range p, t v = y v) :
    wave G G.graph t z = phys E M (edgeRead G.a G.b p S x) + wave G (G.graph \ S) y z := by
  funext e
  change wave G G.graph t z e =
    edgeRead G.a G.b p S x (.inl e) + wave G (G.graph \ S) y z e
  by_cases hs : e ∈ S
  · have hg := d.edges hs
    obtain ⟨a,b⟩ := d.inner e hs
    simp [wave,edgeRead,hs,hg,inside _ a,inside _ b,G.quiet y e hg,G.privateZero z hz e hg]
  by_cases hg : e ∈ G.graph
  · obtain ⟨a,b⟩ := d.outer e ⟨hg,hs⟩
    simp [wave,edgeRead,hs,hg,outside _ a,outside _ b]
  have eq := boundaryValues G t y (fun v hv ↦ outside v (d.border hv))
  simp [wave,edgeRead,hs,hg,eq]

theorem splitOf (viewSpec : (
    open Finset Matrix Module Binary Function Cap Saturation in
    open Block Exterior Transport Strip Linkage Cylinder ReturnTest in
    ∀ {E V F M : Type} (G : Scene E V) (A : Set E) (i : F → E) (p : M → V)
      (u : Bits F) (y : Bits M), Sum.elim u y ∈ view G A i p ↔
      ∃ x z, z ∈ G.hidden ∧ wave G A x z ∘ i = u ∧ x ∘ p = y)) (totalSpec : (
    open Finset Matrix Module Binary Function Cap Saturation in
    open Block Exterior Transport Strip Linkage Cylinder ReturnTest in
    ∀ {E V : Type} (G : Scene E V) (u : Bits E),
      u ∈ total G ↔ ∃ x z, z ∈ G.hidden ∧ wave G G.graph x z = u)) (viewInputs : (
    open Finset Matrix Module Binary Function Cap Saturation in
    open Block Exterior Transport Strip Linkage Cylinder ReturnTest in
    ∀ {E V F M : Type} (G : Scene E V) (A : Set E) (i : F → E) (p : M → V),
      translation (view G A i p) ∧ (Injective p → freeInput (view G A i p)))) :
    open Finset Matrix Module Binary Function Cap Saturation in
    open Block Exterior Transport Strip Linkage Cylinder ReturnTest in
    ∀ {E V M : Type} (G : Scene E V) (S : Set E) (p : M → V) (D : Set V),
      Divide G S p D → Pair.Supported (domain (shore G S p)) Sᶜ ∧
        translation (shore G S p) ∧ freeInput (shore G S p) ∧
        total G = PairRepair.matching (edgeSide G.a G.b p S) (shore G S p) := by
  intro E V M G S p D d
  obtain ⟨shift,free⟩ := viewInputs G (G.graph \ S) id p
  refine ⟨?_,shift,free d.roots,?_⟩
  · rintro _ ⟨u,hu,rfl⟩ e hit he
    obtain ⟨y,z,hz,eq,_⟩ := read_shore (G := G) (S := S) (p := p) viewSpec hu
    apply hit
    rw [← eq]
    simp [wave,he,G.quiet y e (d.edges he),G.privateZero z hz e (d.edges he)]
  ext u
  rw [totalSpec,matchSpec]
  constructor
  · rintro ⟨x,z,hz,rfl⟩
    refine ⟨edgeRead G.a G.b p S x,⟨x,rfl⟩,
      Sum.elim (wave G (G.graph \ S) x z) (x ∘ p),?_,rfl,?_⟩
    · exact (viewSpec G (G.graph \ S) id p _ _).mpr ⟨x,z,hz,rfl,rfl⟩
    exact wave_add d x x x z hz (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
  rintro ⟨_,⟨x,rfl⟩,u,hu,agree,rfl⟩
  obtain ⟨y,z,hz,eq,root⟩ := read_shore viewSpec hu
  let t : Bits V := fun v ↦ if v ∈ D then y v else x v
  refine ⟨t,z,hz,?_⟩
  rw [← eq]
  apply wave_add d x y t z hz
  · exact fun v hv ↦ ite_eq_right hv
  rintro v (hv | ⟨i,rfl⟩)
  · exact ite_eq_left hv
  exact (ite_eq_right (d.miss i)).trans (congrFun (agree.trans root.symm) i)

end GroupOptimization.DeltaModularIP.Shared.Scenery

/-! # Contracting graph edges without moving the contacts -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Scenery

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Block PairRepair Exterior Transport Strip Linkage Cylinder ReturnTest

variable {I J K X Y E M N F R C S T W V H L : Type}
    {d h k m n p r s t l b : ℕ}

def reroute (G : Scene E V) (c : V → V) : Scene E V :=
  { G with a := c ∘ G.a, b := c ∘ G.b }

structure Collapse (G : Scene E V) (P : Set E) (c : V → V) : Prop where
  constant : ∀ e ∈ P, c (G.a e) = c (G.b e)
  preserve : ∀ x : Bits V, (∀ e ∈ P, x (G.a e) = x (G.b e)) → x ∘ c = x

end GroupOptimization.DeltaModularIP.Shared.Scenery

end

/-! # The exterior remaining beyond a vertex separator -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Scenery

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Block PairRepair Exterior Transport Strip Linkage Cylinder ReturnTest

variable {I J K X Y E M N F R C S T W V H L : Type}
    {d h k m n p r s t l b : ℕ}

open GroupOptimization.DeltaModularIP.Shared.Flag LinkedTest

structure Far (G : Scene E V) (S : Set E) (D : Set V) (q : N → V) (u : F → E) : Prop where
  roots : Injective q
  miss : ∀ i, q i ∉ D
  border : G.rim ⊆ D ∪ Set.range q
  outer : ∀ i, u i ∈ G.graph \ S →
    G.a (u i) ∈ D ∪ Set.range q ∧ G.b (u i) ∈ D ∪ Set.range q

def Near (G : Scene E V) (D : Set V) (v : L → E) :=
  ∀ i, v i ∈ G.graph ∧ G.a (v i) ∉ D ∧ G.b (v i) ∉ D

def exposed (G : Scene E V) (S : Set E) (q : N → V) (u : F → E) :=
  view G (G.graph \ S) u q

end GroupOptimization.DeltaModularIP.Shared.Scenery

end

/-! # Factoring the exterior at a vertex separator -/

namespace GroupOptimization.DeltaModularIP.Shared.Scenery

open Relations PairRepair Transport
open scoped Classical

private theorem retain_shore {E V M F : Type} (G : Scene E V) (S : Set E)
    (p : M → V) (u : F → E) :
    retain u (shore G S p) = view G (G.graph \ S) u p := by
  have eq (x : Bits V × G.hidden) :
      Replication.read (ZMod 2) (Sum.map u (id : M → M)) (input G (G.graph \ S) id p x) =
        input G (G.graph \ S) u p x := by
    funext i
    cases i <;> rfl
  ext z
  constructor
  · rintro ⟨_,⟨x,rfl⟩,rfl⟩
    exact ⟨x,(eq x).symm⟩
  rintro ⟨x,rfl⟩
  exact ⟨_,⟨x,rfl⟩,eq x⟩

theorem separator :
    open Finset Matrix Module Binary Function Cap Saturation in
    open Block Exterior Strip Linkage Cylinder ReturnTest in
    open GroupOptimization.DeltaModularIP.Shared.Flag LinkedTest in
    ∀ {E V M N F L : Type} (G : Scene E V) (S : Set E) (D : Set V)
      (p : M → V) (q : N → V) (u : F → E) (v : L → E),
      Far G S D q u → Near G D v → (∀ i, v i ∉ S) → (∀ i, p i ∉ D) →
        retain (Sum.elim u v) (shore G S p) =
          series (exposed G S q u) (edgeSide (G.a ∘ v) (G.b ∘ v) (Sum.elim q p) Set.univ) := by
  intro E V M N F L G S D p q u v far near off miss
  rw [retain_shore]
  ext w
  obtain ⟨a,b,c,rfl⟩ : ∃ (a : Bits F) (b : Bits L) (c : Bits M),
      w = Sum.elim (Sum.elim a b) c := by
    refine ⟨fun i ↦ w (.inl (.inl i)),fun i ↦ w (.inl (.inr i)),fun i ↦ w (.inr i),?_⟩
    funext i
    rcases i with (i|i)|i <;> rfl
  rw [viewSpec,seriesSpec]
  have graph (i : L) : v i ∈ G.graph \ S := ⟨(near i).1,off i⟩
  constructor
  · rintro ⟨x,z,hz,h,rfl⟩
    refine ⟨x ∘ q,(viewSpec G (G.graph \ S) u q _ _).mpr
      ⟨x,z,hz,funext fun i ↦ congrFun h (.inl i),rfl⟩,x,?_⟩
    funext j
    rcases j with i|i|i
    · have hi : wave G (G.graph \ S) x z (v i) = b i := congrFun h (.inr i)
      simpa only [wave,ite_eq_left (graph i),edgeRead,LinearMap.pi_apply,Sum.elim_inl,
        Set.mem_univ,ite_true,LinearMap.add_apply,LinearMap.proj_apply,Function.comp_apply] using hi
    · rfl
    · rfl
  rintro ⟨d,hd,y,hy⟩
  obtain ⟨x,z,hz,ha,rfl⟩ := (viewSpec G (G.graph \ S) u q _ _).mp hd
  let t : Bits V := fun r ↦ if r ∈ D then x r else y r
  have outside (r) (hr : r ∈ D ∪ Set.range q) : t r = x r := by
    rcases hr with hr | ⟨i,rfl⟩
    · exact ite_eq_left hr
    exact (ite_eq_right (far.miss i)).trans (congrFun hy (.inr (.inl i)))
  have extra := boundaryValues G t x (fun r hr ↦ outside r (far.border hr))
  refine ⟨t,z,hz,?_,funext fun i ↦
    (ite_eq_right (miss i)).trans (congrFun hy (.inr (.inr i)))⟩
  funext j
  cases j with
  | inl i =>
    change wave G (G.graph \ S) t z (u i) = a i
    rw [← ha,Function.comp_apply]
    by_cases hu : u i ∈ G.graph \ S
    · obtain ⟨l,r⟩ := far.outer i hu
      simp only [wave,ite_eq_left hu,outside _ l,outside _ r]
    simp only [wave,ite_eq_right hu,extra]
  | inr i =>
    change wave G (G.graph \ S) t z (v i) = b i
    rw [wave,ite_eq_left (graph i)]
    simp only [t,ite_eq_right (near i).2.1,ite_eq_right (near i).2.2]
    simpa [edgeRead] using congrFun hy (.inl i)

end GroupOptimization.DeltaModularIP.Shared.Scenery

/-! # Projecting the specialized strip onto ordinary gradients -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Scenery

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Block PairRepair Exterior Transport Strip Linkage Cylinder ReturnTest

variable {I J K X Y E M N F R C S T W V H L : Type}
    {d h k m n p r s t l b : ℕ}

structure Window (G : Scene E V) (S : Set E) (p : M → V) (A B : Set E) : Prop where
  graph : A ∪ B ⊆ G.graph \ S
  rim : Disjoint (WallGraph.vertices G.a G.b A) G.rim
  roots : ∀ i, p i ∉ WallGraph.vertices G.a G.b A

structure Strict (G : Scene E V) (S : Set E) (p : M → V) (A B P : Set E)
    (j : I → E) (X : Set V) : Prop where
  injective : Injective j
  labels : Set.range j ⊆ leftOver A B P
  inside : ∀ i, G.a (j i) ∈ X ∧ G.b (j i) ∈ X
  rim : Disjoint X G.rim
  roots : ∀ i, p i ∉ X
  away : ∀ e ∈ (G.graph \ S) \ (A ∪ B), G.a e ∉ X ∧ G.b e ∉ X

end GroupOptimization.DeltaModularIP.Shared.Scenery

end

/-! # Partitions of the surviving physical edges at a separator -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Scenery

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Block PairRepair Exterior Transport Strip Linkage Cylinder ReturnTest

variable {I J K X Y E M N F R C S T W V H L : Type}
    {d h k m n p r s t l b : ℕ}

def discarded (A B P : Set E) := (A ∩ P) ∪ (B \ P)

def outside (A B P R : Set E) := (discarded A B P ∪ R)ᶜ

def labels (A B P R : Set E) : (outside A B P R) ⊕ R → E :=
  Sum.elim Subtype.val Subtype.val

structure Frontier (G : Scene E V) (S : Set E) (p : M → V) (A B P : Set E)
    (D : Set V) (q : N → V) (R : Set E) : Prop where
  far : Far G S D q (Subtype.val : outside A B P R → E)
  near : Near G D (Subtype.val : R → E)
  off : Disjoint R S
  roots : ∀ i, p i ∉ D

end GroupOptimization.DeltaModularIP.Shared.Scenery

end

/-! # Testing the unspecialized space after the strip moves -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Scenery

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Block PairRepair Exterior Transport Strip Linkage Cylinder ReturnTest

variable {I J K X Y E M N F R C S T W V H L : Type}
    {d h k m n p r s t l b : ℕ}

open GroupOptimization.DeltaModularIP.Shared.Flag

def Fan (G : Scene E V) (S : Set E) (p : M → V) (A B P : Set E) :=
  ∃ (N : Type) (_ : Fintype N) (D : Set V) (q : N → V) (R : Set E),
    Frontier G S p A B P D q R ∧ (Fintype.card N ≤ 1 ∨
    ∃ (I : Type) (_ : Fintype I) (i : I → E),
      Near G D i ∧ linkedFan (G.a ∘ i) (G.b ∘ i) q)

def Ring [Fintype E] [Fintype V] (G : Scene E V) (S : Set E) (p : Fin (n+1) → V)
    (A B P : Set E) (m : ℕ) :=
  Fan G S p A B P ∨
  ∃ (d : ℕ) (D : Set V) (q : Fin (d+1) → V) (R : Set E),
    Frontier G S p A B P D q R ∧
    Annulus (G.a ∘ (Subtype.val : R → E)) (G.b ∘ Subtype.val) (Sum.elim q p) ∧
    ∃ (I : Type) (_ : Fintype I) (i : I → E),
      Near G D i ∧ linkedDisk (G.a ∘ i) (G.b ∘ i) q m

end GroupOptimization.DeltaModularIP.Shared.Scenery

end

/-! # Graph conditions for reaching a fan or an annulus -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Scenery

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Block PairRepair Exterior Transport Strip Linkage Cylinder ReturnTest

variable {I J K X Y E M N F R C S T W V H L : Type}
    {d h k m n p r s t l b : ℕ}

def thin (G : Scene E V) (S : Set E) (p : M → V) (A B P : Set E) (w : ℕ) :=
  ∀ {I : Type} [Fintype I] (j : I → E) (X Y Z : Set V) (L : Set (Set V)),
    Strict G S p A B P j X → layers (G.a ∘ j) (G.b ∘ j) Y Z L →
    2*w+2 ≤ L.ncard → separated (G.a ∘ j) (G.b ∘ j) Y Z w

def windows (G : Scene E V) (S : Set E) (p : M → V)
    (C : Scene E V → Set E → Set E → Set E → Prop) (s w : ℕ) :=
  ∀ Q : Set E, Q.ncard ≤ s →
    ∃ A B : Set E, Window G S p A B ∧ Disjoint A B ∧ Disjoint Q (A ∪ B) ∧
      ∀ P ⊆ A ∪ B, ∀ c : V → V, Collapse G (A ∩ P) c →
        thin (reroute G c) S p A B P w → C (reroute G c) A B P

def Fanned (G : Scene E V) (S : Set E) (p : M → V) (s w : ℕ) :=
  windows G S p (fun H ↦ Fan H S p) s w

def Ringed [Fintype E] [Fintype V] (G : Scene E V) (S : Set E) (p : Fin (n+1) → V)
    (m s w : ℕ) :=
  windows G S p (fun H A B P ↦ Ring H S p A B P m) s w

end GroupOptimization.DeltaModularIP.Shared.Scenery

end

/-! # Representatives for vertices with equal values under the contractions -/

namespace GroupOptimization.DeltaModularIP.Shared.Scenery

open Relations
open scoped Classical

theorem collapseExists :
    open Finset Matrix Module Binary Function Cap Saturation in
    open Block PairRepair Exterior Transport Strip Linkage Cylinder ReturnTest in
    ∀ {E V : Type} (G : Scene E V) (P : Set E), ∃ c, Collapse G P c := by
  intro E V G P
  let X := {x : Bits V // ∀ e ∈ P, x (G.a e) = x (G.b e)}
  let sig (v : V) : Bits X := fun x ↦ x.val v
  let key (v : V) : Set.range sig := ⟨sig v,v,rfl⟩
  have repr (s : Set.range sig) : ∃ v, sig v = s.val := s.property
  choose r hr using repr
  refine ⟨r ∘ key, ?_, ?_⟩
  · intro e he
    exact congrArg r (show key (G.a e) = key (G.b e) from
      Subtype.ext (funext fun x : X ↦ x.property e he))
  · intro x hx
    funext v
    exact congrFun (hr (key v)) ⟨x,hx⟩

theorem collapseFix :
    open Finset Matrix Module Binary Function Cap Saturation in
    open Block PairRepair Exterior Transport Strip Linkage Cylinder ReturnTest in
    ∀ {E V : Type} {G : Scene E V} {P : Set E} {c : V → V}, Collapse G P c →
      (∀ {I : Type} (f : V → I), (∀ e ∈ P, f (G.a e) = f (G.b e)) → f ∘ c = f) ∧
      (∀ x ∉ WallGraph.vertices G.a G.b P, c x = x) ∧ ∀ x, c (c x) = c x := by
  intro E V G P c h
  have preserve {I : Type} (f : V → I) (eq : ∀ e ∈ P, f (G.a e) = f (G.b e)) :
      f ∘ c = f := by
    funext v
    let test : Bits I := Pi.single (f v) 1
    have read := congrFun (h.preserve (test ∘ f) (fun e he ↦ congrArg test (eq e he))) v
    change test (f (c v)) = test (f v) at read
    by_contra ne
    change f (c v) ≠ f v at ne
    simp [test,Pi.single_eq_of_ne ne] at read
  refine ⟨preserve,?_,fun x ↦ congrFun (preserve c h.constant) x⟩
  intro x off
  let y : Bits V := Pi.single x 1
  have eq (e) (he : e ∈ P) : y (G.a e) = y (G.b e) := by
    have left : G.a e ≠ x := fun hx ↦ off (.inl ⟨e,he,hx⟩)
    have right : G.b e ≠ x := fun hx ↦ off (.inr ⟨e,he,hx⟩)
    simp [y,Pi.single_eq_of_ne left,Pi.single_eq_of_ne right]
  have read : y (c x) = y x := congrFun (h.preserve y eq) x
  by_contra ne
  simp [y,Pi.single_eq_of_ne ne] at read

end GroupOptimization.DeltaModularIP.Shared.Scenery

/-! # Contracting a set of graph edges by pinning its values -/

namespace GroupOptimization.DeltaModularIP.Shared.Scenery

open Relations PairRepair

variable {E V : Type} {G : Scene E V} {P A : Set E} {c : V → V}

private theorem rerouted (fixed : ∀ v ∈ G.rim, c v = v) (A : Set E)
    (x : Bits V) (z : Bits E) :
    wave (reroute G c) A x z = wave G A (x ∘ c) z := by
  have same := boundaryValues G (x ∘ c) x (fun v hv ↦ congrArg x (fixed v hv))
  funext e
  simp only [wave,reroute,Function.comp_apply,same]

private theorem vanishes (hc : Collapse G P c) (sub : P ⊆ A)
    (x : Bits V) (z : Bits E) (e : E) (he : e ∈ P) :
    wave (reroute G c) A x z e = 0 := by
  simp only [wave,ite_eq_left (sub he),reroute,Function.comp_apply,hc.constant e he]
  exact (by decide : ∀ a : ZMod 2, a + a = 0) _

private theorem preserved (hc : Collapse G P c) (sub : P ⊆ A)
    (fixed : ∀ v ∈ G.rim, c v = v) (x : Bits V) (z : Bits E)
    (off : ∀ e ∈ P, wave G A x z e = 0) :
    wave (reroute G c) A x z = wave G A x z := by
  rw [rerouted fixed, hc.preserve x]
  intro e he
  have h := off e he
  rw [wave,ite_eq_left (sub he)] at h
  exact (by decide : ∀ a b : ZMod 2, a + b = 0 → a = b) _ _ h

theorem totalPin :
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open Block Exterior Transport Strip Linkage Cylinder ReturnTest in
    ∀ {E V : Type} {G : Scene E V} {P : Set E} {c : V → V}, Collapse G P c →
      P ⊆ G.graph → (∀ v ∈ G.rim, c v = v) →
      total (reroute G c) = center (total G) P := by
  intro E V G P c hc sub fixed
  ext u
  rw [totalSpec,mem_cut,totalSpec]
  constructor
  · rintro ⟨x,z,hz,rfl⟩
    exact ⟨⟨x ∘ c,z,hz,(rerouted fixed G.graph x z).symm⟩,vanishes hc sub x z⟩
  rintro ⟨⟨x,z,hz,rfl⟩,off⟩
  exact ⟨x,z,hz,preserved hc sub fixed x z off⟩

theorem shorePin :
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open Block Exterior Transport Strip Linkage Cylinder ReturnTest in
    ∀ {E V M : Type} {G : Scene E V} {P : Set E} {c : V → V}, Collapse G P c →
      ∀ (S : Set E) (p : M → V), P ⊆ G.graph \ S → (∀ v ∈ G.rim, c v = v) →
      (∀ i, c (p i) = p i) →
      shore (reroute G c) S p = center (shore G S p) (Sum.inl '' P) := by
  intro E V M G P c hc S p sub fixed roots
  apply le_antisymm
  · rintro _ ⟨⟨x,z⟩,rfl⟩
    refine mem_cut.mpr ⟨⟨(x ∘ c,z),?_⟩,?_⟩
    · funext i
      cases i with
      | inl e => exact congrFun (rerouted fixed (G.graph \ S) x z.val).symm e
      | inr i => exact congrArg x (roots i)
    rintro _ ⟨e,he,rfl⟩
    exact vanishes hc sub x z.val e he
  intro u hu
  obtain ⟨⟨⟨x,z⟩,rfl⟩,off⟩ := mem_cut.mp hu
  have eq := preserved hc sub fixed x z.val (fun e he ↦ off _ ⟨e,he,rfl⟩)
  refine ⟨(x,z),?_⟩
  funext i
  cases i with
  | inl e => exact congrFun eq e
  | inr _ => rfl

end GroupOptimization.DeltaModularIP.Shared.Scenery

/-! # Strip contractions leave the prescribed contacts in place -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Scenery

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

theorem windowFix :
    open Relations Block PairRepair Exterior Transport Strip Linkage Cylinder ReturnTest in
    ∀ {E V M : Type} {G : Scene E V} {S A B P : Set E} {p : M → V} {c : V → V},
      Window G S p A B → Collapse G (A ∩ P) c →
      A ∩ P ⊆ G.graph \ S ∧ (∀ v ∈ G.rim, c v = v) ∧ ∀ i, c (p i) = p i := by
  intro E V M G S A B P p c win h
  have fix (x : V) (hx : x ∉ WallGraph.vertices G.a G.b A) : c x = x := by
    apply (collapseFix h).2.1
    rintro (⟨e,he,rfl⟩ | ⟨e,he,rfl⟩)
    · exact hx (.inl ⟨e,he.1,rfl⟩)
    · exact hx (.inr ⟨e,he.1,rfl⟩)
  exact ⟨fun _ he ↦ win.graph (.inl he.1),
    fun v hv ↦ fix _ (fun h' ↦ Set.disjoint_left.mp win.rim h' hv),
    fun i ↦ fix _ (win.roots i)⟩

end GroupOptimization.DeltaModularIP.Shared.Scenery

end

/-! # Ordinary gradient readings on the contracted window -/

namespace GroupOptimization.DeltaModularIP.Shared.Scenery

open Relations Block PairRepair Exterior Strip Linkage Replication
open scoped Classical

variable {E V I M N : Type} {G : Scene E V} {S A B P : Set E}
    {p : M → V} {j : I → E} {X : Set V}

private theorem pin_restrict (T : Relations.Rel E M) (v : M → N) (P : Set E) :
    center (restrictTo v T) (Sum.inl '' P) = restrictTo v (center T (Sum.inl '' P)) := by
  ext z
  change z ∈ center (restrictTo v T) (Sum.inl '' P) ↔
    boundaryMap E (read (ZMod 2) v) z ∈ center T (Sum.inl '' P)
  rw [mem_cut,mem_cut]
  refine and_congr_right fun _ ↦ ⟨?_,?_⟩
  · rintro pin _ ⟨e,he,rfl⟩
    exact pin _ ⟨e,he,rfl⟩
  · rintro pin _ ⟨e,he,rfl⟩
    exact pin _ ⟨e,he,rfl⟩

private theorem projected (v : M → N) (D : Set E) (sub : A ∪ B ⊆ G.graph \ S)
    (strict : Strict G S p A B P j X) :
    copies (stripSystem (restrictTo v (shore G S p)) D A B) (Sum.inl ∘ j) =
      WallGraph.graph (G.a ∘ j) (G.b ∘ j) := by
  have active (i) : j i ∈ G.graph \ S := by
    apply sub
    rcases strict.labels (Set.mem_range_self i) with ha | hb
    · exact .inl ha.1
    · exact .inr hb.1
  ext y
  constructor
  · rintro ⟨z,hz,rfl⟩
    have mem := (mem_cut.mp hz).1
    obtain ⟨⟨x,t⟩,eq⟩ := Submodule.mem_comap.mp mem
    refine ⟨x,?_⟩
    funext i
    have hit : wave G (G.graph \ S) x t.val (j i) = z (.inl (j i)) :=
      congrFun eq (.inl (j i))
    rw [wave,ite_eq_left (active i)] at hit
    exact hit
  · rintro ⟨x,rfl⟩
    let w := X.indicator x
    let z : Bits (E ⊕ N) := Sum.elim (wave G (G.graph \ S) w 0) 0
    have extra : G.extra w = 0 := G.outside w 0 fun u hu ↦
      Set.indicator_of_notMem (Set.disjoint_right.mp strict.rim hu) x
    refine ⟨z,mem_cut.mpr ⟨?_,?_⟩,?_⟩
    · refine Submodule.mem_comap.mpr ⟨(w,0),?_⟩
      funext t
      cases t with
      | inl => rfl
      | inr i => exact Set.indicator_of_notMem (strict.roots i) x
    · rintro _ ⟨e,he,rfl⟩
      change wave G (G.graph \ S) w 0 e = 0
      by_cases h : e ∈ G.graph \ S
      · obtain ⟨l,r⟩ := strict.away e ⟨h,he.2⟩
        simp [wave,w,h,l,r]
      · rw [wave,ite_eq_right h,extra]
        exact zero_add _
    · funext i
      change wave G (G.graph \ S) w 0 (j i) = x (G.a (j i)) + x (G.b (j i))
      obtain ⟨l,r⟩ := strict.inside i
      simp only [wave,w,ite_eq_left (active i),Set.indicator_of_mem l,Set.indicator_of_mem r]

theorem visibleOf (windowFix : (
    open Finset Matrix Module Binary Function Cap Saturation in
    open Transport Cylinder ReturnTest in
    ∀ {E V M : Type} {G : Scene E V} {S A B P : Set E} {p : M → V} {c : V → V},
      Window G S p A B → Collapse G (A ∩ P) c →
      A ∩ P ⊆ G.graph \ S ∧ (∀ v ∈ G.rim, c v = v) ∧ ∀ i, c (p i) = p i)) :
    open Finset Matrix Module Binary Function Cap Saturation in
    open Transport Cylinder ReturnTest in
    ∀ {E V I M N : Type} (G : Scene E V) (S : Set E) (p : M → V) (v : M → N)
      (D A B P : Set E) (c : V → V) (j : I → E) (X : Set V),
      Window G S p A B → Collapse G (A ∩ P) c → Strict (reroute G c) S p A B P j X →
      shown (restrictTo v (shore G S p)) D A B P (c ∘ G.a ∘ j) (c ∘ G.b ∘ j) := by
  intro E V I M N G S p v D A B P c j X window hc strict
  obtain ⟨sub,fixed,roots⟩ := windowFix window hc
  refine ⟨Sum.inl ∘ j, Sum.inl_injective.comp strict.injective, ?_, ?_⟩
  · rintro _ ⟨i,rfl⟩
    simpa [leftOver] using strict.labels (Set.mem_range_self i)
  · rw [stripSystem, ← cut_union, Set.union_comm, cut_union,
      ← Set.image_inter Sum.inl_injective, pin_restrict, ← shorePin hc S p sub fixed roots]
    exact projected v D window.graph strict

end GroupOptimization.DeltaModularIP.Shared.Scenery

/-! # Testing the exposed relation against edges on the near side -/

namespace GroupOptimization.DeltaModularIP.Shared.Scenery

open Relations Replication
open scoped Classical

variable {E V N F I : Type} {G : Scene E V} {S : Set E} {D : Set V}
    {q : N → V} {u : F → E} {i : I → E}

private def visible (G : Scene E V) (S : Set E) (u : F → E) : Set (F ⊕ I) :=
  {j | Sum.elim (fun f ↦ u f ∉ S ∩ G.graph) (fun _ ↦ True) j}

private theorem masked (far : Far G S D q u) (near : Near G D i)
    (x y t : Bits V) (z : Bits E) (hz : z ∈ G.hidden)
    (inside : ∀ v ∉ D, t v = x v)
    (outside : ∀ v ∈ D ∪ Set.range q, t v = y v) :
    Device.keep (visible G S u) (read (ZMod 2) (Sum.elim u i) (wave G G.graph t z)) =
      Sum.elim (wave G (G.graph \ S) y z ∘ u) (Clique.cuts (G.a ∘ i) (G.b ∘ i) x) := by
  funext j
  change (visible G S u).indicator (wave G G.graph t z ∘ Sum.elim u i) j = _
  cases j with
  | inl f =>
    by_cases hg : u f ∈ G.graph
    · by_cases hs : u f ∈ S
      · have erase : Sum.inl f ∉ visible (I := I) G S u := fun h ↦ h ⟨hs,hg⟩
        rw [Set.indicator_of_notMem erase]
        simp [wave,hg,hs,G.quiet y _ hg,G.privateZero z hz _ hg]
      have keep : Sum.inl f ∈ visible (I := I) G S u := fun h ↦ hs h.1
      obtain ⟨a,b⟩ := far.outer f ⟨hg,hs⟩
      rw [Set.indicator_of_mem keep]
      simp [wave,hg,hs,outside _ a,outside _ b]
    have keep : Sum.inl f ∈ visible (I := I) G S u := fun h ↦ hg h.2
    have eq := boundaryValues G t y (fun v hv ↦ outside v (far.border hv))
    rw [Set.indicator_of_mem keep]
    simp [wave,hg,eq]
  | inr j =>
    obtain ⟨hg,a,b⟩ := near j
    have keep : Sum.inr j ∈ visible G S u := trivial
    rw [Set.indicator_of_mem keep]
    change wave G G.graph t z (i j) = x (G.a (i j)) + x (G.b (i j))
    simp [wave,hg,inside _ a,inside _ b]

theorem testOf (sample : (
    open Finset Matrix Module Binary Function Cap Saturation in
    open Block PairRepair Exterior Transport Strip Linkage Cylinder ReturnTest in
    open GroupOptimization.DeltaModularIP.Shared.Flag in
    ∀ {E F : Type} [Fintype E] [Fintype F] (U : Space E) (S : Set F) (u : F → E),
      nonregularity ((copies U u).map (Device.keep S)) ≤ nonregularity U)) :
    open Finset Matrix Module Binary Function Cap Saturation in
    open Block PairRepair Exterior Transport Strip Linkage Cylinder ReturnTest in
    open GroupOptimization.DeltaModularIP.Shared.Flag LinkedTest in
    ∀ {E V N F I : Type} [Fintype E] [Fintype F] [Fintype I]
      (G : Scene E V) (S : Set E) (D : Set V) (q : N → V) (u : F → E) (i : I → E),
      Far G S D q u → Near G D i →
        graphTest (exposed G S q u) (G.a ∘ i) (G.b ∘ i) q (nonregularity (total G)) := by
  intro E V N F I _ _ _ G S D q u i far near
  refine ⟨_,?_,sample (total G) (visible G S u) (Sum.elim u i)⟩
  intro w
  constructor
  · rintro ⟨_,⟨v,hv,rfl⟩,rfl⟩
    obtain ⟨x,z,hz,rfl⟩ := (totalSpec G v).mp hv
    refine ⟨⟨(wave G (G.graph \ S) x z ∘ u,x),?_⟩,?_⟩
    · exact (viewSpec G (G.graph \ S) u q _ _).mpr ⟨x,z,hz,rfl,rfl⟩
    exact (masked far near x x x z hz (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)).symm
  rintro ⟨⟨⟨v,x⟩,hv⟩,rfl⟩
  obtain ⟨y,z,hz,rfl,eq⟩ := (viewSpec G (G.graph \ S) u q v (x ∘ q)).mp hv
  let t : Bits V := fun a ↦ if a ∈ D then y a else x a
  refine ⟨_,⟨_,(totalSpec G _).mpr ⟨t,z,hz,rfl⟩,rfl⟩,?_⟩
  apply masked far near x y t z hz
  · exact fun _ h ↦ ite_eq_right h
  rintro a (ha | ⟨j,rfl⟩)
  · exact ite_eq_left ha
  exact (ite_eq_right (far.miss j)).trans (congrFun eq.symm j)

end GroupOptimization.DeltaModularIP.Shared.Scenery

/-! # Factoring the retained labels along a frontier -/

namespace GroupOptimization.DeltaModularIP.Shared.Scenery

open ReturnTest

theorem keep :
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open Relations Block PairRepair Exterior Transport Strip Linkage Cylinder in
    ∀ {E : Type} (A B P R : Set E), kept A B P (labels A B P R) := by
  intro E A B P R
  constructor
  · rintro (i|i) (j|j) h
    · exact congrArg Sum.inl (Subtype.ext h)
    · have off : i.val ∉ R := fun hit ↦ i.property (Or.inr hit)
      exact (off ((show i.val = j.val from h).symm ▸ j.property)).elim
    · have off : j.val ∉ R := fun hit ↦ j.property (Or.inr hit)
      exact (off ((show i.val = j.val from h) ▸ i.property)).elim
    · exact congrArg Sum.inr (Subtype.ext h)
  intro e he
  by_contra miss
  have off : e ∉ R := fun h ↦ he ⟨.inr ⟨e,h⟩,rfl⟩
  have out : e ∈ outside A B P R := fun h ↦ h.elim miss off
  exact he ⟨.inl ⟨e,out⟩,rfl⟩

theorem factor :
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open Relations Block PairRepair Exterior Transport Strip Linkage Cylinder in
    ∀ {E V M N : Type} (G : Scene E V) (S : Set E) (p : M → V) (A B P : Set E)
      (c : V → V) (D : Set V) (q : N → V) (R : Set E),
      Window G S p A B → Collapse G (A ∩ P) c →
      Frontier (reroute G c) S p A B P D q R →
        actual (shore G S p) A P (labels A B P R) =
          series (exposed (reroute G c) S q (Subtype.val : outside A B P R → E))
            (edgeSide (c ∘ G.a ∘ (Subtype.val : R → E)) (c ∘ G.b ∘ Subtype.val)
              (Sum.elim q p) Set.univ) := by
  intro E V M N G S p A B P c D q R win collapse frontier
  obtain ⟨sub,fixed,roots⟩ := windowFix win collapse
  rw [actual,← shorePin collapse S p sub fixed roots]
  exact separator (reroute G c) S D p q Subtype.val Subtype.val frontier.far frontier.near
    (fun i ↦ Set.disjoint_left.mp frontier.off i.property) frontier.roots

end GroupOptimization.DeltaModularIP.Shared.Scenery

/-! # Restricting the support of a coordinate sample -/

namespace GroupOptimization.DeltaModularIP.Shared.Scenery

open Relations Replication
open GroupOptimization.DeltaModularIP.Shared.Flag

private theorem mask_layer {E : Type} (U : Space E) (S A B : Set E) :
    Device.padded (U.map (Device.keep S)) A B = Device.padded U (A ∩ S) (B ∩ S) := by
  have eq (x : Bits E) : Device.keep B (Device.keep S x) = Device.keep (B ∩ S) x := by
    funext i
    change B.indicator (S.indicator x) i = (B ∩ S).indicator x i
    by_cases hb : i ∈ B <;> by_cases hs : i ∈ S <;> simp [hb,hs]
  ext y
  constructor
  · rintro ⟨_,h,rfl⟩
    obtain ⟨⟨x,hx,rfl⟩,pin⟩ := Wing.mem_center_iff.mp h
    refine ⟨x,Wing.mem_center_iff.mpr ⟨hx,?_⟩,(eq x).symm⟩
    rintro i ⟨ha,hs⟩
    exact (Set.indicator_of_mem hs x).symm.trans (pin i ha)
  · rintro ⟨x,hx,rfl⟩
    obtain ⟨mem,pin⟩ := Wing.mem_center_iff.mp hx
    refine ⟨_,Wing.mem_center_iff.mpr ⟨⟨x,mem,rfl⟩,?_⟩,eq x⟩
    intro i ha
    by_cases hs : i ∈ S
    · exact (Set.indicator_of_mem hs x).trans (pin i ⟨ha,hs⟩)
    · exact Set.indicator_of_notMem hs x

theorem mask :
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open Block PairRepair Exterior Transport Strip Linkage Cylinder ReturnTest in
    ∀ {E : Type} [Fintype E] (U : Space E) (S : Set E),
      nonregularity (U.map (Device.keep S)) ≤ nonregularity U := by
  intro E _ U S
  obtain ⟨k,F,_,mono,_,_,count⟩ := nonregularity_mem (U.map (Device.keep S))
  obtain ⟨G,mg,bad⟩ := chain_of_bad _ mono k
  rw [← count]
  refine chain_le U (fun j ↦ G j ∩ S) _ ?_ ?_
  · exact fun _ _ le ↦ Set.inter_subset_inter (mg le) Set.Subset.rfl
  · intro j hj reg
    apply bad j hj
    rw [← Device.paddedGrade, mask_layer, Device.paddedGrade]
    exact reg

theorem sample :
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open Block PairRepair Exterior Transport Strip Linkage Cylinder ReturnTest in
    ∀ {E F : Type} [Fintype E] [Fintype F] (U : Space E) (S : Set F) (u : F → E),
      nonregularity ((copies U u).map (Device.keep S)) ≤ nonregularity U := by
  intro E F _ _ U S u
  exact (mask (copies U u) S).trans (by
    simpa only [PairRepair.cut_empty] using Readout.copyFlags U ∅ u)

end GroupOptimization.DeltaModularIP.Shared.Scenery

/-! # Constructing a scene from a displayed graph -/

namespace GroupOptimization.DeltaModularIP.Shared.Scenery

open Relations Function
open scoped Classical

theorem fromDisplayOf (totalSpec : (
    open Finset Matrix Module Binary Cap Saturation in
    open Block PairRepair Exterior Transport Strip Linkage Cylinder ReturnTest in
    ∀ {E V : Type} (G : Scene E V) (u : Bits E),
      u ∈ total G ↔ ∃ x z, z ∈ G.hidden ∧ wave G G.graph x z = u)) :
    open Finset Matrix Module Binary Cap Saturation in
    open Block PairRepair Exterior Transport Strip Linkage Cylinder ReturnTest in
    ∀ {E V J : Type} [Nonempty V] (U : Space E) (i : J → E) (a b : J → V) (P : Set V),
      Injective i → Compass.Reads U i a b P →
        ∃ G : Scene E V, total G = U ∧ G.a ∘ i = a ∧ G.b ∘ i = b ∧
          G.graph = Set.range i ∧ G.rim = P := by
  rintro E V J inst U i a b P inj ⟨r,K,space,edges,hidden,off⟩
  let extra : Bits V →ₗ[ZMod 2] Bits E := {
    toFun x e := if e ∈ Set.range i then 0 else r x e
    map_add' x y := by
      funext e
      by_cases h : e ∈ Set.range i <;> simp [h, -Set.mem_range]
    map_smul' c x := by
      funext e
      by_cases h : e ∈ Set.range i <;> simp [h, -Set.mem_range] }
  let d : E → V := fun _ ↦ Classical.choice inst
  let G : Scene E V := {
    a := extend i a d
    b := extend i b d
    graph := Set.range i
    rim := P
    extra := extra
    hidden := K
    quiet := fun x e h ↦ by simp [extra,h, -Set.mem_range]
    privateZero := by
      rintro z hz _ ⟨j,rfl⟩
      exact congrFun (hidden z hz) j
    outside := by
      intro x c hx
      funext e
      by_cases h : e ∈ Set.range i
      · simp [extra,h, -Set.mem_range]
      · simp [extra,off x c hx e h] }
  have read (x : Bits V) (z : Bits E) (hz : z ∈ K) :
      wave G G.graph x z = r x + z := by
    funext e
    by_cases h : e ∈ Set.range i
    · obtain ⟨j,rfl⟩ := h
      have val : r x (i j) = x (a j) + x (b j) := congrFun (edges x) j
      have zero : z (i j) = 0 := congrFun (hidden z hz) j
      simp [wave,G,inj.extend_apply,val,zero]
    · simp [wave,G,h,extra, -Set.mem_range]
  refine ⟨G,?_,funext (inj.extend_apply a d),funext (inj.extend_apply b d),rfl,rfl⟩
  ext u
  rw [totalSpec,space,Submodule.mem_sup]
  constructor
  · rintro ⟨x,z,hz,rfl⟩
    exact ⟨r x,⟨x,rfl⟩,z,hz,(read x z hz).symm⟩
  · rintro ⟨_,⟨x,rfl⟩,z,hz,rfl⟩
    exact ⟨x,z,hz,read x z hz⟩

end GroupOptimization.DeltaModularIP.Shared.Scenery

/-! # Converting frontiers into fan and annular cut tests -/

namespace GroupOptimization.DeltaModularIP.Shared.Scenery

open scoped Classical

theorem fanCutOf (before : (
    open Finset Matrix Module Binary Function Cap Saturation in
    open Relations Block PairRepair Exterior Transport Strip Linkage Cylinder ReturnTest in
    open GroupOptimization.DeltaModularIP.Shared.Flag in
    ∀ {E V F I M N : Type} [Fintype E] [Fintype F] [Fintype I]
      (G : Scene E V) (S : Set E) (p : M → V) (A B P : Set E) (c : V → V)
      (D : Set V) (q : N → V) (u : F → E) (i : I → E),
      Window G S p A B → Collapse G (A ∩ P) c →
      Far (reroute G c) S D q u → Near (reroute G c) D i →
        graphTest (exposed (reroute G c) S q u) (c ∘ G.a ∘ i) (c ∘ G.b ∘ i) q
          (nonregularity (total G)))) :
    open Finset Matrix Module Binary Function Cap Saturation in
    open Relations Block PairRepair Exterior Transport Strip Linkage Cylinder ReturnTest in
    open GroupOptimization.DeltaModularIP.Shared.Flag in
    ∀ {E V M : Type} [Fintype E] [Fintype V]
      (G : Scene E V) (S : Set E) (p : M → V) (A B P : Set E) (c : V → V),
      Window G S p A B → Collapse G (A ∩ P) c → Fan (reroute G c) S p A B P →
      fanCut (shore G S p) A B P (nonregularity (total G)) := by
  rintro E V M _ _ G S p A B P c win col ⟨N,inst,D,q,R,front,fan⟩
  let u : outside A B P R → E := Subtype.val
  refine ⟨↥(outside A B P R),↥R,N,V,inferInstance,inferInstance,inst,inferInstance,
    exposed (reroute G c) S q u,c ∘ G.a ∘ Subtype.val,c ∘ G.b ∘ Subtype.val,
    Sum.elim q p,labels A B P R,keep A B P R,factor G S p A B P c D q R win col front,?_⟩
  rcases fan with small | ⟨I,fi,i,near,link⟩
  · exact Or.inl small
  obtain ⟨shift,free⟩ := viewInputs (reroute G c) (G.graph \ S) u q
  exact Or.inr ⟨I,V,fi,c ∘ G.a ∘ i,c ∘ G.b ∘ i,q,shift,free front.far.roots,
    before G S p A B P c D q u i win col front.far near,link⟩

theorem ringCutOf (before : (
    open Finset Matrix Module Binary Function Cap Saturation in
    open Relations Block PairRepair Exterior Transport Strip Linkage Cylinder ReturnTest in
    open GroupOptimization.DeltaModularIP.Shared.Flag in
    ∀ {E V F I M N : Type} [Fintype E] [Fintype F] [Fintype I]
      (G : Scene E V) (S : Set E) (p : M → V) (A B P : Set E) (c : V → V)
      (D : Set V) (q : N → V) (u : F → E) (i : I → E),
      Window G S p A B → Collapse G (A ∩ P) c →
      Far (reroute G c) S D q u → Near (reroute G c) D i →
        graphTest (exposed (reroute G c) S q u) (c ∘ G.a ∘ i) (c ∘ G.b ∘ i) q
          (nonregularity (total G)))) :
    open Finset Matrix Module Binary Function Cap Saturation in
    open Relations Block PairRepair Exterior Transport Strip Linkage Cylinder ReturnTest in
    open GroupOptimization.DeltaModularIP.Shared.Flag in
    ∀ {E V : Type} [Fintype E] [Fintype V] {n m : ℕ}
      (G : Scene E V) (S : Set E) (p : Fin (n+1) → V) (A B P : Set E) (c : V → V),
      Window G S p A B → Collapse G (A ∩ P) c → Ring (reroute G c) S p A B P m →
      ringCut (shore G S p) A B P (nonregularity (total G)) m := by
  intro E V _ _ n m G S p A B P c win col ring
  rcases ring with fan | ⟨d,D,q,R,front,ann,I,fi,i,near,link⟩
  · exact Or.inl (fanCutOf before G S p A B P c win col fan)
  let u : outside A B P R → E := Subtype.val
  obtain ⟨shift,free⟩ := viewInputs (reroute G c) (G.graph \ S) u q
  exact Or.inr ⟨↥(outside A B P R),↥R,V,inferInstance,inferInstance,inferInstance,d,
    exposed (reroute G c) S q u,c ∘ G.a ∘ Subtype.val,c ∘ G.b ∘ Subtype.val,
    Sum.elim q p,labels A B P R,keep A B P R,factor G S p A B P c D q R win col front,
    ann,shift,free front.far.roots,I,V,fi,c ∘ G.a ∘ i,c ∘ G.b ∘ i,q,
    before G S p A B P c D q u i win col front.far near,link⟩

end GroupOptimization.DeltaModularIP.Shared.Scenery

/-! # The interface with the original displayed graph -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Scenery

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

theorem fromDisplay :
    open Relations Block PairRepair Exterior Transport Strip Linkage Cylinder ReturnTest in
    ∀ {E V J : Type} [Nonempty V] (U : Space E) (i : J → E) (a b : J → V) (P : Set V),
      Injective i → Compass.Reads U i a b P →
        ∃ G : Scene E V, total G = U ∧ G.a ∘ i = a ∧ G.b ∘ i = b ∧
          G.graph = Set.range i ∧ G.rim = P := fromDisplayOf totalSpec

theorem splitResult :
    open Relations Block PairRepair Exterior Transport Strip Linkage Cylinder ReturnTest in
    ∀ {E V M : Type} (G : Scene E V) (S : Set E) (p : M → V) (D : Set V),
      Divide G S p D → Pair.Supported (domain (shore G S p)) Sᶜ ∧
        translation (shore G S p) ∧ freeInput (shore G S p) ∧
        total G = PairRepair.matching (edgeSide G.a G.b p S) (shore G S p) := splitOf viewSpec totalSpec viewInputs

end GroupOptimization.DeltaModularIP.Shared.Scenery

end

/-! # A physical grid model survives in the projected scene -/

namespace GroupOptimization.DeltaModularIP.Shared.Scenery

open Binary Replication Grid Interior Relations
open scoped Classical

private theorem physicalMinor {E V : Type} (G : Scene E V) (S : Set E) :
    HasMinor (project (total G) S)
      (LinearMap.range (Clique.cuts (G.a ∘ (Subtype.val : ↥(G.graph ∩ S) → E))
        (G.b ∘ Subtype.val))) := by
  let i : ↥(G.graph ∩ S) → S := fun e ↦ ⟨e.val,e.property.2⟩
  have inj : Function.Injective i :=
    fun _ _ eq ↦ Subtype.ext (congrArg (Subtype.val : S → E) eq)
  have eq : copies (project (total G) S) i =
      LinearMap.range (Clique.cuts (G.a ∘ (Subtype.val : ↥(G.graph ∩ S) → E))
        (G.b ∘ Subtype.val)) := by
    ext w
    rw [mem_copies]
    constructor
    · rintro ⟨_,⟨v,hv,rfl⟩,rfl⟩
      obtain ⟨x,z,_,rfl⟩ := (totalSpec G v).mp hv
      refine ⟨x,?_⟩
      funext e
      exact (ite_eq_left e.property.1 : wave G G.graph x z e.val = _).symm
    rintro ⟨x,rfl⟩
    have hw := (totalSpec G (wave G G.graph x 0)).mpr ⟨x,0,G.hidden.zero_mem,rfl⟩
    refine ⟨_,⟨_,hw,rfl⟩,?_⟩
    funext e
    exact ite_eq_left e.property.1
  rw [← eq]
  exact Minor.refl.has.read_inj inj

theorem gridMinor :
    ∀ {E V : Type} [Fintype E] [Fintype V] {n : ℕ} (G : Scene E V) (S : Set E)
      (R : Grid.Vertex n → Set V),
      WallGraph.Model G.a G.b (G.graph ∩ S) (Interior.left : Grid.Edge n → Grid.Vertex n)
        Interior.right R →
      HasMinor (project (total G) S) (Grid.gradient n) := by
  intro E V _ _ n G S R model
  have distinct : BoxGrid.Distinct (left : Edge n → Vertex n) right := by
    refine ⟨GridBasis.different,?_⟩
    intro e f eq
    apply GridBasis.distinguish
    intro p
    have val (i : Edge n) : difference n p i = p (left i) + p (right i) :=
      GridBasis.value p i
    rw [val,val]
    rcases eq with ⟨l,r⟩|⟨l,r⟩
    · rw [l,r]
    rw [l,r,add_comm]
  have diff : difference n = Clique.cuts left right := by
    exact LinearMap.ext fun p ↦ funext (GridBasis.value p)
  rw [Grid.gradient,diff]
  refine (physicalMinor G S).trans
    (BoxGrid.branchMinor _ _ _ _ R distinct model.apart model.live ?_ ?_)
  · intro j w flat
    apply model.tied j w
    rintro _ hx _ hy ⟨e,he,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩
    · exact flat ⟨e,he⟩ hx hy
    exact (flat ⟨e,he⟩ hy hx).symm
  intro e
  obtain ⟨_,hx,_,hy,l,hl,adj⟩ := model.crosses e
  refine ⟨⟨l,hl⟩,?_⟩
  rcases adj with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact .inl ⟨hx,hy⟩
  exact .inr ⟨hy,hx⟩

theorem gridWide :
    ∀ {E V : Type} [Fintype E] [Fintype V] {n : ℕ} (G : Scene E V) (S : Set E)
      (R : Grid.Vertex n → Set V),
      WallGraph.Model G.a G.b (G.graph ∩ S) (Interior.left : Grid.Edge n → Grid.Vertex n)
        Interior.right R →
      n ≤ 6 * branchWidth (project (total G) S) := by
  intro E V _ _ n G S R model
  exact (Grid.lowerBounds _ n (gridMinor G S R model)).2

end GroupOptimization.DeltaModularIP.Shared.Scenery
