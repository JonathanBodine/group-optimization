import GroupOptimization.DeltaModularIP.Shared.Scenery.Divide

/-! # Independent readings on pieces with at most three nodes -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Flaps

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations WallGraph Device Scenery

variable {E V C M J I F : Type} {d m n l w t k : ℕ}

structure Pieces (E C V : Type) where
  tag : E → C
  a : E → V
  b : E → V
  nodes : C → Set V
  root : C → V
  mem : ∀ c, root c ∈ nodes c
  small : ∀ c, (nodes c).ncard ≤ 3

def Joined (D : Pieces E C V) :=
  ∀ c, ∀ x ∈ D.nodes c, ∀ y ∈ D.nodes c, x ≠ y →
    ∃ T, Tied D.a D.b (D.tag ⁻¹' {c}) T ∧ T ∩ D.nodes c = {x,y}

abbrev Port (D : Pieces E C V) :=
  {p : C × V // p.2 ∈ D.nodes p.1 ∧ p.2 ≠ D.root p.1}

def owner (D : Pieces E C V) (i : Port D) := i.val.1

def physical (D : Pieces E C V) (h : C → Bits V) : Bits E :=
  fun e ↦ h (D.tag e) (D.a e) + h (D.tag e) (D.b e)

def input (D : Pieces E C V) (h : C → Bits V) : Bits (Port D) :=
  fun i ↦ h i.val.1 i.val.2 + h i.val.1 (D.root i.val.1)

def both (D : Pieces E C V) : (C → Bits V) →ₗ[ZMod 2] Bits (E ⊕ Port D) where
  toFun h := Sum.elim (physical D h) (input D h)
  map_add' x y := by
    funext i
    cases i <;> simp [physical, input] <;> abel
  map_smul' c x := by
    funext i
    cases i <;> simp [physical, input, mul_add]

def display (D : Pieces E C V) := LinearMap.range (both D)

def read (D : Pieces E C V) (c : C) (x : V) : Form (Port D) :=
  if h : x ∈ D.nodes c ∧ x ≠ D.root c then LinearMap.proj ⟨(c,x),h⟩ else 0

def pair (D : Pieces E C V) (c : C) (x y : V) := read D c x + read D c y

end GroupOptimization.DeltaModularIP.Shared.Flaps

end

/-! # Relative potentials on the nodes of a flap -/

namespace GroupOptimization.DeltaModularIP.Shared.Flaps

open Relations

theorem relatives :
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open WallGraph Device Scenery in
    ∀ {E C V : Type} (D : Pieces E C V),
      (∀ z : Bits (Port D), input D (fun c x ↦ read D c x z) = z) ∧
      (∀ c, ∀ x ∈ D.nodes c, ∀ h : C → Bits V,
        read D c x (input D h) = h c x + h c (D.root c)) ∧
      (∀ c, ∀ x ∈ D.nodes c, ∀ y ∈ D.nodes c, ∀ h : C → Bits V,
        pair D c x y (input D h) = h c x + h c y) := by
  intro E C V D
  have root (c) : read D c (D.root c) = 0 := by simp [read]
  have rel (c) (x) (hx : x ∈ D.nodes c) (h : C → Bits V) :
      read D c x (input D h) = h c x + h c (D.root c) := by
    by_cases eq : x = D.root c
    · rw [eq,root,LinearMap.zero_apply,CharTwo.add_self_eq_zero]
    rw [read,dite_eq_left ⟨hx,eq⟩]
    rfl
  refine ⟨?_,rel,?_⟩
  · intro z
    funext i
    obtain ⟨⟨c,x⟩,hi⟩ := i
    change read D c x z + read D c (D.root c) z = _
    rw [root,LinearMap.zero_apply,add_zero,read,dite_eq_left hi]
    rfl
  intro c x hx y hy h
  rw [pair,LinearMap.add_apply,rel c x hx,rel c y hy,add_add_add_comm,
    CharTwo.add_self_eq_zero,add_zero]

end GroupOptimization.DeltaModularIP.Shared.Flaps

/-! # The local product and its attainable inputs under edge pins -/

namespace GroupOptimization.DeltaModularIP.Shared.Flaps

open Relations

theorem product :
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open WallGraph Device Scenery in
    ∀ {E C V : Type} [Fintype V] (D : Pieces E C V), Inputs D.tag (owner D) (display D) := by
  intro E C V _ D
  constructor
  · rintro S _ ⟨h,rfl⟩
    refine ⟨S.indicator h,?_⟩
    funext j
    change Sum.elim (physical D (S.indicator h)) (input D (S.indicator h)) j =
      (Sum.elim D.tag (owner D) ⁻¹' S).indicator (Sum.elim (physical D h) (input D h)) j
    cases j with
    | inl e => by_cases he : D.tag e ∈ S <;> simp [physical,he]
    | inr i => by_cases hi : i.val.1 ∈ S <;> simp [input,owner,hi]
  · apply top_unique
    intro z _
    exact ⟨_,⟨fun c x ↦ read D c x z,rfl⟩,(relatives D).1 z⟩
  intro c
  have bound : (owner D ⁻¹' {c}).ncard ≤ (D.nodes c \ {D.root c}).ncard := by
    apply Set.ncard_le_ncard_of_injOn (fun i : Port D ↦ i.val.2)
    · intro i hi
      rw [← show i.val.1 = c from hi]
      exact i.property
    intro i hi j hj eq
    exact Subtype.ext (Prod.ext
      ((show i.val.1 = c from hi).trans (show j.val.1 = c from hj).symm) eq)
  rw [Set.ncard_sdiff_singleton_of_mem (D.mem c)] at bound
  have := D.small c
  omega

theorem attain :
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open WallGraph Device Scenery in
    ∀ {E C V : Type} (D : Pieces E C V) (P : Set E) (z : Bits (Port D)),
      z ∈ attainable (display D) P ↔
      ∃ h, input D h = z ∧ ∀ e ∈ P, h (D.tag e) (D.a e) = h (D.tag e) (D.b e) := by
  intro E C V D P z
  have zero (h : C → Bits V) (e) :
      both D h (.inl e) = 0 ↔ h (D.tag e) (D.a e) = h (D.tag e) (D.b e) := by
    exact (by decide : ∀ x y : ZMod 2, x + y = 0 ↔ x = y) _ _
  constructor
  · rintro ⟨v,hv,rfl⟩
    obtain ⟨⟨h,rfl⟩,off⟩ := PairRepair.mem_cut.mp hv
    exact ⟨h,rfl,fun e he ↦ (zero h e).mp (off _ ⟨e,he,rfl⟩)⟩
  rintro ⟨h,rfl,eq⟩
  refine ⟨both D h,PairRepair.mem_cut.mpr ⟨⟨h,rfl⟩,?_⟩,rfl⟩
  rintro _ ⟨e,he,rfl⟩
  exact (zero h e).mpr (eq e he)

end GroupOptimization.DeltaModularIP.Shared.Flaps

/-! # Replacing each piece by exactly one edge per pair of nodes -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Flaps

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations WallGraph Device Scenery

variable {E V C M J I F : Type} {d m n l w t k : ℕ}

structure Complete (N : C → Set V) (s : M → C) (l r : M → V) : Prop where
  ends : ∀ j, l j ∈ N (s j) ∧ r j ∈ N (s j) ∧ l j ≠ r j
  all : ∀ c, ∀ x ∈ N c, ∀ y ∈ N c, x ≠ y →
    ∃ j, s j = c ∧ ({l j,r j} : Set V) = {x,y}
  unique : ∀ i j, s i = s j → ({l i,r i} : Set V) = {l j,r j} → i = j

def links (D : Pieces E C V) (s : M → C) (l r : M → V) (j : M) :=
  pair D (s j) (l j) (r j)

def projected (s : M → C) (l r : M → V) (h : C → Bits V) : Bits M :=
  fun i ↦ h (s i) (l i) + h (s i) (r i)

def Compatible (D : Pieces E C V) (s : M → C) (l r : M → V) (x : Bits E) (y : Bits M) :=
  ∃ h : C → Bits V, physical D h = x ∧ projected s l r h = y

end GroupOptimization.DeltaModularIP.Shared.Flaps

end

/-! # Singleton identity devices for every untouched coordinate -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Flaps

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations WallGraph Device Scenery

variable {E V C M J I F : Type} {d m n l w t k : ℕ}

abbrev Out (S : Set E) (M : Type) := M ⊕ ↥Sᶜ

def Correspond (S : Set E) (D : Pieces S C V) (s : M → C) (l r : M → V)
    (x : Bits E) (y : Bits (Out S M)) :=
  Compatible D s l r (x ∘ Subtype.val) (y ∘ Sum.inl) ∧
    ∀ e : ↥Sᶜ, x e.val = y (.inr e)

end GroupOptimization.DeltaModularIP.Shared.Flaps

end

/-! # Replacing flaps of a graph without changing the exterior readings -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Flaps

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations WallGraph Device Scenery

variable {E V C M J I F : Type} {d m n l w t k : ℕ}

structure Installed (G : Scene E V) (S : Set E) (D : Pieces S C V)
    (A : C → Set V) : Prop where
  edges : S ⊆ G.graph
  first : D.a = G.a ∘ Subtype.val
  last : D.b = G.b ∘ Subtype.val
  ends : ∀ e, D.a e ∈ D.nodes (D.tag e) ∪ A (D.tag e) ∧
              D.b e ∈ D.nodes (D.tag e) ∪ A (D.tag e)
  apart : Pairwise (fun i j ↦ Disjoint (A i) (A j))
  nodes : ∀ i j, Disjoint (A i) (D.nodes j)
  rim : ∀ i, Disjoint (A i) G.rim
  extra : ∀ i, Disjoint (A i) (vertices G.a G.b (G.graph \ S))

def rewritten (G : Scene E V) (S : Set E) (l r : M → V) (x : Bits V) (z : Bits E) :
    Bits (Out S M) :=
  Sum.elim (Clique.cuts l r x) (wave G G.graph x z ∘ Subtype.val)

structure Replaced (G : Scene E V) (S : Set E) (l r : M → V)
    (F : Scene (Out S M) V) : Prop where
  first : F.a = Sum.elim l (G.a ∘ Subtype.val)
  last : F.b = Sum.elim r (G.b ∘ Subtype.val)
  rim : F.rim = G.rim
  graph : F.graph = Set.range Sum.inl ∪ Sum.inr '' (Subtype.val ⁻¹' G.graph)
  reads : ∀ y, y ∈ total F ↔ ∃ x z, z ∈ G.hidden ∧ rewritten G S l r x z = y

end GroupOptimization.DeltaModularIP.Shared.Flaps

end

/-! # Distinguishing node pairs and realizing their equations by pins -/

namespace GroupOptimization.DeltaModularIP.Shared.Flaps

open Relations WallGraph
open scoped Classical

theorem distinctOfRelatives (rel : (
    open Finset Matrix Module Binary Function Cap Saturation in
    open Device Scenery in
    ∀ {E C V : Type} (D : Pieces E C V),
      (∀ z : Bits (Port D), input D (fun c x ↦ read D c x z) = z) ∧
      (∀ c, ∀ x ∈ D.nodes c, ∀ h : C → Bits V,
        read D c x (input D h) = h c x + h c (D.root c)) ∧
      (∀ c, ∀ x ∈ D.nodes c, ∀ y ∈ D.nodes c, ∀ h : C → Bits V,
        pair D c x y (input D h) = h c x + h c y))) :
    open Finset Matrix Module Binary Function Cap Saturation in
    open Device Scenery in
    ∀ {E C V : Type} (D : Pieces E C V) (c : C),
      ∀ x ∈ D.nodes c, ∀ y ∈ D.nodes c, x ≠ y →
      pair D c x y ≠ 0 ∧
        ∀ u ∈ D.nodes c, ∀ v ∈ D.nodes c, u ≠ v →
          (pair D c x y = pair D c u v ↔ ({x,y} : Set V) = {u,v}) := by
  intro E C V D c
  let test (i : V) := input D (fun _ v ↦ if v = i then 1 else 0)
  have eval (i x : V) (hx : x ∈ D.nodes c) (y : V) (hy : y ∈ D.nodes c)
      (ne : x ≠ y) : pair D c x y (test i) = 1 ↔ i ∈ ({x,y} : Set V) := by
    unfold test
    rw [(rel D).2.2 c x hx y hy]
    by_cases xi : x = i
    · subst i
      simp [Ne.symm ne]
    by_cases yi : y = i
    · subst i
      simp [xi]
    simp [xi,yi,Ne.symm xi,Ne.symm yi]
  intro x hx y hy ne
  constructor
  · intro zero
    have h := (eval x x hx y hy ne).mpr (Set.mem_insert _ _)
    rw [zero,LinearMap.zero_apply] at h
    exact zero_ne_one h
  intro u hu v hv uv
  constructor
  · intro eq
    ext i
    rw [← eval i x hx y hy ne, ← eval i u hu v hv uv,eq]
  intro eq
  have xu : x ∈ ({u,v} : Set V) := eq ▸ Set.mem_insert _ _
  have yu : y ∈ ({u,v} : Set V) := eq ▸ Set.mem_insert_of_mem _ rfl
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at xu yu
  rcases xu with rfl|rfl <;> rcases yu with rfl|rfl
  · contradiction
  · rfl
  · exact add_comm _ _
  contradiction

theorem detectOfRelatives (rel : (
    open Finset Matrix Module Binary Function Cap Saturation in
    open Device Scenery in
    ∀ {E C V : Type} (D : Pieces E C V),
      (∀ z : Bits (Port D), input D (fun c x ↦ read D c x z) = z) ∧
      (∀ c, ∀ x ∈ D.nodes c, ∀ h : C → Bits V,
        read D c x (input D h) = h c x + h c (D.root c)) ∧
      (∀ c, ∀ x ∈ D.nodes c, ∀ y ∈ D.nodes c, ∀ h : C → Bits V,
        pair D c x y (input D h) = h c x + h c y))) (att : (
    open Finset Matrix Module Binary Function Cap Saturation in
    open Device Scenery in
    ∀ {E C V : Type} (D : Pieces E C V) (P : Set E) (z : Bits (Port D)),
      z ∈ attainable (display D) P ↔
      ∃ h, input D h = z ∧ ∀ e ∈ P, h (D.tag e) (D.a e) = h (D.tag e) (D.b e))) :
    open Finset Matrix Module Binary Function Cap Saturation in
    open Device Scenery in
    ∀ {E C V : Type} (D : Pieces E C V), Joined D →
      ∀ c, ∀ x ∈ D.nodes c, ∀ y ∈ D.nodes c, x ≠ y →
        Detected (display D) (D.tag ⁻¹' {c}) (pair D c x y) := by
  intro E C V D joined c x hx y hy ne
  obtain ⟨T,tied,ends⟩ := joined c x hx y hy ne
  let P := {e | D.tag e = c ∧ D.a e ∈ T ∧ D.b e ∈ T}
  refine ⟨(distinctOfRelatives rel D c x hx y hy ne).1,P,fun _ h ↦ h.1,?_⟩
  ext z
  rw [att,LinearMap.mem_ker]
  constructor
  · rintro ⟨h,rfl,pin⟩
    have ok (e) (tag : D.tag e = c) (a : D.a e ∈ T) (b : D.b e ∈ T) :
        h c (D.a e) = h c (D.b e) := by
      simpa only [tag] using pin e ⟨tag,a,b⟩
    have tx : x ∈ T ∩ D.nodes c := by rw [ends]; simp
    have ty : y ∈ T ∩ D.nodes c := by rw [ends]; simp
    have equal : h c x = h c y := by
      refine tied (h c) ?_ x tx.1 y ty.1
      rintro _ ha _ hb ⟨e,tag,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩
      · exact ok e tag ha hb
      exact (ok e tag hb ha).symm
    rw [(rel D).2.2 c x hx y hy,equal,CharTwo.add_self_eq_zero]
  intro zero
  let h := fun i v ↦ read D i v z
  have realize : input D h = z := (rel D).1 z
  have eq : h c y = h c x := by
    have a := (rel D).2.2 c x hx y hy h
    rw [realize,zero] at a
    exact add_left_cancel (a.symm.trans (CharTwo.add_self_eq_zero (h c x)).symm)
  let g (i : C) (v : V) := if i = c ∧ v ∈ T then h c x else h i v
  have agree (i) (v) (hv : v ∈ D.nodes i) : g i v = h i v := by
    unfold g
    split
    · next hmem =>
        obtain ⟨rfl,ht⟩ := hmem
        have m := ends ▸ (show v ∈ T ∩ D.nodes i from ⟨ht,hv⟩)
        simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at m
        rcases m with rfl|rfl
        · rfl
        exact eq.symm
    · rfl
  refine ⟨g,?_,?_⟩
  · refine Eq.trans ?_ realize
    funext i
    unfold input
    rw [agree _ _ i.property.1,agree _ _ (D.mem _)]
  rintro e ⟨he,ha,hb⟩
  simp [g,he,ha,hb]

end GroupOptimization.DeltaModularIP.Shared.Flaps

/-! # Node pairs are distinct detectable readings -/

namespace GroupOptimization.DeltaModularIP.Shared.Flaps

theorem distinct :
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open Relations WallGraph Device Scenery in
    ∀ {E C V : Type} (D : Pieces E C V) (c : C),
      ∀ x ∈ D.nodes c, ∀ y ∈ D.nodes c, x ≠ y →
      pair D c x y ≠ 0 ∧
        ∀ u ∈ D.nodes c, ∀ v ∈ D.nodes c, u ≠ v →
          (pair D c x y = pair D c u v ↔ ({x,y} : Set V) = {u,v}) := distinctOfRelatives relatives

theorem detect :
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open Relations WallGraph Device Scenery in
    ∀ {E C V : Type} (D : Pieces E C V), Joined D →
      ∀ c, ∀ x ∈ D.nodes c, ∀ y ∈ D.nodes c, x ≠ y →
        Detected (display D) (D.tag ⁻¹' {c}) (pair D c x y) := detectOfRelatives relatives attain

end GroupOptimization.DeltaModularIP.Shared.Flaps

/-! # Reconciling local potentials at the shared nodes of flaps -/

namespace GroupOptimization.DeltaModularIP.Shared.Flaps

open Relations Scenery
open scoped Classical

theorem reconcile :
    open Finset Matrix Module Binary Function Cap Saturation in
    open WallGraph Device in
    ∀ {E C V M : Type} (G : Scene E V) (S : Set E) (D : Pieces S C V)
      (A : C → Set V) (s : M → C) (l r : M → V), Installed G S D A →
      Complete D.nodes s l r → ∀ (x : Bits V) (h : C → Bits V),
      projected s l r h = Clique.cuts l r x →
      ∃ p : Bits V, (∀ c, ∀ v ∈ A c ∪ D.nodes c,
        p v = h c v + h c (D.root c) + x (D.root c)) ∧
        ∀ v, (∀ c, v ∉ A c) → p v = x v := by
  intro E C V M G S D A s l r inst complete x h eq
  let shift (c : C) (v : V) := h c v + h c (D.root c) + x (D.root c)
  have node (c) (v) (hv : v ∈ D.nodes c) : shift c v = x v := by
    by_cases root : v = D.root c
    · simp only [shift,root,CharTwo.add_self_eq_zero,zero_add]
    obtain ⟨j,tag,pairEq⟩ := complete.all c v hv _ (D.mem c) root
    have ord : l j = v ∧ r j = D.root c ∨ l j = D.root c ∧ r j = v := by
      have left : l j ∈ ({v,D.root c} : Set V) := pairEq ▸ Set.mem_insert _ _
      have right : r j ∈ ({v,D.root c} : Set V) := pairEq ▸ Set.mem_insert_of_mem _ (Set.mem_singleton _)
      have ne := (complete.ends j).2.2
      simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at left right
      grind
    have value : h (s j) (l j) + h (s j) (r j) = x (l j) + x (r j) := congrFun eq j
    have equal : h c v + h c (D.root c) = x v + x (D.root c) := by
      rcases ord with ⟨a,b⟩ | ⟨a,b⟩
      · rwa [tag,a,b] at value
      rwa [tag,a,b,add_comm,add_comm (x _)] at value
    unfold shift
    rw [equal,add_assoc,CharTwo.add_self_eq_zero,add_zero]
  let p (v : V) := if hv : ∃ c, v ∈ A c then shift hv.choose v else x v
  have fixed (v) (outside : ∀ c, v ∉ A c) : p v = x v := by simp [p,outside]
  refine ⟨p,?_,fixed⟩
  rintro c v (inside | atNode)
  · have hit : ∃ i, v ∈ A i := ⟨c,inside⟩
    have same : hit.choose = c := by
      by_contra ne
      exact Set.disjoint_left.mp (inst.apart ne) hit.choose_spec inside
    simp only [p,dite_eq_left hit,same,shift]
  exact (fixed v (fun i hi ↦ Set.disjoint_left.mp (inst.nodes i c) hi atNode)).trans
    (node c v atNode).symm

theorem matchReadings :
    open Finset Matrix Module Binary Function Cap Saturation in
    open WallGraph Device in
    ∀ {E C V M : Type} (G : Scene E V) (S : Set E) (D : Pieces S C V)
      (A : C → Set V) (s : M → C) (l r : M → V) (F : Scene (Out S M) V),
      Installed G S D A → Complete D.nodes s l r → Replaced G S l r F →
      (∀ x, x ∈ total G ↔ ∃ y ∈ total F, Correspond S D s l r x y) ∧
      (∀ y ∈ total F, ∃ x, Correspond S D s l r x y) := by
  intro E C V M G S D A s l r F inst complete replace
  have direct (x : Bits V) (z : Bits E) :
      Correspond S D s l r (wave G G.graph x z) (rewritten G S l r x z) := by
    refine ⟨⟨fun _ ↦ x,?_,rfl⟩,fun _ ↦ rfl⟩
    funext e
    simp only [physical,inst.first,inst.last,Function.comp_apply,wave,
      ite_eq_left (inst.edges e.property)]
  constructor
  · intro u
    rw [totalSpec]
    constructor
    · rintro ⟨x,z,hz,rfl⟩
      exact ⟨_,(replace.reads _).mpr ⟨x,z,hz,rfl⟩,direct x z⟩
    rintro ⟨y,hy,⟨h,phys,proj⟩,rest⟩
    obtain ⟨x,z,hz,rfl⟩ := (replace.reads y).mp hy
    obtain ⟨p,localEq,fixed⟩ := reconcile G S D A s l r inst complete x h proj
    have extra := boundaryValues G p x (fun v hv ↦ fixed v
      (fun i hi ↦ Set.disjoint_left.mp (inst.rim i) hi hv))
    refine ⟨p,z,hz,?_⟩
    funext e
    by_cases he : e ∈ S
    · let i : S := ⟨e,he⟩
      obtain ⟨ha,hb⟩ := inst.ends i
      have left := localEq _ _ ha.symm
      have right := localEq _ _ hb.symm
      rw [wave,ite_eq_left (inst.edges he)]
      have fst : D.a i = G.a e := congrFun inst.first i
      have snd : D.b i = G.b e := congrFun inst.last i
      rw [← fst,← snd,left,right]
      refine Eq.trans ?_ (congrFun phys i)
      change _ = h (D.tag i) (D.a i) + h (D.tag i) (D.b i)
      rw [add_add_add_comm,CharTwo.add_self_eq_zero,add_zero,
        add_add_add_comm,CharTwo.add_self_eq_zero,add_zero]
    refine Eq.trans ?_ (rest ⟨e,he⟩).symm
    change wave G G.graph p z e = wave G G.graph x z e
    by_cases hg : e ∈ G.graph
    · have agree (v) (hv : v ∈ WallGraph.vertices G.a G.b (G.graph \ S)) : p v = x v :=
        fixed v (fun i hi ↦ Set.disjoint_left.mp (inst.extra i) hi hv)
      rw [wave,wave,ite_eq_left hg,ite_eq_left hg,
        agree _ (Or.inl ⟨e,⟨hg,he⟩,rfl⟩),agree _ (Or.inr ⟨e,⟨hg,he⟩,rfl⟩)]
    simp only [wave,ite_eq_right hg,extra]
  intro y hy
  obtain ⟨x,z,_,rfl⟩ := (replace.reads y).mp hy
  exact ⟨_,direct x z⟩

end GroupOptimization.DeltaModularIP.Shared.Flaps

/-! # Extending the old exterior readings by zero on replacement edges -/

namespace GroupOptimization.DeltaModularIP.Shared.Flaps

open Relations Scenery
open scoped Classical

theorem realize :
    open Finset Matrix Module Binary Function Cap Saturation in
    open WallGraph Device in
    ∀ {E V M : Type} (G : Scene E V) (S : Set E) (l r : M → V),
      ∃ F, Replaced G S l r F := by
  intro E V M G S l r
  let pad : Bits E →ₗ[ZMod 2] Bits (Out S M) := {
    toFun := fun z ↦ Sum.elim 0 (z ∘ Subtype.val)
    map_add' := by
      intro x y
      funext i
      cases i <;> simp
    map_smul' := by
      intro a x
      funext i
      cases i <;> simp }
  let H : Set (Out S M) := Set.range Sum.inl ∪ Sum.inr '' (Subtype.val ⁻¹' G.graph)
  have vanishes (z : Bits E) (hz : ∀ e ∈ G.graph, z e = 0) :
      ∀ e ∈ H, pad z e = 0 := by
    rintro _ (⟨e,rfl⟩|⟨e,he,rfl⟩)
    · rfl
    exact hz _ he
  let F : Scene (Out S M) V := {
    a := Sum.elim l (G.a ∘ Subtype.val)
    b := Sum.elim r (G.b ∘ Subtype.val)
    graph := H
    rim := G.rim
    extra := pad.comp G.extra
    hidden := G.hidden.map pad
    quiet := fun x ↦ vanishes _ (G.quiet x)
    privateZero := by
      rintro _ ⟨z,hz,rfl⟩
      exact vanishes _ (G.privateZero z hz)
    outside := by
      intro x c hx
      rw [LinearMap.comp_apply,G.outside x c hx,map_zero] }
  have read (x : Bits V) (z : Bits E) :
      wave F F.graph x (pad z) = rewritten G S l r x z := by
    funext i
    cases i with
    | inl e =>
      have he : Sum.inl e ∈ F.graph := .inl (Set.mem_range_self _)
      rw [wave,ite_eq_left he]
      rfl
    | inr e =>
      have he : Sum.inr e ∈ F.graph ↔ e.val ∈ G.graph := by
        simp [F,H]
      simp only [wave,he,rewritten,Sum.elim_inr,Function.comp_apply]
      rfl
  refine ⟨F,rfl,rfl,rfl,rfl,?_⟩
  intro y
  rw [totalSpec]
  constructor
  · rintro ⟨x,_,⟨z,hz,rfl⟩,eq⟩
    exact ⟨x,z,hz,(read x z).symm.trans eq⟩
  rintro ⟨x,z,hz,rfl⟩
  exact ⟨x,pad z,⟨z,hz,rfl⟩,read x z⟩

end GroupOptimization.DeltaModularIP.Shared.Flaps
