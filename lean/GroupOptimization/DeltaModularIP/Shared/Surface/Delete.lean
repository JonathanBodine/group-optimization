import GroupOptimization.DeltaModularIP.Shared.Angular.Atlas
import GroupOptimization.DeltaModularIP.Shared.Terrace.Induced

/-! # Annulus data with a specified set of physical labels -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Surface

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations WallGraph Traversal PairRepair Transport Angular

variable {E V F I J K M X Y Z : Type} {h m n t k l : ℕ}

def word (a b : E → V) (H : Set E) :=
  (Device.keep H).comp (Clique.cuts a b)

def balanced [Fintype E] (a b : E → V) (H : Set E) (p : Fin (m+1) → V)
    (y : Fin (n+1) → V) (z : Bits E) (s : Bits (Fin (m+1))) (t : Bits (Fin (n+1))) :=
  ∀ x : Bits V, word a b H x ⬝ᵥ z + (cyclic m (x ∘ p) ⬝ᵥ s + cyclic n (x ∘ y) ⬝ᵥ t) = 0

def reads (c d : E → F) (H : Set E) (q : I → F) (r : J → F)
    (z : Bits E) (s : Bits I) (t : Bits J) :=
  ∃ (f : Bits F) (u v : ZMod 2), (∀ e ∈ H, Clique.cuts c d f e = z e) ∧
    (∀ i, f (q i) + u = s i) ∧ ∀ j, f (r j) + v = t j

def star (a b : E → V) (H : Set E) (c d : E → F) (p : I → V) (q : I → F) :=
  ∀ (x : V) (f : Bits F), (∀ e ∈ H, incident a b x e → f (c e) = f (d e)) →
    ∃ z, (∀ e ∈ H, incident a b x e → f (c e) = z ∧ f (d e) = z) ∧
      ∀ i, p i = x → f (q i) = z

structure MapData [Fintype E] (a b : E → V) (H : Set E) (p : Fin (m+1) → V)
    (y : Fin (n+1) → V) (c d : E → F) (q : Fin (m+1) → F) (r : Fin (n+1) → F) : Prop where
  law : ∀ z s t, balanced a b H p y z s t ↔ reads c d H q r z s t
  localFaces : star a b H c d p q

def Seam (c d : E → F) (H : Set E) (q : I → F) (r : J → F) (S : Set E) :=
  ∃ f : Bits F, f ∘ q = 1 ∧ f ∘ r = 0 ∧ ∀ e ∈ H, e ∉ S → f (c e) = f (d e)

end GroupOptimization.DeltaModularIP.Shared.Surface

end

/-! # Collapsing the faces along the deleted labels -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Surface

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations WallGraph Traversal PairRepair Transport Angular

variable {E V F I J K M X Y Z : Type} {h m n t k l : ℕ}

structure Identify (a b : E → V) (P : Set E) (g : V → V) : Prop where
  pin : ∀ e ∈ P, g (a e) = g (b e)
  preserve : ∀ x : Bits V, (∀ e ∈ P, x (a e) = x (b e)) → x ∘ g = x

end GroupOptimization.DeltaModularIP.Shared.Surface

end

/-! # Deleting edges by identifying the adjacent faces -/

namespace GroupOptimization.DeltaModularIP.Shared.Surface

open Relations

variable {E V F I J : Type} {H L : Set E} {c d : E → F} {q : I → F} {r : J → F}
    {g : F → F}

private theorem restrict_dot [Fintype E] (sub : L ⊆ H) (a b : E → V) (x : Bits V)
    (z : Bits E) : word a b L x ⬝ᵥ z = word a b H x ⬝ᵥ Device.keep L z := by
  apply Finset.sum_congr rfl
  intro e _
  change L.indicator (Clique.cuts a b x) e * z e =
    H.indicator (Clique.cuts a b x) e * L.indicator z e
  by_cases he : e ∈ L
  · simp [he,sub he]
  simp [he]

private theorem restrict_reads (sub : L ⊆ H) (idn : Identify c d (H \ L) g)
    (z : Bits E) (s : Bits I) (t : Bits J) :
    reads c d H q r (Device.keep L z) s t ↔
      reads (g ∘ c) (g ∘ d) L (g ∘ q) (g ∘ r) z s t := by
  constructor
  · rintro ⟨f,u,v,edge,left,right⟩
    have const : f ∘ g = f := by
      apply idn.preserve
      intro e he
      have eq : f (c e) + f (d e) = L.indicator z e := edge e he.1
      rw [Set.indicator_of_notMem he.2] at eq
      exact add_right_cancel (eq.trans (CharTwo.add_self_eq_zero (f (d e))).symm)
    have fixed (x : F) : f (g x) = f x := congrFun const x
    refine ⟨f,u,v,?_,?_,?_⟩
    · intro e he
      change f (g (c e)) + f (g (d e)) = z e
      rw [fixed,fixed]
      exact (edge e (sub he)).trans (Set.indicator_of_mem he z)
    · intro i
      simp only [Function.comp_apply,fixed,left]
    intro j
    simp only [Function.comp_apply,fixed,right]
  rintro ⟨f,u,v,edge,left,right⟩
  refine ⟨f ∘ g,u,v,?_,left,right⟩
  intro e he
  change f (g (c e)) + f (g (d e)) = L.indicator z e
  by_cases hl : e ∈ L
  · rw [Set.indicator_of_mem hl]
    exact edge e hl
  rw [Set.indicator_of_notMem hl,idn.pin e ⟨he,hl⟩,CharTwo.add_self_eq_zero]

theorem delete :
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open WallGraph Traversal PairRepair Transport Angular in
    ∀ {E V F : Type} [Fintype E] {m n : ℕ} {a b : E → V} {H : Set E}
      {p : Fin (m+1) → V} {y : Fin (n+1) → V} {c d : E → F}
      {q : Fin (m+1) → F} {r : Fin (n+1) → F}, MapData a b H p y c d q r →
      ∀ {L : Set E} {g : F → F}, L ⊆ H → Identify c d (H \ L) g →
      MapData a b L p y (g ∘ c) (g ∘ d) (g ∘ q) (g ∘ r) := by
  intro E V F _ m n a b H p y c d q r data L g sub idn
  constructor
  · intro z s t
    rw [← restrict_reads sub idn,← data.law]
    simp only [balanced,restrict_dot sub a b _ z]
  intro x f localEq
  have agree : ∀ e ∈ H, Angular.incident a b x e → (f ∘ g) (c e) = (f ∘ g) (d e) := by
    intro e he hit
    by_cases hl : e ∈ L
    · exact localEq e hl hit
    exact congrArg f (idn.pin e ⟨he,hl⟩)
  obtain ⟨z,all,root⟩ := data.localFaces x (f ∘ g) agree
  exact ⟨z,fun e he ↦ all e (sub he),root⟩

theorem seamDelete :
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open WallGraph Traversal PairRepair Transport Angular in
    ∀ {E I J F : Type} {H L S : Set E} {c d : E → F} {q : I → F} {r : J → F}
      {g : F → F}, L ⊆ H → Identify c d (H \ L) g →
      Seam c d H q r S → S ∩ H ⊆ L → Seam (g ∘ c) (g ∘ d) L (g ∘ q) (g ∘ r) S := by
  rintro E I J F H L S c d q r g sub idn ⟨f,left,right,edge⟩ keep
  have const : f ∘ g = f := idn.preserve f fun e he ↦
    edge e he.1 (fun hs ↦ he.2 (keep ⟨hs,he.1⟩))
  refine ⟨f,?_,?_,?_⟩
  · exact (congrArg (fun h ↦ h ∘ q) const).trans left
  · exact (congrArg (fun h ↦ h ∘ r) const).trans right
  intro e he hs
  exact (congrFun const (c e)).trans ((edge e (sub he) hs).trans (congrFun const (d e)).symm)

end GroupOptimization.DeltaModularIP.Shared.Surface

/-! # Suppressing contracted physical coordinates -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Surface

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations WallGraph Traversal PairRepair Transport Angular

variable {E V F I J K M X Y Z : Type} {h m n t k l : ℕ}

def independent (a b : E → V) (P : Set E) :=
  ∀ z : Bits E, ∃ x : Bits V, ∀ e ∈ P, Clique.cuts a b x e = z e

def separate (g : V → V) (p : I → V) (y : J → V) :=
  Set.InjOn g (Set.range p ∪ Set.range y)

end GroupOptimization.DeltaModularIP.Shared.Surface

end

/-! # Contracting independent edges preserves the surface data -/

namespace GroupOptimization.DeltaModularIP.Shared.Surface

open Angular

theorem pinOf (pinLaw : (
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open Relations WallGraph Traversal PairRepair Transport in
    ∀ {E V : Type} [Fintype E] {m n : ℕ} (a b : E → V) (H P : Set E)
      (p : Fin (m+1) → V) (y : Fin (n+1) → V) (g : V → V),
      P ⊆ H → Identify a b P g →
      ∀ z s t, balanced (g ∘ a) (g ∘ b) (H \ P) (g ∘ p) (g ∘ y) z s t ↔
        ∃ w, balanced a b H p y w s t ∧ ∀ e ∈ H \ P, w e = z e)) (pinFlat : (
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open Relations WallGraph Traversal PairRepair Transport in
    ∀ {E V F : Type} [Fintype E] {m n : ℕ} {a b : E → V} {H : Set E}
      {p : Fin (m+1) → V} {y : Fin (n+1) → V} {c d : E → F}
      {q : Fin (m+1) → F} {r : Fin (n+1) → F}, MapData a b H p y c d q r →
      ∀ {P : Set E} {g : V → V}, P ⊆ H → Identify a b P g →
      independent a b P → separate g p y →
      ∀ x (f : Bits F),
      (∀ e ∈ H \ P, incident (g ∘ a) (g ∘ b) x e → f (c e) = f (d e)) →
      ∀ e ∈ H, incident (g ∘ a) (g ∘ b) x e → f (c e) = f (d e))) :
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open Relations WallGraph Traversal PairRepair Transport in
    ∀ {E V F : Type} [Fintype E] {m n : ℕ} {a b : E → V} {H : Set E}
      {p : Fin (m+1) → V} {y : Fin (n+1) → V} {c d : E → F}
      {q : Fin (m+1) → F} {r : Fin (n+1) → F}, MapData a b H p y c d q r →
      ∀ {P : Set E} {g : V → V}, P ⊆ H → Identify a b P g →
      independent a b P → separate g p y →
        MapData (g ∘ a) (g ∘ b) (H \ P) (g ∘ p) (g ∘ y) c d q r := by
  intro E V F _ m n a b H p y c d q r data P g sub idn ind sep
  constructor
  · intro z s t
    rw [pinLaw a b H P p y g sub idn]
    constructor
    · rintro ⟨w,hw,agree⟩
      obtain ⟨f,u,v,edge,left,right⟩ := (data.law w s t).mp hw
      exact ⟨f,u,v,fun e he ↦ (edge e he.1).trans (agree e he),left,right⟩
    rintro ⟨f,u,v,edge,left,right⟩
    exact ⟨Clique.cuts c d f,(data.law _ s t).mpr ⟨f,u,v,fun _ _ ↦ rfl,left,right⟩,edge⟩
  intro x f flat
  have all := pinFlat data sub idn ind sep x f flat
  have chooseValue (w : V) : ∃ z : ZMod 2, (g w ≠ x → z = 0) ∧
      (g w = x → (∀ e ∈ H, incident a b w e → f (c e) = z ∧ f (d e) = z) ∧
        ∀ i, p i = w → f (q i) = z) := by
    by_cases hit : g w = x
    · have localEq (e) (he : e ∈ H) (inc : incident a b w e) : f (c e) = f (d e) := by
        apply all e he
        exact inc.imp (fun ha ↦ (congrArg g ha).trans hit) (fun hb ↦ (congrArg g hb).trans hit)
      obtain ⟨z,hz⟩ := data.localFaces w f localEq
      exact ⟨z,fun h ↦ (h hit).elim,fun _ ↦ hz⟩
    exact ⟨0,fun _ ↦ rfl,fun h ↦ (hit h).elim⟩
  choose h zero value using chooseValue
  have fixed : h ∘ g = h := by
    apply idn.preserve
    intro e he
    have eq := idn.pin e he
    by_cases ha : g (a e) = x
    · have hb := eq.symm.trans ha
      exact ((value _ ha).1 e (sub he) (Or.inl rfl)).1.symm.trans
        ((value _ hb).1 e (sub he) (Or.inr rfl)).1
    exact (zero _ ha).trans (zero _ (fun hb ↦ ha (eq.trans hb))).symm
  have atX (w : V) (hw : g w = x) : h w = h x :=
    (congrFun fixed w).symm.trans (congrArg h hw)
  refine ⟨h x,?_,?_⟩
  · rintro e he (ha|hb)
    · rw [← atX (a e) ha]
      exact (value _ ha).1 e he.1 (Or.inl rfl)
    rw [← atX (b e) hb]
    exact (value _ hb).1 e he.1 (Or.inr rfl)
  intro i hi
  exact ((value (p i) hi).2 i rfl).trans (atX _ hi)

end GroupOptimization.DeltaModularIP.Shared.Surface

/-! # Removing isolated contacts from the outer boundary -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Surface

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations WallGraph Traversal PairRepair Transport Angular

variable {E V F I J K M X Y Z : Type} {h m n t k l : ℕ}

def clear (a b : E → V) (H : Set E) (p : Fin (m+1) → V) (y : I → V)
    (j : Fin (k+1) ↪o Fin (m+1)) :=
  Injective p ∧ ∀ i ∉ Set.range j, p i ∉ vertices a b H ∪ Set.range y

end GroupOptimization.DeltaModularIP.Shared.Surface

end

/-! # Suppressing isolated outer contacts -/

namespace GroupOptimization.DeltaModularIP.Shared.Surface

open Relations WallGraph PairRepair

theorem reduce :
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open Traversal Transport Angular in
    ∀ {E V : Type} [Fintype E] {m n k : ℕ} (a b : E → V) (H : Set E)
      (p : Fin (m+1) → V) (y : Fin (n+1) → V) (j : Fin (k+1) ↪o Fin (m+1)),
      clear a b H p y j → ∀ z s t, balanced a b H p y z s t →
      balanced a b H (p ∘ j) y z (s ∘ j) t := by
  intro E V _ m n k a b H p y j iso z s t bal x
  obtain ⟨g,spec⟩ := Exterior.groupGaps j
  let w := x ∘ p ∘ j
  let u : Bits V := Function.extend p (w ∘ g) x
  have atP (i) : u (p i) = w (g i) := iso.1.extend_apply (w ∘ g) x i
  have fixed (v) (hv : v ∈ vertices a b H ∪ Set.range y) : u v = x v := by
    by_cases hp : v ∈ Set.range p
    · obtain ⟨i,rfl⟩ := hp
      have keep : i ∈ Set.range j := by_contra fun miss ↦ iso.2 i miss hv
      obtain ⟨l,rfl⟩ := keep
      rw [atP,(spec.1 l).1]
      rfl
    exact Function.extend_apply' _ _ _ hp
  have physical : word a b H u = word a b H x := by
    funext e
    change H.indicator (Clique.cuts a b u) e = H.indicator (Clique.cuts a b x) e
    by_cases he : e ∈ H
    · rw [Set.indicator_of_mem he,Set.indicator_of_mem he]
      change u (a e) + u (b e) = x (a e) + x (b e)
      rw [fixed _ (Or.inl (Or.inl ⟨e,he,rfl⟩)),fixed _ (Or.inl (Or.inr ⟨e,he,rfl⟩))]
    simp [he]
  have inner : u ∘ y = x ∘ y := funext fun i ↦ fixed _ (Or.inr (Set.mem_range_self i))
  have outer : u ∘ p = Replication.read (ZMod 2) g w := funext atP
  have eq := bal u
  rw [physical,inner,outer,dotProduct_comm _ s,Exterior.readTable j g spec w s,
    dotProduct_comm (CyclicTest.readCols j s)] at eq
  exact eq

theorem shrinkOf (extend : (
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open Traversal Transport Angular in
    ∀ {E V : Type} [Fintype E] {m n k : ℕ} (a b : E → V) (H : Set E)
      (p : Fin (m+1) → V) (y : Fin (n+1) → V) (j : Fin (k+1) ↪o Fin (m+1)),
      ∀ z s t, balanced a b H (p ∘ j) y z s t →
      ∃ w, balanced a b H p y z w t ∧ w ∘ j = s)) :
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open Traversal Transport Angular in
    ∀ {E V F : Type} [Fintype E] {m n : ℕ} {a b : E → V} {H : Set E}
      {p : Fin (m+1) → V} {y : Fin (n+1) → V} {c d : E → F}
      {q : Fin (m+1) → F} {r : Fin (n+1) → F}, MapData a b H p y c d q r →
      ∀ {k : ℕ} (j : Fin (k+1) ↪o Fin (m+1)),
      clear a b H p y j → MapData a b H (p ∘ j) y c d (q ∘ j) r := by
  intro E V F _ m n a b H p y c d q r data k j iso
  constructor
  · intro z s t
    constructor
    · intro bal
      obtain ⟨w,big,rfl⟩ := extend a b H p y j z s t bal
      obtain ⟨f,u,v,edge,left,right⟩ := (data.law z w t).mp big
      exact ⟨f,u,v,edge,fun i ↦ left (j i),right⟩
    rintro ⟨f,u,v,edge,left,right⟩
    let w := fun i ↦ f (q i) + u
    have big := (data.law z w t).mpr ⟨f,u,v,edge,fun _ ↦ rfl,right⟩
    have eq : w ∘ j = s := funext left
    rw [← eq]
    exact reduce a b H p y j iso z w t big
  intro x f flat
  obtain ⟨z,edge,rim⟩ := data.localFaces x f flat
  exact ⟨z,edge,fun i ↦ rim (j i)⟩

end GroupOptimization.DeltaModularIP.Shared.Surface

/-! # Finite annular presentations and independent contraction sets -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Surface

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations WallGraph Traversal PairRepair Transport Angular

variable {E V F I J K M X Y Z : Type} {h m n t k l : ℕ}

def Band [Fintype E] (a b : E → V) (H : Set E)
    (p : Fin (m+1) → V) (y : Fin (n+1) → V) (C : Set (Set E)) :=
  ∃ (F : Type) (_ : Fintype F) (c d : E → F) (q : Fin (m+1) → F) (r : Fin (n+1) → F),
    MapData a b H p y c d q r ∧ ∀ L ∈ C, Seam c d H q r L

end GroupOptimization.DeltaModularIP.Shared.Surface

end

/-! # Ordering the contacts of a vertex barrier -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Surface

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations WallGraph Traversal PairRepair Transport Angular

variable {E V F I J K M X Y Z : Type} {h m n t k l : ℕ}

def arms (a b : E → V) (H : Set E) (p : Fin (m+1) → V)
    (D K : Set V) (L : K → Set V) :=
  Linkage.Connects (Terrace.sub a H) (Terrace.sub b H) D K (Set.range p) L

structure Trimmed (p : Fin (m+1) → V) (D K : Set V) (L : K → Set V)
    (u : K → Fin (m+1)) : Prop where
  dis : Pairwise (fun i j ↦ Disjoint (L i) (L j))
  ends : ∀ i, i.val ∈ L i
  small : ∀ i, L i ⊆ insert i.val D
  contact : ∀ i, p (u i) ∈ L i
  only : ∀ i j, p j ∈ L i → u i = j

def roots (L : K → Set V) (a b : E → V) (H : Set E) :=
  {e | e ∈ H ∧ a e ≠ b e ∧ ∃ i, a e ∈ L i ∧ b e ∈ L i}

end GroupOptimization.DeltaModularIP.Shared.Surface

end

/-! # First contacts and the induced order on a barrier -/

namespace GroupOptimization.DeltaModularIP.Shared.Surface

open WallGraph Function

theorem trim :
    open Finset Matrix Module Binary Cap Saturation in
    open scoped Classical in
    open Relations Traversal PairRepair Transport Angular in
    ∀ {E V : Type} {m : ℕ} {a b : E → V} {H : Set E} {p : Fin (m+1) → V}
      {D K : Set V} {L : K → Set V}, Injective p → arms a b H p D K L →
      ∃ T u, Trimmed p D K T u ∧ ∀ i, T i ⊆ L i ∧ Tied a b H (T i) := by
  intro E V m a b H p D K L inj paths
  have piece (i : K) : ∃ T ⊆ L i, Tied a b H T ∧ i.val ∈ T ∧
      ∃ j, T ∩ Set.range p = {p j} := by
    obtain ⟨whole,start,meet,_⟩ := paths.2 i
    obtain ⟨T,sub,tied,mem,x,eq⟩ := Terrace.first a b H _ _ _
      ((Terrace.restricted a b H _).mp whole) start meet
    have hx : x ∈ T ∩ Set.range p := eq.symm ▸ Set.mem_singleton _
    obtain ⟨j,rfl⟩ := hx.2
    exact ⟨T,sub,tied,mem,j,eq⟩
  choose T sub tied mem u eq using piece
  refine ⟨T,u,⟨fun i j ne ↦ (paths.1 ne).mono (sub i) (sub j),mem,
    fun i ↦ (sub i).trans (paths.2 i).2.2.2,?_,?_⟩,fun i ↦ ⟨sub i,tied i⟩⟩
  · intro i
    have h : p (u i) ∈ T i ∩ Set.range p := by rw [eq]; exact Set.mem_singleton _
    exact h.1
  intro i j hj
  have h : p j ∈ T i ∩ Set.range p := ⟨hj,⟨j,rfl⟩⟩
  rw [eq,Set.mem_singleton_iff] at h
  exact inj h.symm

theorem enumerate :
    open Finset Matrix Module Binary Cap Saturation in
    open scoped Classical in
    open Relations Traversal PairRepair Transport Angular in
    ∀ {V : Type} [Fintype V] {m l : ℕ} {p : Fin (m+1) → V}
      {D K : Set V} {L : K → Set V} {u : K → Fin (m+1)},
      Trimmed p D K L u → K.ncard = l+1 →
      ∃ e : Fin (l+1) ≃ K, StrictMono (u ∘ e) := by
  classical
  intro V _ m l p D K L u trimmed size
  have inj : Injective u := by
    intro i j eq
    by_contra ne
    exact Set.disjoint_left.mp (trimmed.dis ne) (trimmed.contact i)
      (eq.symm ▸ trimmed.contact j)
  let _ := LinearOrder.lift' u inj
  have card : Fintype.card K = l+1 := by
    rwa [← Nat.card_eq_fintype_card,Nat.card_coe_set_eq]
  let e := Fintype.orderIsoFinOfCardEq K card
  exact ⟨e.toEquiv,fun _ _ h ↦ e.strictMono h⟩

end GroupOptimization.DeltaModularIP.Shared.Surface

/-! # Moving an annulus boundary to a tight separator -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Surface

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations WallGraph Traversal PairRepair Transport Angular

variable {E V F I J K M X Y Z : Type} {h m n t k l : ℕ}

structure Landing (a b : E → V) (H : Set E) (p : Fin (m+1) → V)
    (D K : Set V) (q : Fin (l+1) → V) : Prop where
  exact : Set.range q = K
  inj : Injective q
  shift : ∀ [Fintype E] {n : ℕ} (y : Fin (n+1) → V) (X L : Set E) (C : Set (Set E)),
    H ⊆ X → L ⊆ X → Disjoint (vertices a b L) D → Disjoint (Set.range y) (D ∪ K) →
    Band a b X p y C → (∀ S ∈ C, S ∩ X ⊆ L) → Band a b L q y C

end GroupOptimization.DeltaModularIP.Shared.Surface

end

/-! # Extending a balance across contracted edges -/

namespace GroupOptimization.DeltaModularIP.Shared.Surface

open Relations PairRepair

variable {E V : Type} {a b : E → V} {P H : Set E}

private theorem word_zero (x : Bits V) :
    word a b P x = 0 ↔ ∀ e ∈ P, x (a e) = x (b e) := by
  constructor
  · intro eq e he
    have val : P.indicator (Clique.cuts a b x) e = 0 := congrFun eq e
    rw [Set.indicator_of_mem he] at val
    exact add_right_cancel (val.trans (CharTwo.add_self_eq_zero (x (b e))).symm)
  intro same
  funext e
  change P.indicator (Clique.cuts a b x) e = 0
  by_cases he : e ∈ P
  · rw [Set.indicator_of_mem he]
    change x (a e) + x (b e) = 0
    rw [same e he,CharTwo.add_self_eq_zero]
  exact Set.indicator_of_notMem he _

private theorem split_word [Fintype E] (sub : P ⊆ H) (x : Bits V)
    {w z c : Bits E} (rest : ∀ e ∈ H \ P, w e = z e) (pin : ∀ e ∈ P, w e = c e) :
    word a b H x ⬝ᵥ w = word a b P x ⬝ᵥ c + word a b (H \ P) x ⬝ᵥ z := by
  simp only [dotProduct,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro e _
  change H.indicator (Clique.cuts a b x) e * w e =
    P.indicator (Clique.cuts a b x) e * c e +
      (H \ P).indicator (Clique.cuts a b x) e * z e
  by_cases hp : e ∈ P
  · simp [hp,sub hp,pin e hp]
  by_cases he : e ∈ H
  · simp [hp,he,rest e ⟨he,hp⟩]
  simp [he,hp]

theorem pinLaw :
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open WallGraph Traversal Transport Angular in
    ∀ {E V : Type} [Fintype E] {m n : ℕ} (a b : E → V) (H P : Set E)
      (p : Fin (m+1) → V) (y : Fin (n+1) → V) (g : V → V),
      P ⊆ H → Identify a b P g →
      ∀ z s t, balanced (g ∘ a) (g ∘ b) (H \ P) (g ∘ p) (g ∘ y) z s t ↔
        ∃ w, balanced a b H p y w s t ∧ ∀ e ∈ H \ P, w e = z e := by
  classical
  intro E V _ m n a b H P p y g sub idn z s t
  constructor
  · intro bal
    let f : Bits V →ₗ[ZMod 2] ZMod 2 :=
      (dotProductBilin (ZMod 2) (ZMod 2) z).comp (word a b (H \ P)) +
        ((dotProductBilin (ZMod 2) (ZMod 2) s).comp
          ((cyclic m).comp (Replication.read (ZMod 2) p)) +
        (dotProductBilin (ZMod 2) (ZMod 2) t).comp
          ((cyclic n).comp (Replication.read (ZMod 2) y)))
    have eval (x : Bits V) : f x = word a b (H \ P) x ⬝ᵥ z +
        (cyclic m (x ∘ p) ⬝ᵥ s + cyclic n (x ∘ y) ⬝ᵥ t) := by
      rw [dotProduct_comm _ z,dotProduct_comm _ s,dotProduct_comm _ t]
      rfl
    have kill : ∀ x ∈ (⊤ : Space V), word a b P x = 0 → f x = 0 := by
      intro x _ hx
      have eq : f (x ∘ g) = 0 := by
        rw [eval]
        exact bal x
      rwa [idn.preserve x ((word_zero x).mp hx)] at eq
    obtain ⟨c,hc⟩ := Transport.descendDot ⊤ (word a b P) f kill
    let w : Bits E := fun e ↦ if e ∈ P then c e else z e
    have rest : ∀ e ∈ H \ P, w e = z e := fun e he ↦ ite_eq_right he.2
    have pin : ∀ e ∈ P, w e = c e := fun e he ↦ ite_eq_left he
    refine ⟨w,?_,rest⟩
    intro x
    rw [split_word sub x rest pin,add_assoc,← eval,← hc x Submodule.mem_top,
      CharTwo.add_self_eq_zero]
  rintro ⟨w,bal,rest⟩ x
  have zero : word a b P (x ∘ g) = 0 :=
    (word_zero _).mpr fun e he ↦ congrArg x (idn.pin e he)
  have eq := bal (x ∘ g)
  rw [split_word sub _ rest (c := w) (fun _ _ ↦ rfl),zero,zero_dotProduct,zero_add] at eq
  exact eq

end GroupOptimization.DeltaModularIP.Shared.Surface

/-! # Detecting a pinned edge by a potential supported on its contracted vertex -/

namespace GroupOptimization.DeltaModularIP.Shared.Surface

open Relations Angular
open scoped Classical

variable {E V I J : Type} {a b : E → V} {g : V → V} {P : Set E}
    {p : I → V} {y : J → V}

private theorem offset (sep : separate g p y) (x : V) (w : Bits V) :
    ∃ t, ∀ v ∈ Set.range p ∪ Set.range y, g v = x → w v = t := by
  by_cases h : ∃ v ∈ Set.range p ∪ Set.range y, g v = x
  · obtain ⟨v,hv,eq⟩ := h
    exact ⟨w v,fun i hi e ↦ congrArg w (sep hi hv (e.trans eq.symm))⟩
  exact ⟨0,fun v hv e ↦ (h ⟨v,hv,e⟩).elim⟩

private theorem unit (pin : Identify a b P g) (ind : independent a b P)
    (sep : separate g p y) {x : V} {e : E}
    (touch : incident (g ∘ a) (g ∘ b) x e) :
    ∃ u : Bits V, u ∘ p = 0 ∧ u ∘ y = 0 ∧
      (∀ v, g v ≠ x → u v = 0) ∧
      ∀ i ∈ P, Clique.cuts a b u i = (Pi.single e 1 : Bits E) i := by
  obtain ⟨w,read⟩ := ind (Pi.single e 1)
  obtain ⟨t,agree⟩ := offset sep x w
  let u : Bits V := fun v ↦ if g v = x then w v + t else 0
  have zero (v) (hv : v ∈ Set.range p ∪ Set.range y) : u v = 0 := by
    by_cases h : g v = x
    · simp only [u,ite_eq_left h,agree v hv h,CharTwo.add_self_eq_zero]
    exact ite_eq_right h
  refine ⟨u,funext fun i ↦ zero _ (.inl (Set.mem_range_self i)),
    funext fun i ↦ zero _ (.inr (Set.mem_range_self i)),fun _ h ↦ ite_eq_right h,?_⟩
  intro i hi
  change u (a i) + u (b i) = _
  by_cases hit : g (a i) = x
  · have hit' := (pin.pin i hi).symm.trans hit
    simp only [u,ite_eq_left hit,ite_eq_left hit']
    rw [add_add_add_comm,CharTwo.add_self_eq_zero,add_zero]
    exact read i hi
  have miss : g (b i) ≠ x := fun h ↦ hit ((pin.pin i hi).trans h)
  have ne : i ≠ e := by
    rintro rfl
    exact touch.elim hit miss
  rw [Pi.single_eq_of_ne ne]
  simp only [u,ite_eq_right hit,ite_eq_right miss,zero_add]

theorem pinFlat :
    open Finset Matrix Module Binary Function Cap Saturation in
    open WallGraph Traversal PairRepair Transport in
    ∀ {E V F : Type} [Fintype E] {m n : ℕ} {a b : E → V} {H : Set E}
      {p : Fin (m+1) → V} {y : Fin (n+1) → V} {c d : E → F}
      {q : Fin (m+1) → F} {r : Fin (n+1) → F}, MapData a b H p y c d q r →
      ∀ {P : Set E} {g : V → V}, P ⊆ H → Identify a b P g →
      independent a b P → separate g p y →
      ∀ x (f : Bits F),
      (∀ e ∈ H \ P, incident (g ∘ a) (g ∘ b) x e → f (c e) = f (d e)) →
      ∀ e ∈ H, incident (g ∘ a) (g ∘ b) x e → f (c e) = f (d e) := by
  intro E V F _ m n a b H p y c d q r data P g _ pin ind sep x f flat e he touch
  by_cases hp : e ∈ P
  · obtain ⟨u,outer,inner,off,read⟩ := unit pin ind sep touch
    have balance := (data.law (Clique.cuts c d f) (f ∘ q) (f ∘ r)).mpr
      ⟨f,0,0,fun _ _ ↦ rfl,fun _ ↦ add_zero _,fun _ ↦ add_zero _⟩ u
    rw [outer,inner,map_zero,map_zero,zero_dotProduct,zero_dotProduct,zero_add,add_zero,
      dotProduct,Finset.sum_eq_single_of_mem e (Finset.mem_univ _)] at balance
    · change H.indicator (Clique.cuts a b u) e * (f (c e) + f (d e)) = 0 at balance
      rw [Set.indicator_of_mem he,read e hp,Pi.single_eq_same,one_mul] at balance
      exact (by decide : ∀ a b : ZMod 2, a + b = 0 → a = b) _ _ balance
    intro i _ ne
    change H.indicator (Clique.cuts a b u) i * (f (c i) + f (d i)) = 0
    by_cases hi : i ∈ H
    · rw [Set.indicator_of_mem hi]
      by_cases h : i ∈ P
      · rw [read i h,Pi.single_eq_of_ne ne,zero_mul]
      by_cases hit : incident (g ∘ a) (g ∘ b) x i
      · rw [flat i ⟨hi,h⟩ hit,CharTwo.add_self_eq_zero,mul_zero]
      change (u (a i) + u (b i)) * _ = 0
      rw [off _ (fun eq ↦ hit (.inl eq)),off _ (fun eq ↦ hit (.inr eq)),zero_add,zero_mul]
    rw [Set.indicator_of_notMem hi,zero_mul]
  exact flat e ⟨he,hp⟩ touch

end GroupOptimization.DeltaModularIP.Shared.Surface

/-! # Extending boundary coefficients across omitted contacts -/

namespace GroupOptimization.DeltaModularIP.Shared.Surface

open Relations PairRepair

private theorem extend_cyclic {k m : ℕ} (j : Fin (k+1) ↪o Fin (m+1))
    (s : Bits (Fin (k+1))) :
    ∃ w : Bits (Fin (m+1)), w ∘ j = s ∧
      ∀ x : Bits (Fin (m+1)), cyclic m x ⬝ᵥ w = cyclic k (x ∘ j) ⬝ᵥ s := by
  obtain ⟨p,spec⟩ := Exterior.groupGaps j
  let u : Bits (Fin (m+1)) := s ∘ p
  have read : u ∘ j = s := funext fun i ↦ congrArg s (spec.1 i).1
  let d := (Device.keep (Set.range j)ᶜ).comp (cyclic m)
  let f := (dotProductBilin (ZMod 2) (ZMod 2) s).comp
      ((cyclic k).comp (Replication.read (ZMod 2) j)) -
    (dotProductBilin (ZMod 2) (ZMod 2) u).comp (cyclic m)
  have eval (x : Bits (Fin (m+1))) :
      f x = cyclic k (x ∘ j) ⬝ᵥ s - cyclic m x ⬝ᵥ u := by
    rw [dotProduct_comm _ s,dotProduct_comm _ u]
    rfl
  have kill : ∀ x ∈ (⊤ : Space (Fin (m+1))), d x = 0 → f x = 0 := by
    intro x _ zero
    have pin : ∀ i ∉ Set.range j, cyclic m x i = 0 := by
      intro i hi
      have eq : (Set.range j)ᶜ.indicator (cyclic m x) i = 0 := congrFun zero i
      rwa [Set.indicator_of_mem (show i ∈ (Set.range j)ᶜ from hi)] at eq
    obtain ⟨y,hy⟩ := Exterior.integrate j p spec x pin
    have sel : x ∘ j = y := by
      rw [← hy]
      exact funext fun i ↦ congrArg y (spec.1 i).1
    rw [eval,sel,← hy,dotProduct_comm _ u,Exterior.readTable j p spec y u]
    change cyclic k y ⬝ᵥ s - (u ∘ j) ⬝ᵥ cyclic k y = 0
    rw [read,dotProduct_comm,sub_self]
  obtain ⟨v,hv⟩ := Transport.descendDot ⊤ d f kill
  refine ⟨Device.keep (Set.range j)ᶜ v + u,?_,?_⟩
  · funext i
    change (Set.range j)ᶜ.indicator v (j i) + u (j i) = s i
    rw [Set.indicator_of_notMem (show j i ∉ (Set.range j)ᶜ from fun h ↦ h ⟨i,rfl⟩),
      zero_add]
    exact congrFun read i
  intro x
  have eq : cyclic m x ⬝ᵥ Device.keep (Set.range j)ᶜ v = d x ⬝ᵥ v := by
    apply Finset.sum_congr rfl
    intro i _
    change cyclic m x i * (Set.range j)ᶜ.indicator v i =
      (Set.range j)ᶜ.indicator (cyclic m x) i * v i
    by_cases hi : i ∈ Set.range j <;> simp [hi]
  rw [dotProduct_add,eq,← hv x Submodule.mem_top,eval,sub_add_cancel]

theorem extend :
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open WallGraph Traversal Transport Angular in
    ∀ {E V : Type} [Fintype E] {m n k : ℕ} (a b : E → V) (H : Set E)
      (p : Fin (m+1) → V) (y : Fin (n+1) → V) (j : Fin (k+1) ↪o Fin (m+1)),
      ∀ z s t, balanced a b H (p ∘ j) y z s t →
      ∃ w, balanced a b H p y z w t ∧ w ∘ j = s := by
  intro E V _ m n k a b H p y j z s t bal
  obtain ⟨w,read,eval⟩ := extend_cyclic j s
  refine ⟨w,?_,read⟩
  intro x
  rw [eval]
  exact bal x

end GroupOptimization.DeltaModularIP.Shared.Surface

/-! # Reusing graph contractions on both sides of the annulus -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Surface

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations WallGraph Traversal PairRepair Transport Angular

variable {E V F I J K M X Y Z : Type} {h m n t k l : ℕ}

private def plain (a b : E → V) : Scenery.Scene E V where
  a := a
  b := b
  graph := Set.univ
  rim := ∅
  extra := 0
  hidden := ⊥
  quiet := fun _ _ _ ↦ rfl
  privateZero := by
    intro z hz
    rw [show z = 0 by simpa using hz]
    exact fun _ _ ↦ rfl
  outside := fun _ _ _ ↦ rfl

theorem representatives :
    ∀ {E V : Type} (a b : E → V) (P : Set E), ∃ g, Identify a b P g := by
  intro E V a b P
  obtain ⟨g,h⟩ := Scenery.collapseExists (plain a b) P
  exact ⟨g,h.constant,h.preserve⟩

end GroupOptimization.DeltaModularIP.Shared.Surface

end

/-! # Preserving annular presentations and their seams under minors -/

namespace GroupOptimization.DeltaModularIP.Shared.Surface

theorem pin :
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open Relations WallGraph Traversal PairRepair Transport Angular in
    ∀ {E V F : Type} [Fintype E] {m n : ℕ} {a b : E → V} {H : Set E}
      {p : Fin (m+1) → V} {y : Fin (n+1) → V} {c d : E → F}
      {q : Fin (m+1) → F} {r : Fin (n+1) → F}, MapData a b H p y c d q r →
      ∀ {P : Set E} {g : V → V}, P ⊆ H → Identify a b P g →
      independent a b P → separate g p y →
        MapData (g ∘ a) (g ∘ b) (H \ P) (g ∘ p) (g ∘ y) c d q r := pinOf pinLaw pinFlat

theorem shrink :
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open Relations WallGraph Traversal PairRepair Transport Angular in
    ∀ {E V F : Type} [Fintype E] {m n : ℕ} {a b : E → V} {H : Set E}
      {p : Fin (m+1) → V} {y : Fin (n+1) → V} {c d : E → F}
      {q : Fin (m+1) → F} {r : Fin (n+1) → F}, MapData a b H p y c d q r →
      ∀ {k : ℕ} (j : Fin (k+1) ↪o Fin (m+1)),
      clear a b H p y j → MapData a b H (p ∘ j) y c d (q ∘ j) r := shrinkOf extend

theorem minorOf (forest : (
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open Relations WallGraph Traversal PairRepair Transport Angular in
    ∀ {E V : Type} [Fintype E] (a b : E → V) (P S : Set E) (g : V → V),
      Identify a b P g → S ⊆ P → independent a b S →
      ∃ A ⊆ P, S ⊆ A ∧ Identify a b A g ∧ independent a b A)) :
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open Relations WallGraph Traversal PairRepair Transport Angular in
    ∀ {E V : Type} [Fintype E] {m n : ℕ} {a b : E → V} {H : Set E}
      {p : Fin (m+1) → V} {y : Fin (n+1) → V} {C : Set (Set E)}, Band a b H p y C →
      ∀ {K P S : Set E} {g : V → V}, K ⊆ H → P ⊆ H → Disjoint K P →
      Identify a b P g → separate g p y → S ⊆ P → independent a b S →
      (∀ A ∈ C, A ∩ H ⊆ K ∪ S) →
      Band (g ∘ a) (g ∘ b) K (g ∘ p) (g ∘ y) C := by
  rintro E V _ m n a b H p y C ⟨F,inst,c,d,q,r,data,seams⟩ K P S g
    keep sub dis idn sep base ind support
  obtain ⟨A,ap,sa,ident,free⟩ := forest a b P S g idn base ind
  have part : K ∪ A ⊆ H := Set.union_subset keep (ap.trans sub)
  obtain ⟨f,faces⟩ := representatives c d (H \ (K ∪ A))
  have reduced := delete data part faces
  have pinned := pin reduced Set.subset_union_right ident free sep
  have eq : (K ∪ A) \ A = K := by
    apply Set.Subset.antisymm
    · exact fun _ h ↦ h.1.resolve_right h.2
    exact fun _ h ↦ ⟨Or.inl h,fun ha ↦ Set.disjoint_left.mp dis h (ap ha)⟩
  rw [eq] at pinned
  refine ⟨F,inst,f ∘ c,f ∘ d,f ∘ q,f ∘ r,pinned,?_⟩
  intro L hl
  have retain : L ∩ H ⊆ K ∪ A := (support L hl).trans
    (Set.union_subset_union Set.Subset.rfl sa)
  obtain ⟨w,left,right,edge⟩ := seamDelete part faces (seams L hl) retain
  exact ⟨w,left,right,fun e he ↦ edge e (Or.inl he)⟩

theorem discard :
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open Relations WallGraph Traversal PairRepair Transport Angular in
    ∀ {E V : Type} [Fintype E] {m n : ℕ} {a b : E → V} {H : Set E}
      {p : Fin (m+1) → V} {y : Fin (n+1) → V} {C : Set (Set E)}, Band a b H p y C →
      ∀ {k : ℕ} (j : Fin (k+1) ↪o Fin (m+1)), clear a b H p y j →
        Band a b H (p ∘ j) y C := by
  rintro E V _ m n a b H p y C ⟨F,inst,c,d,q,r,data,seams⟩ k j iso
  refine ⟨F,inst,c,d,q ∘ j,r,shrink data j iso,?_⟩
  intro L hl
  obtain ⟨w,left,right,edge⟩ := seams L hl
  exact ⟨w,funext fun i ↦ congrFun left (j i),right,edge⟩

end GroupOptimization.DeltaModularIP.Shared.Surface

/-! # Extending an independent set of contractions and changing unused edges -/

namespace GroupOptimization.DeltaModularIP.Shared.Surface

open Relations PairRepair

theorem forest :
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open WallGraph Traversal Transport Angular in
    ∀ {E V : Type} [Fintype E] (a b : E → V) (P S : Set E) (g : V → V),
      Identify a b P g → S ⊆ P → independent a b S →
      ∃ A ⊆ P, S ⊆ A ∧ Identify a b A g ∧ independent a b A := by
  intro E V _ a b P S g idn sub free
  let U := LinearMap.range (word a b P)
  have val (x : Bits V) (e : E) (he : e ∈ P) :
      word a b P x e = Clique.cuts a b x e := Set.indicator_of_mem he _
  have surj : onto U S := by
    intro z
    obtain ⟨x,hx⟩ := free z
    exact ⟨_,⟨x,rfl⟩,fun e he ↦ (val x e (sub he)).trans (hx e he)⟩
  have detect : sees U (S ∪ P) := by
    rintro _ ⟨x,rfl⟩ zero
    funext e
    by_cases he : e ∈ P
    · exact zero e (.inr he)
    exact Set.indicator_of_notMem he (Clique.cuts a b x)
  obtain ⟨C,hC,_,see,full⟩ := thinList U S P surj detect
  have inside := Set.union_subset sub hC
  refine ⟨S ∪ C,inside,Set.subset_union_left,⟨fun e he ↦ idn.pin e (inside he),?_⟩,?_⟩
  · intro x flat
    have zero : word a b P x = 0 := by
      apply see _ ⟨x,rfl⟩
      intro e he
      rw [val x e (inside he)]
      change x (a e) + x (b e) = 0
      rw [flat e he,CharTwo.add_self_eq_zero]
    apply idn.preserve x
    intro e he
    have eq : x (a e) + x (b e) = 0 := (val x e he).symm.trans (congrFun zero e)
    exact add_right_cancel (eq.trans (CharTwo.add_self_eq_zero (x (b e))).symm)
  intro z
  obtain ⟨_,⟨x,rfl⟩,hx⟩ := full z
  exact ⟨x,fun e he ↦ (val x e (inside he)).symm.trans (hx e he)⟩

theorem change :
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open WallGraph Traversal Transport Angular in
    ∀ {E V : Type} [Fintype E] {m n : ℕ} {a b a' b' : E → V} {H : Set E}
      {p : Fin (m+1) → V} {y : Fin (n+1) → V} {C : Set (Set E)},
      Band a b H p y C → (∀ e ∈ H, a e = a' e ∧ b e = b' e) →
      Band a' b' H p y C := by
  rintro E V _ m n a b a' b' H p y C ⟨F,fin,c,d,q,r,data,seams⟩ agree
  have same (x : Bits V) : word a' b' H x = word a b H x := by
    funext e
    change H.indicator (Clique.cuts a' b' x) e = H.indicator (Clique.cuts a b x) e
    by_cases he : e ∈ H
    · rw [Set.indicator_of_mem he,Set.indicator_of_mem he]
      change x (a' e) + x (b' e) = x (a e) + x (b e)
      rw [(agree e he).1,(agree e he).2]
    simp [he]
  refine ⟨F,fin,c,d,q,r,⟨?_,?_⟩,seams⟩
  · intro z s t
    rw [← data.law]
    simp only [balanced,same]
  intro x f flat
  have hit (e : E) (he : e ∈ H) :
      Angular.incident a b x e ↔ Angular.incident a' b' x e := by
    rw [Angular.incident,Angular.incident,(agree e he).1,(agree e he).2]
  obtain ⟨z,edges,roots⟩ := data.localFaces x f
    (fun e he hx ↦ flat e he ((hit e he).mp hx))
  exact ⟨z,fun e he hx ↦ edges e he ((hit e he).mpr hx),roots⟩

end GroupOptimization.DeltaModularIP.Shared.Surface

/-! # Orthogonality on the selected physical labels and both boundary cycles -/

namespace GroupOptimization.DeltaModularIP.Shared.Surface

open Relations Binary WallGraph PairRepair Transport Angular
open scoped Classical

variable {E V F I J : Type} {m n : ℕ}

private def pack (H : Set E) (z : Bits E) (s : Bits I) (t : Bits J) :
    Bits (↥H ⊕ (I ⊕ J)) := Sum.elim (z ∘ Subtype.val) (Sum.elim s t)

private theorem unpack (H : Set E) (w : Bits (↥H ⊕ (I ⊕ J))) :
    ∃ z s t, pack H z s t = w := by
  refine ⟨Function.extend (Subtype.val : H → E) (w ∘ Sum.inl) 0,
    fun i ↦ w (.inr (.inl i)),fun j ↦ w (.inr (.inr j)),?_⟩
  funext e
  rcases e with e | (i | j)
  · exact Subtype.val_injective.extend_apply (w ∘ Sum.inl) 0 e
  · rfl
  rfl

private theorem test_balance [Fintype E] (a b : E → V) (H : Set E)
    (p : Fin (m+1) → V) (y : Fin (n+1) → V) (z : Bits E)
    (s : Bits (Fin (m+1))) (t : Bits (Fin (n+1))) :
    balanced a b H p y z s t ↔ pack H z s t ∈ dual
      (graph (starts (Terrace.sub a H) (Sum.elim p y))
        (ends (Terrace.sub b H) (Sum.elim p y) (after m) (after n))) := by
  have phys (x : Bits V) :
      Clique.cuts (Terrace.sub a H) (Terrace.sub b H) x ⬝ᵥ (z ∘ Subtype.val) =
        word a b H x ⬝ᵥ z := by
    change _ = H.indicator (Clique.cuts a b x) ⬝ᵥ z
    rw [dotProduct,dotProduct]
    refine Fintype.sum_of_injective Subtype.val Subtype.val_injective _ _ ?_ ?_
    · intro e out
      rw [Set.indicator_of_notMem (show e ∉ H from fun he ↦ out ⟨⟨e,he⟩,rfl⟩),zero_mul]
    intro e
    rw [Set.indicator_of_mem e.property]
    rfl
  have eval (x : Bits V) :
      Clique.cuts (starts (Terrace.sub a H) (Sum.elim p y))
        (ends (Terrace.sub b H) (Sum.elim p y) (after m) (after n)) x ⬝ᵥ pack H z s t =
      word a b H x ⬝ᵥ z + (cyclic m (x ∘ p) ⬝ᵥ s + cyclic n (x ∘ y) ⬝ᵥ t) := by
    rw [← phys x,dotProduct,Fintype.sum_sum_type,Fintype.sum_sum_type]
    rfl
  rw [mem_dual]
  constructor
  · rintro h _ ⟨x,rfl⟩
    exact (eval x).trans (h x)
  intro h x
  exact (eval x).symm.trans (h _ ⟨x,rfl⟩)

private theorem test_read (c d : E → F) (H : Set E) (q : I → F) (r : J → F)
    (z : Bits E) (s : Bits I) (t : Bits J) :
    reads c d H q r z s t ↔ pack H z s t ∈
      graph (faces (Terrace.sub c H) (Sum.elim q r)) (caps I J (Terrace.sub d H)) := by
  constructor
  · rintro ⟨f,u,v,hz,hs,ht⟩
    refine ⟨Sum.elim f (fun b ↦ if b then v else u),?_⟩
    funext e
    rcases e with e | (i | j)
    · exact hz e.val e.property
    · exact hs i
    exact ht j
  rintro ⟨g,eq⟩
  exact ⟨g ∘ Sum.inl,g (.inr false),g (.inr true),fun e he ↦ congrFun eq (.inl ⟨e,he⟩),
    fun i ↦ congrFun eq (.inr (.inl i)),fun j ↦ congrFun eq (.inr (.inr j))⟩

theorem atlasTest :
    open Finset Matrix Module Function Cap Saturation in
    open Traversal in
    ∀ {E V F : Type} [Fintype E] [Fintype V] [Fintype F] {m n : ℕ} (a b : E → V)
      (H : Set E) (p : Fin (m+1) → V) (y : Fin (n+1) → V) (c d : E → F)
      (q : Fin (m+1) → F) (r : Fin (n+1) → F),
      MapData a b H p y c d q r ↔
      Atlas (Terrace.sub a H) (Terrace.sub b H) p y (Terrace.sub c H) (Terrace.sub d H) q r := by
  intro E V F _ _ _ m n a b H p y c d q r
  constructor
  · intro data
    constructor
    · apply (sphereDual _ _ _ _).mpr
      rw [← dual_dual (graph _ _)]
      apply congrArg dual
      ext w
      obtain ⟨z,s,t,rfl⟩ := unpack H w
      rw [← test_balance,← test_read]
      exact data.law z s t
    intro x f same
    obtain ⟨z,edges,marks⟩ := data.localFaces x f (fun e he ↦ same ⟨e,he⟩)
    exact ⟨z,fun e ↦ edges e.val e.property,marks⟩
  intro atlas
  constructor
  · intro z s t
    rw [test_balance,test_read,(sphereDual _ _ _ _).mp atlas.sphere,dual_dual]
  intro x f same
  obtain ⟨z,edges,marks⟩ := atlas.fan x f (fun e ↦ same e.val e.property)
  exact ⟨z,fun e he ↦ edges ⟨e,he⟩,marks⟩

end GroupOptimization.DeltaModularIP.Shared.Surface

/-! # Transporting an annulus along trimmed separator arms -/

namespace GroupOptimization.DeltaModularIP.Shared.Surface

open WallGraph Function
open scoped Classical

theorem landOf (pull : (
    open Finset Matrix Module Binary Cap Saturation in
    open Relations Traversal PairRepair Transport Angular in
    ∀ {E V : Type} {m : ℕ} {a b : E → V} {H : Set E} {p : Fin (m+1) → V}
      {D K : Set V} {L : K → Set V} {u : K → Fin (m+1)},
      Trimmed p D K L u → (∀ i, Tied a b H (L i)) →
      ∃ g, Identify a b (roots L a b H) g ∧ (∀ x ∉ D, g x = x) ∧
        (∀ i, ∀ x ∈ L i, g x = i.val) ∧ (∀ x, (∀ i, x ∉ L i) → g x = x))) (minor : (
    open Finset Matrix Module Binary Cap Saturation in
    open Relations Traversal PairRepair Transport Angular in
    ∀ {E V : Type} [Fintype E] {m n : ℕ} {a b : E → V} {H : Set E}
      {p : Fin (m+1) → V} {y : Fin (n+1) → V} {C : Set (Set E)}, Band a b H p y C →
      ∀ {K P S : Set E} {g : V → V}, K ⊆ H → P ⊆ H → Disjoint K P →
      Identify a b P g → separate g p y → S ⊆ P → independent a b S →
      (∀ A ∈ C, A ∩ H ⊆ K ∪ S) →
      Band (g ∘ a) (g ∘ b) K (g ∘ p) (g ∘ y) C)) :
    open Finset Matrix Module Binary Cap Saturation in
    open Relations Traversal PairRepair Transport Angular in
    ∀ {E V : Type} {m l : ℕ} {a b : E → V} {H : Set E}
      {p : Fin (m+1) → V} {D K : Set V} {L : K → Set V} {u : K → Fin (m+1)},
      Injective p → Set.range p ⊆ D ∪ K → Disjoint D K → Trimmed p D K L u →
      (∀ i, Tied a b H (L i)) → ∀ (e : Fin (l+1) ≃ K), StrictMono (u ∘ e) →
      Landing a b H p D K (Subtype.val ∘ e) := by
  intro E V m l a b H p D K L u inj side dis trim tied e mono
  obtain ⟨g,idn,fixed,move,away⟩ := pull trim tied
  let j : Fin (l+1) ↪o Fin (m+1) := OrderEmbedding.ofStrictMono (u ∘ e) mono
  have chosen (i) : g (p (j i)) = (e i).val := move (e i) _ (trim.contact _)
  have unused (i) (hi : i ∉ Set.range j) : g (p i) = p i ∧ p i ∈ D := by
    have miss (k) : p i ∉ L k := by
      intro hit
      obtain ⟨a,rfl⟩ := e.surjective k
      exact hi ⟨a,trim.only _ _ hit⟩
    refine ⟨away _ miss,(side (Set.mem_range_self i)).resolve_right ?_⟩
    exact fun hk ↦ miss ⟨p i,hk⟩ (trim.ends _)
  refine ⟨?_,Subtype.val_injective.comp e.injective,?_⟩
  · ext x
    constructor
    · rintro ⟨i,rfl⟩
      exact (e i).property
    intro hx
    obtain ⟨i,eq⟩ := e.surjective ⟨x,hx⟩
    exact ⟨i,congrArg Subtype.val eq⟩
  intro _ n y X Z C hx hz out far band seams
  have stay (v) (hv : v ∈ Set.range y) : g v = v :=
    fixed _ fun h ↦ Set.disjoint_left.mp far hv (.inl h)
  let recover (v : V) := if h : v ∈ K then p (u ⟨v,h⟩) else v
  have inv (v) (hv : v ∈ Set.range p ∪ Set.range y) : recover (g v) = v := by
    rcases hv with ⟨i,rfl⟩ | h
    · by_cases kept : i ∈ Set.range j
      · obtain ⟨a,rfl⟩ := kept
        rw [chosen]
        exact dite_eq_left (e a).property
      obtain ⟨eq,hd⟩ := unused i kept
      rw [eq]
      exact dite_eq_right (Set.disjoint_left.mp dis hd)
    rw [stay v h]
    exact dite_eq_right (fun k ↦ Set.disjoint_left.mp far h (.inr k))
  have sep : separate g p y := by
    intro v hv w hw eq
    exact (inv v hv).symm.trans ((congrArg recover eq).trans (inv w hw))
  have outside (z) (h : z ∈ Z) : a z ∉ D ∧ b z ∉ D :=
    ⟨Set.disjoint_left.mp out (.inl ⟨z,h,rfl⟩),Set.disjoint_left.mp out (.inr ⟨z,h,rfl⟩)⟩
  have free : Disjoint Z (roots L a b H) := by
    apply Set.disjoint_left.mpr
    rintro z h ⟨_,ne,k,ha,hb⟩
    exact ne (((trim.small k ha).resolve_right (outside z h).1).trans
      ((trim.small k hb).resolve_right (outside z h).2).symm)
  have sub : roots L a b H ⊆ X := fun _ h ↦ hx h.1
  have moved := minor band hz sub free idn sep (Set.empty_subset _)
    (fun _ ↦ ⟨0,fun _ h ↦ h.elim⟩)
    (fun A h ↦ (seams A h).trans Set.subset_union_left)
  rw [show g ∘ y = y from funext fun i ↦ stay _ (Set.mem_range_self i)] at moved
  have reduced : Band a b Z (g ∘ p) y C := change moved fun z h ↦
    ⟨fixed _ (outside z h).1,fixed _ (outside z h).2⟩
  rw [← show (g ∘ p) ∘ j = Subtype.val ∘ e from funext chosen]
  apply discard reduced j
  constructor
  · intro i k eq
    exact inj (sep (.inl (Set.mem_range_self i)) (.inl (Set.mem_range_self k)) eq)
  intro i hi
  have hd : g (p i) ∈ D := (unused i hi).1.symm ▸ (unused i hi).2
  rintro (hit | hit)
  · exact Set.disjoint_left.mp out hit hd
  exact Set.disjoint_left.mp far hit (.inl hd)

end GroupOptimization.DeltaModularIP.Shared.Surface

/-! # Contracting trimmed arms to their barrier contacts -/

namespace GroupOptimization.DeltaModularIP.Shared.Surface

open Relations
open scoped Classical

theorem pull :
    open Finset Matrix Module Binary Function Cap Saturation in
    open WallGraph Traversal PairRepair Transport Angular in
    ∀ {E V : Type} {m : ℕ} {a b : E → V} {H : Set E} {p : Fin (m+1) → V}
      {D K : Set V} {L : K → Set V} {u : K → Fin (m+1)},
      Trimmed p D K L u → (∀ i, Tied a b H (L i)) →
      ∃ g, Identify a b (roots L a b H) g ∧ (∀ x ∉ D, g x = x) ∧
        (∀ i, ∀ x ∈ L i, g x = i.val) ∧ (∀ x, (∀ i, x ∉ L i) → g x = x) := by
  intro E V m a b H p D K L u trim tied
  let g (x : V) := if h : ∃ i, x ∈ L i then h.choose.val else x
  have onArm (i) (x) (hx : x ∈ L i) : g x = i.val := by
    have h : ∃ j, x ∈ L j := ⟨i,hx⟩
    have eq : h.choose = i := by
      by_contra ne
      exact Set.disjoint_left.mp (trim.dis ne) h.choose_spec hx
    simp only [g,dite_eq_left h,eq]
  have outside (x) (hx : ∀ i, x ∉ L i) : g x = x := by
    simp [g,hx]
  refine ⟨g,⟨?_,?_⟩,?_,onArm,outside⟩
  · rintro e ⟨_,_,i,ha,hb⟩
    exact (onArm i _ ha).trans (onArm i _ hb).symm
  · intro w flat
    funext x
    change w (g x) = w x
    by_cases h : ∃ i, x ∈ L i
    · obtain ⟨i,hi⟩ := h
      rw [onArm i x hi]
      refine tied i w ?_ _ (trim.ends i) x hi
      rintro v hv z hz ⟨e,he,edge⟩
      by_cases same : a e = b e
      · rcases edge with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
        · exact congrArg w same
        exact congrArg w same.symm
      rcases edge with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · exact flat e ⟨he,same,i,hv,hz⟩
      exact (flat e ⟨he,same,i,hz,hv⟩).symm
    rw [outside x (not_exists.mp h)]
  intro x hx
  by_cases h : ∃ i, x ∈ L i
  · obtain ⟨i,hi⟩ := h
    have eq := (Set.mem_insert_iff.mp (trim.small i hi)).resolve_right hx
    exact (onArm i _ hi).trans eq.symm
  exact outside x (not_exists.mp h)

end GroupOptimization.DeltaModularIP.Shared.Surface

/-! # Using the transferred boundary and the separating cuts -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Surface

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations WallGraph Traversal PairRepair Transport Angular

variable {E V F I J K M X Y Z : Type} {h m n t k l : ℕ}

theorem transfer :
    open Terrace Journey in
    ∀ {E V : Type} [Fintype E] [Fintype V] {m n : ℕ} {a b : E → V} {H : Set E}
      {p : Fin (m+1) → V} {y : Fin (n+1) → V} {C : Set (Set E)}, Band a b H p y C →
      Annulus (sub a H) (sub b H) (Sum.elim p y) := by
  rintro E V _ _ m n a b H p y C ⟨F,_,c,d,q,r,data,_⟩
  exact ⟨F,inferInstance,Terrace.sub c H,Terrace.sub d H,Sum.elim q r,
    ((atlasTest a b H p y c d q r).mp data).sphere⟩

theorem disk :
    open Terrace Journey in
    ∀ {E V : Type} [Fintype E] [Fintype V] {m n : ℕ} {a b : E → V} {H : Set E}
      {p : Fin (m+1) → V} {y : Fin (n+1) → V} {C : Set (Set E)}, Band a b H p y C →
      ∀ {t k : ℕ} (R : Fin k → Set V), Nest (sub a H) (sub b H) p (Set.range y) R →
      (∀ i, ∃ S ∈ C, vertices a b (S ∩ H) ⊆ R i) →
      Paths (sub a H) (sub b H) p (Set.range y) →
      (m+3)*(t+2) ≤ k → Cylinder.linkedDisk (sub a H) (sub b H) p t := by
  rintro E V _ _ m n a b H p y C ⟨F,_,c,d,q,r,data,seams⟩ t k R nest support paths room
  have chart := (atlasTest a b H p y c d q r).mp data
  refine Angular.disk chart R nest ?_ paths room
  intro i
  obtain ⟨S,mem,sub⟩ := support i
  obtain ⟨f,first,last,quiet⟩ := seams S mem
  refine ⟨f,first,last,?_⟩
  intro e he
  have hit : e.val ∈ S := by
    by_contra miss
    apply he
    change f (c e.val) + f (d e.val) = 0
    rw [quiet _ e.property miss,CharTwo.add_self_eq_zero]
  exact ⟨sub (.inl ⟨e.val,⟨hit,e.property⟩,rfl⟩),sub (.inr ⟨e.val,⟨hit,e.property⟩,rfl⟩)⟩

end GroupOptimization.DeltaModularIP.Shared.Surface

end

/-! # An ordered boundary on the separator itself -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Surface

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

theorem minor :
    open Relations WallGraph Traversal PairRepair Transport Angular in
    ∀ {E V : Type} [Fintype E] {m n : ℕ} {a b : E → V} {H : Set E}
      {p : Fin (m+1) → V} {y : Fin (n+1) → V} {C : Set (Set E)}, Band a b H p y C →
      ∀ {K P S : Set E} {g : V → V}, K ⊆ H → P ⊆ H → Disjoint K P →
      Identify a b P g → separate g p y → S ⊆ P → independent a b S →
      (∀ A ∈ C, A ∩ H ⊆ K ∪ S) →
      Band (g ∘ a) (g ∘ b) K (g ∘ p) (g ∘ y) C := minorOf forest

theorem land :
    open Relations WallGraph Traversal PairRepair Transport Angular in
    ∀ {E V : Type} {m l : ℕ} {a b : E → V} {H : Set E}
      {p : Fin (m+1) → V} {D K : Set V} {L : K → Set V} {u : K → Fin (m+1)},
      Injective p → Set.range p ⊆ D ∪ K → Disjoint D K → Trimmed p D K L u →
      (∀ i, Tied a b H (L i)) → ∀ (e : Fin (l+1) ≃ K), StrictMono (u ∘ e) →
      Landing a b H p D K (Subtype.val ∘ e) := landOf pull minor

theorem arrive :
    open Relations WallGraph Traversal PairRepair Transport Angular in
    ∀ {E V : Type} [Fintype V] {m l : ℕ} {a b : E → V} {H : Set E}
      {p : Fin (m+1) → V} {D K : Set V} {L : K → Set V},
      Injective p → Set.range p ⊆ D ∪ K → Disjoint D K → K.ncard = l+1 →
      arms a b H p D K L →
      ∃ q : Fin (l+1) → V, Landing a b H p D K q := by
  intro E V _ m l a b H p D K L inj sub dis size fan
  obtain ⟨T,u,cut,inside⟩ := trim inj fan
  obtain ⟨e,order⟩ := enumerate cut size
  exact ⟨_,land inj sub dis cut (fun i ↦ (inside i).2) e order⟩

end GroupOptimization.DeltaModularIP.Shared.Surface

end
