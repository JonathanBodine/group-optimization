import GroupOptimization.DeltaModularIP.Shared.Wing.Groups
import GroupOptimization.Digraph.Menger
import GroupOptimization.Elementary.Ramsey
import GroupOptimization.Matroid.SeymourDecomp
import GroupOptimization.Matroid.TutteGraphic

/-! # Triangles in a center and cuts through the original labels -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Mark

open Finset Matrix Module Binary Function Block Wing
open scoped Classical

variable {ι C : Type}

def votes (e : Fin 3 → ι) (S : Set ι) : Prop :=
  (e 0 ∈ S ∧ e 1 ∈ S) ∨ (e 0 ∈ S ∧ e 2 ∈ S) ∨ (e 1 ∈ S ∧ e 2 ∈ S)

def side (e : C → Fin 3 → ι) (M : Finset C) (S : Set ι) :=
  M.filter fun c ↦ votes (e c) S

def Separated (e : C → Fin 3 → ι) (M : Finset C) : Prop :=
  ∀ c ∈ M, ∀ d ∈ M, c ≠ d → ∀ i j, e c i ≠ e d j

def SumLaw (B : Submodule (ZMod 2) (ι → ZMod 2)) (e : Fin 3 → ι) : Prop :=
  ∀ x ∈ B, x (e 2) = x (e 0) + x (e 1)

def Clean (e : C → Fin 3 → ι) (M : Finset C) (S : Set ι) : Prop :=
  ∀ c ∈ M, ∀ i, e c i ∈ S ↔ votes (e c) S

def Links (B : Submodule (ZMod 2) (ι → ZMod 2)) (e : C → Fin 3 → ι)
    (M : Finset C) (u : ℕ) : Prop :=
  ∀ S, 2 * min (side e M S).card (side e M Sᶜ).card ≤ cutOrder B S + u

def ReadsAll (B : Submodule (ZMod 2) (ι → ZMod 2)) (D : Set ι) (e : Fin 3 → ι) : Prop :=
  (∀ i, e i ∈ D) ∧ Triangle B e ∧
    ∀ x ∈ B, (∀ i, x (e i) = 0) → ∀ j ∈ D, x j = 0

end GroupOptimization.DeltaModularIP.Shared.Mark

end

/-! # Replacing a free three-edge star by pairwise differences -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Mark

open Finset Matrix Module Binary Function Block Wing
open scoped Classical

variable {ι : Type}

def differences : (Fin 3 → ZMod 2) →ₗ[ZMod 2] (Fin 3 → ZMod 2) where
  toFun x := ![x 0 + x 1, x 0 + x 2, x 1 + x 2]
  map_add' x y := by ext i; fin_cases i <;> simp <;> abel
  map_smul' a x := by ext i; fin_cases i <;> simp [mul_add]

def deltaMap (ι : Type) :
    (ι ⊕ Fin 3 → ZMod 2) →ₗ[ZMod 2] (ι ⊕ Fin 3 → ZMod 2) where
  toFun x := Sum.elim (x ∘ Sum.inl) (differences (x ∘ Sum.inr))
  map_add' x y := by
    ext i
    cases i with
    | inl i => rfl
    | inr i => exact congrFun (map_add differences (x ∘ Sum.inr) (y ∘ Sum.inr)) i
  map_smul' a x := by
    ext i
    cases i with
    | inl i => rfl
    | inr i => exact congrFun (map_smul differences a (x ∘ Sum.inr)) i

end GroupOptimization.DeltaModularIP.Shared.Mark

end

/-! # Separate exterior copies or stars for linked triangles -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Mark

open Finset Matrix Module Binary Function Block Wing
open scoped Classical

variable {ι C : Type} {n : ℕ}

abbrev Panel (n : ℕ) := Fin n × (Fin 3 ⊕ Fin 3)

def decode (star : Bool) : (Fin 3 → ZMod 2) →ₗ[ZMod 2] (Fin 3 → ZMod 2) :=
  if star then differences else LinearMap.id

/-- At a copy group the exterior is an ordered triangle. At a star
group its pairwise differences give that triangle. -/
def shape (b : Fin n → Bool) : Submodule (ZMod 2) (Panel n → ZMod 2) where
  carrier := {x | ∀ i : Fin n,
    x (i,.inl 2) = x (i,.inl 0) + x (i,.inl 1) ∧
    ∀ j, x (i,.inl j) = decode (b i) (fun k ↦ x (i,.inr k)) j}
  zero_mem' := by
    intro i
    exact ⟨(zero_add _).symm,fun j ↦ congrFun (map_zero (decode (b i))).symm j⟩
  add_mem' := by
    intro x y hx hy i
    constructor
    · simp only [Pi.add_apply,(hx i).1,(hy i).1]
      abel
    intro j
    exact (congrArg₂ (· + ·) ((hx i).2 j) ((hy i).2 j)).trans
      (congrFun (map_add (decode (b i)) (fun k ↦ x (i,.inr k)) (fun k ↦ y (i,.inr k))).symm j)
  smul_mem' := by
    intro a x hx i
    constructor
    · simp only [Pi.smul_apply,(hx i).1,smul_add]
    intro j
    exact (congrArg (a • ·) ((hx i).2 j)).trans
      (congrFun (map_smul (decode (b i)) a (fun k ↦ x (i,.inr k))).symm j)

def labels (r f : Fin n → Fin 3 → ι) : Panel n → ι :=
  fun z ↦ Sum.elim (r z.1) (f z.1) z.2

def panel (V : Submodule (ZMod 2) (ι → ZMod 2)) (H : Set ι) (r f : Fin n → Fin 3 → ι) :=
  Replication.copies (center V H) (labels r f)

def Exhibits (V : Submodule (ZMod 2) (ι → ZMod 2)) (e : C → Fin 3 → ι)
    (L : Finset C) (n : ℕ) : Prop :=
  ∃ (τ : Fin n → C) (f : Fin n → Fin 3 → ι) (H : Set ι) (b : Fin n → Bool),
    Injective τ ∧ (∀ i, τ i ∈ L) ∧ Injective (labels (e ∘ τ) f) ∧
    (∀ x, labels (e ∘ τ) f x ∉ H) ∧ panel V H (e ∘ τ) f = shape b

/-- The regular specialization of the retained-triangle theorem,
followed by the graph result for independent exteriors. -/
def Exteriors : Prop :=
  ∀ n : ℕ, 1 ≤ n → ∃ l : ℕ, ∀ {ι C : Type} [Fintype ι]
    (R : Submodule (ZMod 2) (ι → ZMod 2)) (e : C → Fin 3 → ι) (L : Finset C),
    Regular R → L.card = l → Separated e L → (∀ c ∈ L, Injective (e c)) →
    (∀ c ∈ L, SumLaw R (e c)) → Links R e L 0 →
      ∃ V, distance R V ≤ 12 ∧ Exhibits V e L n

end GroupOptimization.DeltaModularIP.Shared.Mark

end

/-! # Minors that retain the specified labelled triples -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Mark

open Finset Matrix Module Binary Function Block Wing
open scoped Classical

variable {ι κ C : Type}

def Tagged (B : Submodule (ZMod 2) (ι → ZMod 2)) (e : C → Fin 3 → ι)
    (V : Submodule (ZMod 2) (κ → ZMod 2)) (r : C → Fin 3 → κ) : Prop :=
  ∃ (f : κ → ι) (H : Set ι), Injective f ∧ (∀ i, f i ∉ H) ∧
    (∀ c j, f (r c j) = e c j) ∧ V = Replication.copies (center B H) f

variable [Fintype C]

structure Frame (B : Submodule (ZMod 2) (ι → ZMod 2)) (e : C → Fin 3 → ι) : Prop where
  many : 6 ≤ Fintype.card C
  separate : Separated e univ
  inj : ∀ c, Injective (e c)
  sums : ∀ c, SumLaw B (e c)
  links : Links B e univ 0

structure Smallest [Fintype ι] (B : Submodule (ZMod 2) (ι → ZMod 2)) (e : C → Fin 3 → ι)
    : Prop extends Frame B e where
  least : ∀ {κ : Type} [Fintype κ] (V : Submodule (ZMod 2) (κ → ZMod 2))
    (r : C → Fin 3 → κ), Tagged B e V r → Links V r univ 0 → Fintype.card ι ≤ Fintype.card κ

end GroupOptimization.DeltaModularIP.Shared.Mark

end

/-! # Preserving the order of a boundary under a partial contraction -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Mark

open Finset Matrix Module Binary Function Block Wing
open scoped Classical

variable {ι : Type}

/-- Rank of a set of columns in the given labelled space. -/
def rk (B : Submodule (ZMod 2) (ι → ZMod 2)) (S : Set ι) :=
  finrank (ZMod 2) (project B S)

/-- Keep Q on a shore X. The other shore remains untouched.
The pins H may be any subset of the discarded labels. -/
def Holds (B : Submodule (ZMod 2) (ι → ZMod 2)) (X Q H : Set ι) (k : ℕ) : Prop :=
  k + rk B H + rk B ((Q ∪ Xᶜ) ∪ H) ≤ rk B (Q ∪ H) + rk B (Xᶜ ∪ H)

end GroupOptimization.DeltaModularIP.Shared.Mark

end

/-! # Binary representations of internally four-connected regular spaces -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Mark

open Finset Matrix Module Binary Function Block Wing
open scoped Classical

variable {ι V : Type}

/-- Each edge keeps its original label. Distinct labels are allowed
to have the same ends unless simplicity has been proved. -/
structure Ends (ι V : Type) where
  tail : ι → V
  head : ι → V

def Ends.diff (G : Ends ι V) : (V → ZMod 2) →ₗ[ZMod 2] (ι → ZMod 2) where
  toFun v e := v (G.head e) - v (G.tail e)
  map_add' x y := by ext i; simp; abel
  map_smul' a x := by ext i; simp [mul_sub]

def tension (G : Ends ι V) := LinearMap.range G.diff

end GroupOptimization.DeltaModularIP.Shared.Mark

end

/-! # Endpoints of a marked triple in the graphic and cographic cases -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Mark

open Finset Matrix Module Binary Function Block Wing
open scoped Classical

variable {ι V : Type}

/-- An edge joins a and b in either orientation. -/
def Meets (G : Ends ι V) (i : ι) (a b : V) : Prop :=
  (G.tail i = a ∧ G.head i = b) ∨ (G.tail i = b ∧ G.head i = a)

def Incident (G : Ends ι V) (i : ι) (a : V) : Prop :=
  G.tail i = a ∨ G.head i = a

def IsStar (G : Ends ι V) (e : Fin 3 → ι) (u : V) (a : Fin 3 → V) : Prop :=
  Injective a ∧ (∀ i, a i ≠ u) ∧ (∀ i, Meets G (e i) u (a i)) ∧
    ∀ j, Incident G j u → j ∈ Set.range e

def IsCycle (G : Ends ι V) (e : Fin 3 → ι) (a : Fin 3 → V) : Prop :=
  Injective a ∧ Meets G (e 0) (a 0) (a 1) ∧ Meets G (e 1) (a 0) (a 2) ∧
    Meets G (e 2) (a 1) (a 2)

end GroupOptimization.DeltaModularIP.Shared.Mark

end

/-! # Deleting duplicate readings before a regular comparison -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Mark

open Finset Matrix Module Binary Function Block Wing
open scoped Classical

variable {ι C : Type}

/-- The target positions in the projected space must still refer to the
original coordinates. No other position of their wing remains. -/
def Compression (p : ι → C) (M : Finset C) (X : Set ι)
    (e : ↥M → Fin 3 → ι) (r : ↥M → Fin 3 → ↥X) : Prop :=
  (∀ c j, (r c j).val = e c j) ∧
    (∀ i, i ∈ X ↔ p i ∉ M ∨ ∃ c j, i = e c j)

end GroupOptimization.DeltaModularIP.Shared.Mark

end

/-! # Boundary readings adapted to a chosen representative triple -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Mark

open Finset Matrix Module Binary Function Block Wing
open scoped Classical

variable {ι C : Type}

def Adapts (B : Submodule (ZMod 2) (ι → ZMod 2)) (D I : Set ι)
    (e : Fin 3 → ι) (g : Ports ι) : Prop :=
  Boundary B D g ∧ Local D g ∧ ∀ x ∈ center B I, ∀ j, g j x = x (e j)

end GroupOptimization.DeltaModularIP.Shared.Mark

end

/-! # Boundary forms in the chosen representative coordinates

Subtract the unique private word with prescribed slot values and read the
three labels of the remainder. This is a linear operation on arbitrary
inputs. On feasible words the remainder agrees locally with a center word,
so the three readings detect precisely the private section.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Mark

open Binary Block Wing Function
open scoped Classical

namespace Adaptation

variable {ι C : Type} {B : Submodule (ZMod 2) (ι → ZMod 2)} {D I : Set ι}
    {e : Fin 3 → ι} {p : ι → C}

theorem completion (h : Private B D I) :
    ∃ f : (ι → ZMod 2) →ₗ[ZMod 2] (ι → ZMod 2),
      ∀ x, f x ∈ B ∧ support (f x) ⊆ D ∧ ∀ i ∈ D ∩ I, f x i = x i := by
  choose z hz using fun x ↦ (h x).exists
  have off (x) (i : ι) (hi : i ∉ D) : z x i = 0 :=
    by_contra fun live ↦ hi ((hz x).2.1 live)
  refine ⟨{ toFun := z, map_add' := ?_, map_smul' := ?_ },hz⟩
  · intro x y
    refine (h (x+y)).unique (hz _) ⟨B.add_mem (hz x).1 (hz y).1,?_,?_⟩
    · intro i live
      by_contra hi
      exact live (by simp [off x i hi,off y i hi])
    intro i hi
    simp [(hz x).2.2 i hi,(hz y).2.2 i hi]
  intro a x
  refine (h (a • x)).unique (hz _) ⟨B.smul_mem a (hz x).1,?_,?_⟩
  · intro i live
    by_contra hi
    exact live (by simp [off x i hi])
  intro i hi
  simp [(hz x).2.2 i hi]

theorem triangle {g : Ports ι} (tri : Triangle (center B I) e)
    (lift : ∀ x ∈ B, ∃ y ∈ center B I, ∀ j, g j x = y (e j))
    (agree : ∀ x ∈ center B I, ∀ j, g j x = x (e j)) :
    Triangle (B.map (mark D g)) Sum.inr := by
  refine ⟨Sum.inr_injective,fun a b c ↦ ?_⟩
  rw [← tri.2]
  constructor
  · rintro ⟨_,⟨x,hx,rfl⟩,rfl,rfl,rfl⟩
    obtain ⟨y,hy,eq⟩ := lift x hx
    exact ⟨y,hy,(eq 0).symm,(eq 1).symm,(eq 2).symm⟩
  rintro ⟨x,hx,rfl,rfl,rfl⟩
  exact ⟨_,⟨x,hx.1,rfl⟩,agree x hx 0,agree x hx 1,agree x hx 2⟩

theorem build [Fintype C] (hp : Pivots B p I) (hd : Whole p D) (priv : Private B D I)
    (reads : ReadsAll (center B I) D e) : ∃ g, Adapts B D I e g := by
  obtain ⟨f,spec⟩ := completion priv
  let g : Ports ι := fun j ↦ (LinearMap.proj (e j)).comp (LinearMap.id - f)
  have eval (x) (j) : g j x = x (e j) - f x (e j) := rfl
  have agree (x) (hx : x ∈ center B I) (j) : g j x = x (e j) := by
    have zero : f x = 0 := by
      refine (priv x).unique (spec x) ⟨B.zero_mem,by simp,fun i hi ↦ ?_⟩
      exact (congrFun (LinearMap.mem_ker.mp hx.2) ⟨i,hi.2⟩).symm
    rw [eval,zero,Pi.zero_apply,sub_zero]
  have clear (x) (hx : x ∈ B) :
      ∃ y ∈ center B I, ∀ i ∈ D, x i - f x i = y i := by
    have mem : restrictCoords (ZMod 2) D (x - f x) ∈ project (center B I) D := by
      rw [hp.project_center hd]
      exact ⟨mem_project.mpr ⟨_,B.sub_mem hx (spec x).1,rfl⟩,LinearMap.mem_ker.mpr
        (funext fun i ↦ sub_eq_zero.mpr ((spec x).2.2 _ i.property).symm)⟩
    obtain ⟨y,hy,eq⟩ := mem_project.mp mem
    exact ⟨y,hy,fun i hi ↦ (congrFun eq ⟨i,hi⟩).symm⟩
  refine ⟨g,⟨?_,triangle reads.2.1 ?_ agree⟩,?_,agree⟩
  · intro x hx
    constructor
    · intro zero
      obtain ⟨y,hy,eq⟩ := clear x hx
      have vanish := reads.2.2 y hy (fun j ↦ (eq _ (reads.1 j)).symm.trans (zero j))
      refine mem_sectionSpace.mpr ⟨f x,(spec x).1,?_,?_⟩
      · exact funext fun i ↦ show f x i = 0 from
          by_contra fun h ↦ i.property ((spec x).2.1 h)
      exact funext fun i ↦ (sub_eq_zero.mp ((eq i i.property).trans (vanish i i.property))).symm
    intro mem j
    obtain ⟨z,hz,pin,eq⟩ := mem_sectionSpace.mp mem
    have same : f x = z := by
      refine (priv x).unique (spec x) ⟨hz,?_,fun i hi ↦ congrFun eq ⟨i,hi.1⟩⟩
      exact fun i ne ↦ by_contra fun out ↦ ne (congrFun pin ⟨i,out⟩)
    rw [eval,same]
    exact sub_eq_zero.mpr (congrFun eq ⟨_,reads.1 j⟩).symm
  · intro x hx
    obtain ⟨y,hy,eq⟩ := clear x hx
    exact ⟨y,hy,fun j ↦ eq _ (reads.1 j)⟩
  intro x y eq j
  have same : f x = f y := (priv y).unique
    ⟨(spec x).1,(spec x).2.1,fun i hi ↦ ((spec x).2.2 i hi).trans (eq i hi.1)⟩ (spec y)
  rw [eval,eval,same,eq _ (reads.1 j)]

end Adaptation

theorem adapt :
    open Finset Matrix Module in
    ∀ {ι C : Type} [Fintype ι] [Fintype C] (B : Submodule (ZMod 2) (ι → ZMod 2))
      (p : ι → C) (I : Set ι) (c : C) (e : Fin 3 → ι),
      Pivots B p I → ReadsAll (center B I) (fiber p c) e →
        ∃ g, Adapts B (fiber p c) I e g := by
  intro ι C _ _ B p I c e hp reads
  exact Adaptation.build hp (fun _ _ eq hi ↦ eq.symm.trans hi) (hp c) reads

end GroupOptimization.DeltaModularIP.Shared.Mark

/-! # Restoring the target blocks on the original label set -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Mark

open Finset Matrix Module Binary Function Block Wing
open scoped Classical

variable {ι C : Type} {n : ℕ}

def pad (D : Fin n → Set ι) (f : Fin n → Fin 3 → ι) (i : Fin n) : Set ι :=
  D i ∪ Set.range (f i)

structure Layout (D : Fin n → Set ι) (f : Fin n → Fin 3 → ι) : Prop where
  inj : ∀ i, Injective (f i)
  apart : ∀ i, Disjoint (D i) (Set.range (f i))
  separate : ∀ i j, i ≠ j → Disjoint (pad D f i) (pad D f j)

def collect (g : Fin n → Ports ι) (f : Fin n → Fin 3 → ι) :
    (ι → ZMod 2) →ₗ[ZMod 2] (Panel n → ZMod 2) where
  toFun x z := Sum.elim (fun k ↦ g z.1 k x) (fun j ↦ x (f z.1 j)) z.2
  map_add' x y := by
    ext ⟨i,k⟩
    cases k <;> simp
  map_smul' a x := by
    ext ⟨i,k⟩
    cases k <;> simp

def assembly (B : Submodule (ZMod 2) (ι → ZMod 2)) (D : Fin n → Set ι)
    (f : Fin n → Fin 3 → ι) (g : Fin n → Ports ι)
    (T : Submodule (ZMod 2) (Panel n → ZMod 2)) : Submodule (ZMod 2) (ι → ZMod 2) :=
  (LinearMap.ker (restrictCoords (ZMod 2) (⋃ i, pad D f i)ᶜ) ⊓
    ⨅ i, (project B (D i)).comap (restrictCoords (ZMod 2) (D i))) ⊓
      T.comap (collect g f)

end GroupOptimization.DeltaModularIP.Shared.Mark

end

/-! # Reading all target blocks and exteriors together -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Mark

open Finset Matrix Module Binary Function Block Wing
open scoped Classical

variable {ι : Type} {n : ℕ} {B : Submodule (ZMod 2) (ι → ZMod 2)}
    {D : Fin n → Set ι} {f : Fin n → Fin 3 → ι} {g : Fin n → Ports ι}
    {T : Submodule (ZMod 2) (Panel n → ZMod 2)} {x : ι → ZMod 2}

theorem mem_assembly :
    x ∈ assembly B D f g T ↔ (∀ a, a ∉ ⋃ i, pad D f i → x a = 0) ∧
      (∀ i, restrictCoords (ZMod 2) (D i) x ∈ project B (D i)) ∧ collect g f x ∈ T := by
  rw [assembly,Submodule.mem_inf,Submodule.mem_inf,LinearMap.mem_ker,Submodule.mem_iInf,
    Submodule.mem_comap,and_assoc]
  refine and_congr_left' ?_
  exact ⟨fun h a ha ↦ congrFun h ⟨a,ha⟩,fun h ↦ funext fun i ↦ h _ i.property⟩

end GroupOptimization.DeltaModularIP.Shared.Mark

end

/-! # Common linear constraints on an exterior panel cannot increase distance -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Mark

open Finset Matrix Module Binary Function Block Wing
open scoped Classical

variable {E G : Type} [AddCommGroup E] [Module (ZMod 2) E] [FiniteDimensional (ZMod 2) E]
    [AddCommGroup G] [Module (ZMod 2) G] [FiniteDimensional (ZMod 2) G]

/-- All three preimages acquire the same kernel. After subtracting it
we compare the two inputs intersected with the image of f. -/
theorem distance_comap (f : E →ₗ[ZMod 2] G) (T U : Submodule (ZMod 2) G) :
    distance (T.comap f) (U.comap f) ≤ distance T U := by
  have rank (P : Submodule (ZMod 2) G) :
      finrank (ZMod 2) ↥(P ⊓ LinearMap.range f) + finrank (ZMod 2) (LinearMap.ker f) =
        finrank (ZMod 2) (P.comap f) := by
    have le : LinearMap.ker f ≤ P.comap f := fun x hx ↦
      Submodule.mem_comap.mpr ((LinearMap.mem_ker.mp hx).symm ▸ P.zero_mem)
    have eq := finrank_map_add_finrank_inf_ker (P.comap f) f
    rw [Submodule.map_comap_eq,inf_eq_right.mpr le,inf_comm] at eq
    exact eq
  refine le_trans ?_ (distance_inf_le T U (LinearMap.range f))
  rw [distance,distance,← Submodule.comap_inf,← rank,← rank,← rank,
    show (T ⊓ LinearMap.range f) ⊓ (U ⊓ LinearMap.range f) =
      (T ⊓ U) ⊓ LinearMap.range f by rw [inf_inf_inf_comm,inf_idem]]
  omega

theorem assemblyCost :
    ∀ {ι : Type} [Fintype ι] {n : ℕ} (B : Submodule (ZMod 2) (ι → ZMod 2))
      (D : Fin n → Set ι) (f : Fin n → Fin 3 → ι) (g : Fin n → Ports ι)
      (T U : Submodule (ZMod 2) (Panel n → ZMod 2)),
      distance (assembly B D f g T) (assembly B D f g U) ≤ distance T U := by
  intro ι _ n B D f g T U
  unfold assembly
  rw [inf_comm _ (T.comap _),inf_comm _ (U.comap _)]
  exact (distance_inf_le _ _ _).trans (distance_comap _ _ _)

end GroupOptimization.DeltaModularIP.Shared.Mark

end

/-! # Vertex boundaries of cuts in a graphic or cographic frame -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Mark

open Finset Matrix Module Binary Function Block Wing
open scoped Classical

variable {ι C V : Type}

/-- True selects the perpendicular space, whose marked triples are stars. -/
def model [Fintype ι] (G : Ends ι V) (cog : Bool) :=
  if cog then dual (tension G) else tension G

def Form (G : Ends ι V) (cog : Bool) (e : Fin 3 → ι) (a : Fin 3 → V) : Prop :=
  if cog then ∃ u, IsStar G e u a else IsCycle G e a

def touches (G : Ends ι V) (S : Set ι) : Set V :=
  {v | ∃ i ∈ S, Incident G i v}

def border (G : Ends ι V) (S : Set ι) : Set V :=
  touches G S ∩ touches G Sᶜ

def width (G : Ends ι V) (S : Set ι) := (border G S).ncard

structure Network [Fintype ι] [Fintype C] (G : Ends ι V) (cog : Bool)
    (e : C → Fin 3 → ι) (a : C → Fin 3 → V) : Prop extends Frame (model G cog) e where
  form : ∀ c, Form G cog (e c) (a c)
  lower : ∀ S, 2 * min (side e univ S).card (side e univ Sᶜ).card ≤ width G S - 1

def GraphStep : Prop :=
  ∀ n : ℕ, 1 ≤ n → ∃ l : ℕ, ∀ {ι C V : Type} [Fintype ι] [Fintype C] [Fintype V]
    (G : Ends ι V) (cog : Bool) (e : C → Fin 3 → ι) (a : C → Fin 3 → V),
    l ≤ Fintype.card C → Network G cog e a → Exhibits (model G cog) e univ n

end GroupOptimization.DeltaModularIP.Shared.Mark

end

/-! # Submodularity of the number of boundary vertices

Count all incident vertices once on each side. Exactly the boundary
vertices are counted twice. This expression also works with isolates.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Mark

namespace GraphReduction

variable {ι V : Type} (G : Ends ι V) (S T : Set ι)

theorem touches_union : touches G (S ∪ T) = touches G S ∪ touches G T := by
  ext v
  constructor
  · rintro ⟨i,hi|hi,hv⟩
    · exact .inl ⟨i,hi,hv⟩
    exact .inr ⟨i,hi,hv⟩
  rintro (⟨i,hi,hv⟩|⟨i,hi,hv⟩)
  · exact ⟨i,.inl hi,hv⟩
  exact ⟨i,.inr hi,hv⟩

variable [Fintype V]

theorem touches_submodular :
    (touches G (S ∪ T)).ncard + (touches G (S ∩ T)).ncard ≤
      (touches G S).ncard + (touches G T).ncard := by
  have sub : touches G (S ∩ T) ⊆ touches G S ∩ touches G T := by
    rintro v ⟨i,hi,hv⟩
    exact ⟨⟨i,hi.1,hv⟩,⟨i,hi.2,hv⟩⟩
  rw [touches_union,← Set.ncard_union_add_ncard_inter (touches G S) (touches G T)]
  exact Nat.add_le_add_left (Set.ncard_le_ncard sub) _

theorem width_count : (touches G Set.univ).ncard + width G S =
    (touches G S).ncard + (touches G Sᶜ).ncard := by
  have h := Set.ncard_union_add_ncard_inter (touches G S) (touches G Sᶜ)
  rw [← touches_union,Set.union_compl_self] at h
  exact h

end GraphReduction

open GraphReduction

theorem boundaryLaws :
    open Finset Matrix Module Binary Function Block Wing in
    open scoped Classical in
    ∀ {ι V : Type} [Fintype V] (G : Ends ι V) (S T : Set ι),
      width G (S ∪ T) + width G (S ∩ T) ≤ width G S + width G T := by
  intro ι V _ G S T
  have := touches_submodular G S T
  have opp := touches_submodular G Sᶜ Tᶜ
  rw [← Set.compl_inter,← Set.compl_union] at opp
  have := width_count G S
  have := width_count G T
  have := width_count G (S ∪ T)
  have := width_count G (S ∩ T)
  omega

end GroupOptimization.DeltaModularIP.Shared.Mark

/-! # Disjoint pieces with a common boundary budget -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Mark

open Finset Matrix Module Binary Function Block Wing
open scoped Classical

variable {ι C V : Type} [Fintype C]

def minority (e : C → Fin 3 → ι) (S : Set ι) :=
  2 * (side e univ S).card ≤ Fintype.card C

def allowance (s : ℕ) := 20 * (s + 1) ^ 2

/-- The order condition needed for any union of at most s sampled
pieces, and for minority enlargements used to invoke Menger. -/
def Protected (G : Ends ι V) (e : C → Fin 3 → ι) (s d : ℕ)
    (Y : Set ι) (F : Finset C) : Prop :=
  ∀ S : Set ι, Y ⊆ S → Clean e univ S → minority e S →
    ∀ j ≤ s, j ≤ (F ∩ side e univ S).card → width G Y + d * j ≤ width G S

structure Pool (G : Ends ι V) (e : C → Fin 3 → ι) (s d : ℕ)
    (Y : Set ι) (F : Finset C) (L : C → Set ι) : Prop where
  degree : d = 2 ∨ d = 3
  clean : Clean e univ Y
  small : (side e univ Y).card ≤ allowance s
  width_le : width G Y ≤ allowance s
  many : s * (width G Y + 1) + width G Y ≤ F.card
  pieces : ∀ c ∈ F, Clean e univ (L c) ∧ side e univ (L c) = {c} ∧
    Disjoint Y (L c) ∧ width G (Y ∪ L c) = width G Y + d
  separate : ∀ c ∈ F, ∀ b ∈ F, c ≠ b → Disjoint (L c) (L b)
  protect : Protected G e s d Y F
  three : d = 3 → Y = ∅ ∧ ∀ c ∈ F, L c = Set.range (e c)

end GroupOptimization.DeltaModularIP.Shared.Mark

end

/-! # Reading the six labels of each group from independent potentials -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Mark

open Finset Matrix Module Binary Function Block Wing
open scoped Classical

variable {n : ℕ}

def voltage (star : Bool) (a : Fin 3 → ZMod 2) (z : ZMod 2) : Fin 3 → ZMod 2 :=
  if star then fun j ↦ a j + z else differences a

/-- If cog is true the physical target is a star, otherwise a cycle.
The two centers, when present, may receive their own potentials. -/
def Paints (cog : Bool) (b : Fin n → Bool)
    (U : Submodule (ZMod 2) (Panel n → ZMod 2)) : Prop :=
  ∀ x, x ∈ U ↔ ∀ i, ∃ (a : Fin 3 → ZMod 2) (u z : ZMod 2),
    (∀ j, x (i,.inl j) = voltage cog a u j) ∧
    (∀ j, x (i,.inr j) = voltage (b i) a z j)

end GroupOptimization.DeltaModularIP.Shared.Mark

end

/-! # Reading one painted pair of triples -/

namespace GroupOptimization.DeltaModularIP.Shared.Mark.Paint

open Matrix

abbrev Triple := Fin 3 → ZMod 2

theorem diff_sum (a : Triple) : differences a 2 = differences a 0 + differences a 1 :=
  (by decide : ∀ u v w : ZMod 2, v + w = (u + v) + (u + w)) (a 0) (a 1) (a 2)

theorem diff_shift (a : Triple) (z : ZMod 2) :
    differences (voltage true a z) = differences a := by
  have h : ∀ u v w : ZMod 2, (u + w) + (v + w) = u + v := by decide
  funext j
  fin_cases j <;> simp [voltage,differences,h]

theorem direct (b : Bool) (x y : Triple) :
    (∃ (a : Triple) (u z : ZMod 2), (∀ j, x j = voltage false a u j) ∧
      (∀ j, y j = voltage b a z j)) ↔
    x 2 = x 0 + x 1 ∧ ∀ j, x j = decode b y j := by
  constructor
  · rintro ⟨a,u,z,hx,hy⟩
    rw [funext hx,funext hy]
    refine ⟨diff_sum a,fun j ↦ ?_⟩
    cases b
    · rfl
    exact congrFun (diff_shift a z).symm j
  rintro ⟨ht,h⟩
  cases b
  · have eq : x = y := funext h
    subst y
    have rep : x = differences ![0,x 0,x 1] := by
      funext j
      fin_cases j <;> simp [differences,ht]
    exact ⟨_,0,0,congrFun rep,congrFun rep⟩
  exact ⟨y,0,0,h,fun j ↦ (add_zero _).symm⟩

theorem shift_dot (a x : Triple) (u : ZMod 2) :
    voltage true a u ⬝ᵥ x = a ⬝ᵥ x + u * ((1 : Triple) ⬝ᵥ x) := by
  have eq : voltage true a u = a + u • (1 : Triple) := by
    funext j
    simp [voltage]
  rw [eq, add_dotProduct, smul_dotProduct, smul_eq_mul]

theorem diff_dot (a y : Triple) (z : ZMod 2) :
    voltage false a z ⬝ᵥ y = a ⬝ᵥ differences y := by
  simp [voltage,differences,dotProduct,Fin.sum_univ_succ]
  ring

theorem parity (x : Triple) : (1 : Triple) ⬝ᵥ x = 0 ↔ x 2 = x 0 + x 1 := by
  simp [dotProduct,Fin.sum_univ_succ]
  exact (by decide : ∀ a b c : ZMod 2, a + (b + c) = 0 ↔ c = a + b) _ _ _

theorem orthogonal (b : Bool) (x y : Triple) :
    (∀ (a : Triple) (u z : ZMod 2),
      voltage true a u ⬝ᵥ x + voltage b a z ⬝ᵥ y = 0) ↔
    x 2 = x 0 + x 1 ∧ ∀ j, x j = decode (!b) y j := by
  constructor
  · intro h
    constructor
    · apply (parity x).mp
      have t := h 0 1 0
      cases b <;> simpa [shift_dot,diff_dot] using t
    intro j
    have t := h (Pi.single j 1) 0 0
    apply (by decide : ∀ r s : ZMod 2, r + s = 0 → r = s)
    cases b <;> simpa [shift_dot,diff_dot,single_dotProduct,decode] using t
  rintro ⟨ht,h⟩ a u z
  rw [shift_dot,(parity x).mpr ht,mul_zero,add_zero]
  cases b
  · rw [diff_dot,show x = differences y from funext h]
    exact CharTwo.add_self_eq_zero _
  · have eq : y = x := (funext h).symm
    rw [shift_dot,eq,(parity x).mpr ht,mul_zero,add_zero]
    exact CharTwo.add_self_eq_zero _

end GroupOptimization.DeltaModularIP.Shared.Mark.Paint

/-! # Reading the direct product of painted groups

Orthogonality can be tested on one group at a time, since the potentials
in the other groups can all be set to zero.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Mark

open Matrix Binary Finset

namespace Paint

variable {n : ℕ} {b : Fin n → Bool} {U : Submodule (ZMod 2) (Panel n → ZMod 2)}

def left (x : Panel n → ZMod 2) (i : Fin n) : Triple := fun j ↦ x (i,.inl j)

def right (x : Panel n → ZMod 2) (i : Fin n) : Triple := fun j ↦ x (i,.inr j)

theorem split_dot (y x : Panel n → ZMod 2) :
    y ⬝ᵥ x = ∑ i, (left y i ⬝ᵥ left x i + right y i ⬝ᵥ right x i) := by
  simp only [dotProduct,Fintype.sum_prod_type,Fintype.sum_sum_type,left,right]

theorem test (h : Paints true b U) (x : Panel n → ZMod 2) :
    x ∈ dual U ↔ ∀ i (a : Triple) (u z : ZMod 2),
      voltage true a u ⬝ᵥ left x i + voltage (b i) a z ⬝ᵥ right x i = 0 := by
  rw [mem_dual]
  constructor
  · intro hx i a u z
    let y : Panel n → ZMod 2 := fun k ↦ if k.1 = i then
      Sum.elim (voltage true a u) (voltage (b i) a z) k.2 else 0
    have hy : y ∈ U := by
      rw [h]
      intro k
      by_cases eq : k = i
      · subst k
        exact ⟨a,u,z,fun j ↦ by simp [y],fun j ↦ by simp [y]⟩
      refine ⟨0,0,0,fun j ↦ ?_,fun j ↦ ?_⟩
      · simp [y,eq,voltage]
      cases b k <;> simp [y,eq,voltage]
    have t := hx y hy
    rw [split_dot, sum_eq_single i] at t
    · simpa [left,right,y,dotProduct] using t
    · intro k _ ne
      simp [left,right,y,ne,dotProduct]
    · simp
  intro hx y hy
  rw [split_dot]
  refine sum_eq_zero fun i _ ↦ ?_
  obtain ⟨a,u,z,hl,hr⟩ := (h y).mp hy i
  rw [show left y i = voltage true a u from funext hl,
    show right y i = voltage (b i) a z from funext hr]
  exact hx i a u z

end Paint

theorem readPaint :
    open Module Function Block Wing in
    open scoped Classical in
    ∀ {n : ℕ} (cog : Bool) (b : Fin n → Bool)
      (U : Submodule (ZMod 2) (Panel n → ZMod 2)), Paints cog b U →
      (if cog then dual U else U) = shape (fun i ↦ xor cog (b i)) := by
  intro n cog b U h
  ext x
  cases cog
  · change x ∈ U ↔ _
    simp only [h x,Bool.false_xor]
    exact forall_congr' fun i ↦ Paint.direct (b i) (Paint.left x i) (Paint.right x i)
  · change x ∈ dual U ↔ _
    simp only [Paint.test h,Bool.true_xor]
    exact forall_congr' fun i ↦ Paint.orthogonal (b i) (Paint.left x i) (Paint.right x i)

end GroupOptimization.DeltaModularIP.Shared.Mark

/-! # Exits from the sampled pieces -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Mark

open Finset Matrix Module Binary Function Block Wing
open scoped Classical

variable {ι C V : Type}

def exits (G : Ends ι V) (Y L : Set ι) := border G (Y ∪ L) \ border G Y

def sample (Y : Set ι) (L : C → Set ι) (T : Finset C) := Y ∪ ⋃ c ∈ T, L c

structure Exits (G : Ends ι V) (s d : ℕ) (Y : Set ι) (T : Finset C)
    (L : C → Set ι) : Prop where
  many : s * (width G Y + 1) ≤ T.card
  count : ∀ c ∈ T, (exits G Y (L c)).ncard = d
  contact : ∀ c ∈ T, exits G Y (L c) ⊆ touches G (L c)
  apart : ∀ c ∈ T, ∀ b ∈ T, c ≠ b → touches G (L c) ∩ touches G (L b) ⊆ border G Y
  free : ∀ A ⊆ T, A.card ≤ s → ∀ c ∈ A, exits G Y (L c) ⊆ border G (sample Y L A)

end GroupOptimization.DeltaModularIP.Shared.Mark

end

/-! # Routing disjoint arms when a set of terminals has capacity one -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Mark

open Finset Matrix Module Binary Function Block Wing
open scoped Classical

variable {ι V : Type}

def Near (G : Ends ι V) (E : Set ι) (x y : V) : Prop :=
  ∃ i ∈ E, Meets G i x y

/-- Propagation in the induced graph. This convention allows the
empty set and a single vertex. -/
def Joined (G : Ends ι V) (E : Set ι) (A : Set V) : Prop :=
  ∀ P : V → Prop, (∀ u ∈ A, ∀ v ∈ A, Near G E u v → P u → P v) →
    ∀ u ∈ A, P u → ∀ v ∈ A, P v

structure Arm (G : Ends ι V) (E : Set ι) (x y : V) (A : Set V) : Prop where
  start : x ∈ A
  finish : y ∈ A
  full : Joined G E A
  short : Joined G E (A \ {y})
  last : x ≠ y → ∃ v ∈ A \ {y}, Near G E v y

/-- X is a separator, A the reachable side, B forbidden vertices.
Dropping the single terminal representing H consumes one unit. -/
def Escape (G : Ends ι V) (E : Set ι) (B S T H : Set V) (k : ℕ) : Prop :=
  ∀ (X A : Set V) (drop : Bool), X.ncard + (if drop then 1 else 0) < k →
    S \ X ⊆ A → Disjoint A (B ∪ X) → Disjoint A T →
    (drop = false → Disjoint A H) →
    (∀ u ∈ A \ H, ∀ v, Near G E u v → v ∉ B ∪ X → v ∈ A) → False

end GroupOptimization.DeltaModularIP.Shared.Mark

end

/-! # A common sink for the capacity-one terminal set

Use the linkage-or-barrier form of directed Menger. A barrier gives
the forbidden separation directly, with a unit charge if the artificial
sink belongs to the separator.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Mark.Routing

open DirectedPaths Finset Function
open scoped Classical

variable {ι V I : Type}

def graph (G : Ends ι V) (E : Set ι) (B T H : Set V) : Digraph (Option V) where
  Adj
    | some x, some y => x ∉ T ∪ H ∧ Near G E x y ∧ y ∉ B
    | some x, none => x ∈ H
    | none, _ => False

def sink (T : Set V) : Option V → Prop
  | some v => v ∈ T
  | none => True

variable [Fintype V] {G : Ends ι V} {E : Set ι} {B S T H : Set V}

theorem charge (D : Finset (Option V)) :
    {v | some v ∈ D}.ncard + (if decide (none ∈ D) then 1 else 0) ≤ D.card := by
  let X := {v | some v ∈ D}
  have sub : some '' X ⊆ (D : Set (Option V)) := by
    rintro _ ⟨v,hv,rfl⟩
    exact hv
  have card := Set.ncard_image_of_injective X (show Injective some from fun _ _ ↦ Option.some.inj)
  by_cases h : none ∈ D
  · have strict : some '' X ⊂ (D : Set (Option V)) :=
      ⟨sub,fun rev ↦ by obtain ⟨_,_,eq⟩ := rev h; cases eq⟩
    have lt := Set.ncard_lt_ncard strict
    rw [card,Set.ncard_coe_finset] at lt
    simpa [h,X] using Nat.succ_le_of_lt lt
  have le := Set.ncard_le_ncard sub
  rw [card,Set.ncard_coe_finset] at le
  simpa [h,X] using le

noncomputable def sources (S : Set V) : Finset (Option V) := (some '' S).toFinset

theorem coe_sources (S : Set V) : (sources S : Set (Option V)) = some '' S := by
  simp [sources]

theorem link {k : ℕ} (away : Disjoint S B) (escape : Escape G E B S T H k) :
    ∃ L : Linkage (graph G E B T H) k,
      L.starts ⊆ sources S ∧ L.ends ⊆ {z | sink T z}.toFinset := by
  rcases linkage_or_barrier (graph G E B T H) (some '' S).toFinset
      {z | sink T z}.toFinset k with found | ⟨A,C,start,stop,_,step,small⟩
  · exact found
  let X := {v | some v ∈ C \ A}
  let R := {v | some v ∈ A ∧ v ∉ B}
  have end_off (z) (hz : sink T z) : z ∉ A :=
    fun ha ↦ disjoint_left.mp stop ha (Set.mem_toFinset.mpr hz)
  have off : Disjoint R T :=
    Set.disjoint_left.mpr fun v hv ht ↦ end_off (some v) ht hv.1
  have inside (v) (hc : some v ∈ C) (miss : v ∉ X) : some v ∈ A :=
    by_contra fun h ↦ miss (mem_sdiff.mpr ⟨hc,h⟩)
  refine (escape X R (decide (none ∈ C \ A)) ((charge _).trans_lt small)
    ?_ ?_ off ?_ ?_).elim
  · rintro v ⟨hs,hx⟩
    exact ⟨inside v (start (Set.mem_toFinset.mpr ⟨v,hs,rfl⟩)) hx,Set.disjoint_left.mp away hs⟩
  · refine Set.disjoint_left.mpr ?_
    rintro v ⟨ha,hb⟩ (bad|cut)
    · exact hb bad
    exact (mem_sdiff.mp cut).2 ha
  · intro keep
    refine Set.disjoint_left.mpr fun v hv hh ↦ ?_
    have gone : none ∈ C \ A :=
      mem_sdiff.mpr ⟨step _ hv.1 none hh,end_off none trivial⟩
    simp [gone] at keep
  rintro u ⟨hu,hh⟩ v edge safe
  have ok : u ∉ T ∪ H := fun h ↦ h.elim (Set.disjoint_left.mp off hu) hh
  have hb : v ∉ B := fun h ↦ safe (.inl h)
  exact ⟨inside v (step _ hu.1 (some v) ⟨ok,edge,hb⟩) (fun h ↦ safe (.inr h)),hb⟩

theorem indexed [Fintype I] {s : I → V} (inj : Injective s)
    (away : Disjoint (Set.range s) B)
    (escape : Escape G E B (Set.range s) T H (Fintype.card I)) :
    ∃ P : I → DirPath (graph G E B T H),
      (∀ i, (P i).start = some (s i) ∧ sink T (P i).finish) ∧
        Pairwise fun i j ↦ (P i).verts.Disjoint (P j).verts := by
  obtain ⟨L,start,stop⟩ := link away escape
  have size : (sources (Set.range s)).card = Fintype.card I := by
    rw [← Set.ncard_coe_finset,coe_sources,Set.ncard_image_of_injective _ (fun _ _ ↦ Option.some.inj),
      Set.ncard_range_of_injective inj,Nat.card_eq_fintype_card]
  have all := eq_of_subset_of_card_le start (size.trans L.card_starts.symm).le
  have pick (i) : ∃ j, (L.paths j).start = some (s i) := by
    have hi : some (s i) ∈ L.starts := by
      rw [all,← Finset.mem_coe,coe_sources]
      exact ⟨_,Set.mem_range_self i,rfl⟩
    obtain ⟨j,_,eq⟩ := mem_image.mp hi
    exact ⟨j,eq⟩
  choose f hf using pick
  refine ⟨fun i ↦ L.paths (f i),fun i ↦ ⟨hf i,Set.mem_toFinset.mp
    (stop (mem_image_of_mem _ (mem_univ (f i))))⟩,?_⟩
  intro i j ne
  exact L.disjoint (show f i ≠ f j from fun eq ↦ ne (inj (Option.some.inj
    ((hf i).symm.trans (eq.symm ▸ hf j)))))

end GroupOptimization.DeltaModularIP.Shared.Mark.Routing

/-! # Reading an arm from a directed path

Stop at the last real vertex, recording a visit to the artificial sink
when the arm ends in H. Prepending a vertex preserves connectivity even
after removing the terminal, with a singleton left at the last step.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Mark.Routing

open DirectedPaths

variable {ι V : Type} {G : Ends ι V} {E : Set ι} {B T H A : Set V} {x y z : V}

theorem reverse (h : Near G E x y) : Near G E y x := by
  obtain ⟨i,hi,xy|yx⟩ := h
  · exact ⟨i,hi,.inr xy⟩
  exact ⟨i,hi,.inl yx⟩

theorem prepend (old : Joined G E A) (hy : y ∈ A) (edge : Near G E x y) :
    Joined G E (insert x A) := by
  intro P step u hu pu v hv
  have spread := old P (fun a ha b hb ↦ step a (.inr ha) b (.inr hb))
  have py : P y := by
    rcases hu with rfl | hu
    · exact step _ (.inl rfl) _ (.inr hy) edge pu
    exact spread _ hu pu _ hy
  rcases hv with rfl | hv
  · exact step _ (.inr hy) _ (.inl rfl) (reverse edge) py
  exact spread _ hy py _ hv

theorem single (single : A.Subsingleton) : Joined G E A :=
  fun _ _ _ hu pu _ hv ↦ single hu hv ▸ pu

theorem extend (old : Arm G E y z A) (stop : y = z → A = {z})
    (ne : x ≠ z) (edge : Near G E x y) : Arm G E x z (insert x A) := by
  refine ⟨.inl rfl,.inr old.finish,prepend old.full old.start edge,?_,?_⟩
  · have eq : insert x A \ {z} = insert x (A \ {z}) := by
      ext i
      by_cases h : i = x <;> simp [h,ne]
    rw [eq]
    by_cases h : y = z
    · rw [stop h,Set.sdiff_self,show insert x (∅ : Set V) = {x} by ext; simp]
      exact single Set.subsingleton_singleton
    exact prepend old.short ⟨old.start,h⟩ edge
  intro _
  by_cases h : y = z
  · exact ⟨x,⟨.inl rfl,ne⟩,h ▸ edge⟩
  obtain ⟨v,hv,last⟩ := old.last h
  exact ⟨v,⟨.inr hv.1,hv.2⟩,last⟩

structure Realized (G : Ends ι V) (E : Set ι) (B T H : Set V)
    (l : List (Option V)) (x y : V) (A : Set V) : Prop where
  arm : Arm G E x y A
  safe : Disjoint A B
  end_mem : y ∈ T ∪ H
  only : ∀ v ∈ A, v ∈ T ∪ H → v = y
  stop : x = y → A = {y}
  used : ∀ v ∈ A, some v ∈ l
  hub : y ∈ H → none ∈ l

theorem immediate {l : List (Option V)} (safe : x ∉ B) (dest : x ∈ T ∪ H)
    (hub : x ∈ H → none ∈ l) :
    Realized G E B T H (some x :: l) x x {x} := by
  refine ⟨⟨rfl,rfl,single Set.subsingleton_singleton,
    single (fun _ hu _ hv ↦ Set.subsingleton_singleton hu.1 hv.1),fun h ↦ (h rfl).elim⟩,
    Set.disjoint_left.mpr ?_,dest,fun _ h _ ↦ h,fun _ ↦ rfl,?_,?_⟩
  · rintro _ rfl
    exact safe
  · rintro _ rfl
    exact List.mem_cons_self
  exact fun h ↦ List.mem_cons_of_mem _ (hub h)

theorem realize (dis : Disjoint T H) (l : List (Option V)) (safe : x ∉ B)
    (chain : (some x :: l).IsChain (graph G E B T H).Adj)
    (dest : sink T ((some x :: l).getLast (by simp))) :
    ∃ y A, Realized G E B T H (some x :: l) x y A := by
  induction l generalizing x with
  | nil =>
    exact ⟨_,_,immediate safe (.inl dest) fun h ↦ (Set.disjoint_left.mp dis dest h).elim⟩
  | cons u l ih =>
    obtain ⟨step,tail⟩ := List.isChain_cons_cons.mp chain
    cases u with
    | none => exact ⟨_,_,immediate safe (.inr step) (fun _ ↦ List.mem_cons_self)⟩
    | some u =>
      change x ∉ T ∪ H ∧ Near G E x u ∧ u ∉ B at step
      obtain ⟨y,A,old⟩ := ih step.2.2 tail dest
      have ne : x ≠ y := fun eq ↦ step.1 (eq.symm ▸ old.end_mem)
      refine ⟨y,insert x A,extend old.arm old.stop ne step.2.1,?_,old.end_mem,?_,
        fun eq ↦ (ne eq).elim,?_,fun h ↦ List.mem_cons_of_mem _ (old.hub h)⟩
      · apply Set.disjoint_left.mpr
        rintro v (rfl|hv)
        · exact safe
        exact Set.disjoint_left.mp old.safe hv
      · rintro v (rfl|hv) h
        · exact (step.1 h).elim
        exact old.only v hv h
      rintro v (rfl|hv)
      · exact List.mem_cons_self
      exact List.mem_cons_of_mem _ (old.used _ hv)

theorem path (dis : Disjoint T H) (P : DirPath (graph G E B T H)) (safe : x ∉ B)
    (start : P.start = some x) (dest : sink T P.finish) :
    ∃ y A, Realized G E B T H P.verts x y A := by
  rcases P with ⟨⟨_|⟨u,l⟩,ne,chain⟩,_⟩
  · exact (ne rfl).elim
  change u = some x at start
  subst u
  exact realize dis l safe chain dest

end GroupOptimization.DeltaModularIP.Shared.Mark.Routing

/-! # Disjoint arms with at most one terminal in the designated set -/

namespace GroupOptimization.DeltaModularIP.Shared.Mark

theorem arms :
    open Finset Matrix Module Binary Function Block Wing in
    open scoped Classical in
    ∀ {ι V I : Type} [Fintype V] [Fintype I] (G : Ends ι V) (E : Set ι)
      (B T H : Set V) (s : I → V), Injective s → Disjoint T H → Disjoint (Set.range s) B →
      Escape G E B (Set.range s) T H (Fintype.card I) →
        ∃ (y : I → V) (A : I → Set V),
          (∀ i, Arm G E (s i) (y i) (A i) ∧ Disjoint (A i) B ∧
            y i ∈ T ∪ H ∧ ∀ v ∈ A i, v ∈ T ∪ H → v = y i) ∧
          (∀ i j, i ≠ j → Disjoint (A i) (A j)) ∧
          (∀ i j, y i ∈ H → y j ∈ H → i = j) := by
  intro ι V I _ _ G E B T H s inj dis away escape
  obtain ⟨P,ends,apart⟩ := Routing.indexed inj away escape
  choose y A h using fun i ↦ Routing.path dis (P i)
    (Set.disjoint_left.mp away (Set.mem_range_self i)) (ends i).1 (ends i).2
  refine ⟨y,A,fun i ↦ ⟨(h i).arm,(h i).safe,(h i).end_mem,(h i).only⟩,?_,?_⟩
  · exact fun i j ne ↦ Set.disjoint_left.mpr fun v hi hj ↦
      apart ne ((h i).used v hi) ((h j).used v hj)
  exact fun i j hi hj ↦ by_contra fun ne ↦ apart ne ((h i).hub hi) ((h j).hub hj)

end GroupOptimization.DeltaModularIP.Shared.Mark

/-! # Compressing a shore of a smallest marked minor -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Mark

open Finset Matrix Module Binary Function Block Wing
open scoped Classical

variable {ι C : Type}

def Bare (e : C → Fin 3 → ι) (X : Set ι) : Prop :=
  ∀ c j, e c j ∉ X

/-- A clean cut already keeps a subset of one mark on one side.
A bare set with every nonzero pair sum represented can be moved to
one side without changing any marked vote. -/
def Movable (B : Submodule (ZMod 2) (ι → ZMod 2)) (e : C → Fin 3 → ι)
    (X Q H : Set ι) : Prop :=
  (∃ c, Q ⊆ Set.range (e c)) ∨ (Bare e Q ∧ Sums (center B H) Q (Q ∪ Xᶜ))

end GroupOptimization.DeltaModularIP.Shared.Mark

end

/-! # Rounding physical edge cuts -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Mark

open Finset Matrix Module Binary Function Block Wing
open scoped Classical

variable {ι C V : Type} [Fintype C]

/-- The chosen side includes all edges of each mark voting for it,
none from the others, and all its original unmarked edges. -/
def rounded (e : C → Fin 3 → ι) (M : Finset C) (S : Set ι) : Set ι :=
  {z | (∃ c ∈ M, z ∈ Set.range (e c) ∧ votes (e c) S) ∨
    ((∀ c ∈ M, z ∉ Set.range (e c)) ∧ z ∈ S)}

end GroupOptimization.DeltaModularIP.Shared.Mark

end

/-! # Paths from the three corners through a sampled piece -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Mark

open Finset Matrix Module Binary Function Block Wing
open scoped Classical

variable {ι V : Type}

def interior (L : Set ι) (r : Fin 3 → ι) := L \ Set.range r

/-- Three disjoint connected sets inside a piece, ending at all
the exits and, if there are two exits, one old boundary vertex. -/
structure Pieces (G : Ends ι V) (Y L : Set ι) (r : Fin 3 → ι) (a y : Fin 3 → V)
    (A : Fin 3 → Set V) : Prop where
  each : ∀ j, Arm G (interior L r) (a j) (y j) (A j)
  inside : ∀ j, A j ⊆ touches G L
  disjoint : ∀ i j, i ≠ j → Disjoint (A i) (A j)
  ends : ∀ j, y j ∈ exits G Y L ∪ border G Y
  all : exits G Y L ⊆ Set.range y
  stop : ∀ j, ∀ v ∈ A j, v ∈ exits G Y L ∪ border G Y → v = y j

end GroupOptimization.DeltaModularIP.Shared.Mark

end

/-! # Distinct vertices witnessing the votes, and a large connected set -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Mark

open Finset Matrix Module Binary Function Block Wing
open scoped Classical

variable {ι C V : Type}

def Anchors (G : Ends ι V) (e : C → Fin 3 → ι) (p : C → V) :=
  Injective p ∧ ∀ c, votes (e c) {i | Incident G i (p c)}

def Big [Fintype C] (e : C → Fin 3 → ι) (p : C → V) (D : Set ι) (K : Set V) :=
  Fintype.card C < 2 * ((side e univ Dᶜ).filter (fun c ↦ p c ∈ K)).card

end GroupOptimization.DeltaModularIP.Shared.Mark

end

/-! # A path meeting all large connected sets outside the sample -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Mark

open Finset Matrix Module Binary Function Block Wing
open scoped Classical

variable {ι C V : Type} {m : ℕ}

def Line (G : Ends ι V) (E : Set ι) (l : Fin m → V) : Prop :=
  Injective l ∧ ∀ i j : Fin m, i.val + 1 = j.val → Near G E (l i) (l j)

structure Spine [Fintype C] (G : Ends ι V) (e : C → Fin 3 → ι)
    (p : C → V) (D : Set ι) (l : Fin m → V) : Prop where
  line : Line G Dᶜ l
  avoid : Disjoint (Set.range l) (border G D)
  hits : ∀ K, Disjoint K (border G D) → Joined G Dᶜ K → Big e p D K →
    ∃ i, l i ∈ K

end GroupOptimization.DeltaModularIP.Shared.Mark

end

/-! # A graphic triangle gives a cycle in the prescribed order

The potentials supported at individual vertices detect both ends of a
non-loop. The first two edges have a common end, since otherwise the
third would have to duplicate the first. Their sum cancels this end.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Mark

open Binary
open scoped Classical

namespace Cyclic

variable {ι V : Type} {G : Ends ι V} {i : ι} {a b : V} {e : Fin 3 → ι}

theorem reading (h : Meets G i a b) (x : V → ZMod 2) :
    G.diff x i = x a + x b := by
  change x (G.head i) - x (G.tail i) = _
  rcases h with ⟨p,q⟩ | ⟨p,q⟩
  · rw [p,q]
    exact (by decide : ∀ u v : ZMod 2, v - u = u + v) _ _
  rw [p,q]
  exact (by decide : ∀ u v : ZMod 2, u - v = u + v) _ _

theorem meets (ne : a ≠ b) (p : Incident G i a) (q : Incident G i b) :
    Meets G i a b := by
  rcases p with p|p <;> rcases q with q|q
  · exact (ne (p.symm.trans q)).elim
  · exact .inl ⟨p,q⟩
  · exact .inr ⟨q,p⟩
  exact (ne (p.symm.trans q)).elim

theorem other (h : Incident G i a) : ∃ b, Meets G i a b := by
  rcases h with p|p
  · exact ⟨_,.inl ⟨p,rfl⟩⟩
  exact ⟨_,.inr ⟨rfl,p⟩⟩

theorem distinct (h : Meets G i a b) {x : V → ZMod 2} (val : G.diff x i = 1) :
    a ≠ b := by
  rintro rfl
  rw [reading h] at val
  exact (by decide : ∀ u : ZMod 2, u + u ≠ 1) _ val

theorem parity (tri : Triangle (tension G) e) (x : V → ZMod 2) :
    G.diff x (e 2) = G.diff x (e 0) + G.diff x (e 1) :=
  (tri.2 _ _ _).mp ⟨_,⟨x,rfl⟩,rfl,rfl,rfl⟩

noncomputable def point (a : V) (v : V) : ZMod 2 := if v = a then 1 else 0

theorem off (h : ¬ Incident G i a) : G.diff (point a) i = 0 := by
  change point a (G.head i) - point a (G.tail i) = 0
  simp [point,show G.head i ≠ a from fun e ↦ h (.inr e),
    show G.tail i ≠ a from fun e ↦ h (.inl e)]

theorem shared (tri : Triangle (tension G) e) :
    ∃ a, Incident G (e 0) a ∧ Incident G (e 1) a := by
  obtain ⟨_,⟨x,rfl⟩,hx,_,hz⟩ := (tri.2 1 1 0).mpr (by decide)
  let a := G.tail (e 0)
  let b := G.head (e 0)
  have first : Meets G (e 0) a b := .inl ⟨rfl,rfl⟩
  have ne := distinct first hx
  by_contra bad
  have hit (v : V) (p : v = a ∨ v = b) : Incident G (e 2) v := by
    have outside : ¬ Incident G (e 1) v :=
      fun h ↦ bad ⟨v,p.imp Eq.symm Eq.symm,h⟩
    by_contra miss
    have eq := parity tri (point v)
    rw [off miss,off outside,reading first,add_zero] at eq
    rcases p with rfl|rfl <;> simp [point,ne,Ne.symm ne] at eq
  have last := meets ne (hit a (.inl rfl)) (hit b (.inr rfl))
  exact one_ne_zero (hx.symm.trans ((reading first x).trans ((reading last x).symm.trans hz)))

theorem endpoints (ne : a ≠ b) (sum : ∀ x : V → ZMod 2, G.diff x i = x a + x b) :
    Meets G i a b := by
  apply meets ne
  · by_contra h
    have eq := sum (point a)
    rw [off h] at eq
    simp [point,Ne.symm ne] at eq
  by_contra h
  have eq := sum (point b)
  rw [off h] at eq
  simp [point,ne] at eq

end Cyclic

open Cyclic

theorem cycle :
    open Finset Matrix Module Function Block Wing in
    ∀ {ι V : Type} [Fintype ι] [Fintype V] (G : Ends ι V) (e : Fin 3 → ι),
      Triangle (tension G) e → ∃ a, IsCycle G e a := by
  intro ι V _ _ G e tri
  obtain ⟨a,h₀,h₁⟩ := shared tri
  obtain ⟨b,m₀⟩ := other h₀
  obtain ⟨c,m₁⟩ := other h₁
  have sum (x : V → ZMod 2) : G.diff x (e 2) = x b + x c := by
    rw [parity tri,reading m₀,reading m₁]
    exact (by decide : ∀ u v w : ZMod 2, u + v + (u + w) = v + w) _ _ _
  obtain ⟨_,⟨x,rfl⟩,hx,_,hz⟩ := (tri.2 1 0 1).mpr (by decide)
  obtain ⟨_,⟨y,rfl⟩,_,hy,_⟩ := (tri.2 0 1 1).mpr (by decide)
  have ab := distinct m₀ hx
  have ac := distinct m₁ hy
  have bc : b ≠ c := by
    rintro rfl
    rw [sum] at hz
    exact (by decide : ∀ u : ZMod 2, u + u ≠ 1) _ hz
  refine ⟨![a,b,c],?_,m₀,m₁,endpoints bc sum⟩
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [ab,ac,bc,Ne.symm ab,Ne.symm ac,Ne.symm bc]

end GroupOptimization.DeltaModularIP.Shared.Mark

/-! # Disjoint routes from all exits of the sample to the path -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Mark

open Finset Matrix Module Binary Function Block Wing
open scoped Classical

variable {ι C V : Type}

def plenty (s : ℕ) := 8 * (2 * allowance s + 8 * s + 1)

def doors (G : Ends ι V) (Y D : Set ι) := border G D \ border G Y

structure Routes (G : Ends ι V) (Y D : Set ι) {m : ℕ} (l : Fin m → V)
    (f : ↥(doors G Y D) → Fin m) (J : ↥(doors G Y D) → Set V) : Prop where
  line : Line G Dᶜ l
  avoid : Disjoint (Set.range l) (touches G D)
  inj : Injective f
  each : ∀ i, Joined G Dᶜ (J i) ∧ i.val ∈ J i ∧ J i ∩ touches G D ⊆ {i.val} ∧
    Disjoint (J i) (Set.range l) ∧ ∃ v ∈ J i, Near G Dᶜ v (l (f i))
  apart : ∀ i j, i ≠ j → Disjoint (J i) (J j)

end GroupOptimization.DeltaModularIP.Shared.Mark

end

/-! # Choosing pieces whose local arms use a common hub -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Mark

open Finset Matrix Module Binary Function Block Wing
open scoped Classical

variable {ι C V : Type}

structure Hub (G : Ends ι V) (e : C → Fin 3 → ι) (a : C → Fin 3 → V)
    (Y : Set ι) (A : Finset C) (L : C → Set ι) (W : Set V)
    (y : C → Fin 3 → V) (P : C → Fin 3 → Set V) : Prop where
  small : W.Subsingleton
  old : W ⊆ border G Y
  arms : ∀ c ∈ A, Pieces G Y (L c) (e c) (a c) (y c) (P c)
  ends : ∀ c ∈ A, Set.range (y c) = exits G Y (L c) ∪ W
  apart : ∀ c ∈ A, ∀ b ∈ A, ∀ i j, (c, i) ≠ (b, j) → P c i ∩ P b j ⊆ W

end GroupOptimization.DeltaModularIP.Shared.Mark

end

/-! # Keeping the ranks during rounding -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Mark

open Finset Matrix Module Binary Function Block Wing
open scoped Classical

variable {ι C : Type}

def Witness (B : Submodule (ZMod 2) (ι → ZMod 2)) (X : Set ι) (a : ι) : Prop :=
  a ∉ X ∧ (∀ x ∈ B, (∀ j ∈ X, x j = 0) → x a = 0)

end GroupOptimization.DeltaModularIP.Shared.Mark

end

/-! # Uniform comparisons for triples of positions on a path -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Mark

open Finset Matrix Module Binary Function Block Wing
open scoped Classical

def Consistent {p : ℕ} (f : Fin p → Fin 3 → ℕ) : Prop :=
  ∀ i j k l : Fin p, i < j → k < l → ∀ a b, f i a < f j b ↔ f k a < f l b

end GroupOptimization.DeltaModularIP.Shared.Mark

end

namespace GroupOptimization.DeltaModularIP.Shared.Mark

/-- Color each pair of triples by all nine cross-comparisons. -/
theorem selectOrder :
    open Finset Matrix Module Binary Function Block Wing in
    open scoped Classical in
    ∀ p : ℕ, ∃ s : ℕ, 3 ≤ s ∧ ∀ f : Fin s → Fin 3 → ℕ,
      ∃ q : Fin p → Fin s, StrictMono q ∧ Consistent (f ∘ q) := by
  intro p
  obtain ⟨size,ramsey⟩ := Elementary.comparison 3 p 3
  refine ⟨_,size,fun f ↦ ?_⟩
  obtain ⟨q,pattern,same⟩ := ramsey fun i j a b ↦ compare (f i a) (f j b)
  refine ⟨q,q.strictMono,fun i j k l hij hkl a b ↦ ?_⟩
  have eq := congrFun (congrFun ((same i j hij).trans (same k l hkl).symm) a) b
  simpa only [Function.comp_apply, compare_lt_iff_lt] using congrArg (· = Ordering.lt) eq |>.to_iff

end GroupOptimization.DeltaModularIP.Shared.Mark

/-! # Marked triples with ordered arms on a path and a possible common hub -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Mark

open Finset Matrix Module Binary Function Block Wing
open scoped Classical

variable {ι C V : Type} {s : ℕ}

def off (e : C → Fin 3 → ι) (q : Fin s → C) : Set ι :=
  {x | ∀ i j, x ≠ e (q i) j}

/-- The sentinel m represents the off-path hub and occurs only in
the third slot of a two-exit piece. -/
structure Positions (s d m : ℕ) (f : Fin s → Fin 3 → ℕ) : Prop where
  degree : d = 2 ∨ d = 3
  sorted : ∀ i, StrictMono (f i)
  onLine : ∀ i j, j.val < d → f i j < m
  hub : ∀ i j, d ≤ j.val → f i j = m
  unique : ∀ i j k l, f i j < m → f i j = f k l → (i, j) = (k, l)

structure Fan (G : Ends ι V) (e : C → Fin 3 → ι) (a : C → Fin 3 → V)
    (s d m : ℕ) (q : Fin s → C) (π : Fin s → Equiv.Perm (Fin 3))
    (l : Fin m → V) (W : Set V) (K : Fin s → Fin 3 → Set V)
    (f : Fin s → Fin 3 → ℕ) : Prop where
  inj : Injective q
  pos : Positions s d m f
  line : Line G (off e q) l
  small : W.Subsingleton
  away : Disjoint W (Set.range l)
  joined : ∀ i j, Joined G (off e q) (K i j)
  corner : ∀ i j, a (q i) (π i j) ∈ K i j
  free : ∀ i j, Disjoint (K i j) (Set.range l)
  sep : ∀ i j k h, (i,j) ≠ (k,h) → K i j ∩ K k h ⊆ W
  clear : ∀ i j, j.val < d → Disjoint (K i j) W
  common : ∀ i j, d ≤ j.val → W.Nonempty ∧ W ⊆ K i j
  endEdge : ∀ i j (h : j.val < d), ∃ v ∈ K i j,
    Near G (off e q) v (l ⟨f i j, pos.onLine i j h⟩)

end GroupOptimization.DeltaModularIP.Shared.Mark

end

/-! # Ordering three arm endpoints by their position on the line -/

noncomputable section
namespace GroupOptimization.DeltaModularIP.Shared.Mark.Fans

open Finset Function
open scoped Classical

variable {V : Type} {D H W : Set V} {m d : ℕ} {f : ↥D → Fin m} {u v : V}

def foot (f : ↥D → Fin m) (v : V) := if h : v ∈ D then (f ⟨v,h⟩).val else m

theorem foot_lt : foot f v < m ↔ v ∈ D := by
  unfold foot
  split <;> simp_all

theorem foot_le (f : ↥D → Fin m) (v : V) : foot f v ≤ m := by
  unfold foot
  split <;> omega

theorem equal (inj : Injective f) (hu : u ∈ D) (eq : foot f u = foot f v) : u = v := by
  have hv : v ∈ D := foot_lt.mp (eq ▸ (foot_lt.mpr hu : foot f u < m))
  rw [foot,foot,dite_eq_left hu,dite_eq_left hv] at eq
  exact congrArg Subtype.val (inj (Fin.ext eq))

theorem sort (g : Fin 3 → ℕ) (inj : Injective g) :
    ∃ π : Equiv.Perm (Fin 3), StrictMono (fun j ↦ g (π j)) := by
  let T := univ.image g
  have size : T.card = 3 := by simp [T,card_image_of_injective _ inj]
  let a := T.orderEmbOfFin size
  have all (i) : ∃ j, g j = a i := by
    obtain ⟨j,_,h⟩ := mem_image.mp (T.orderEmbOfFin_mem size i)
    exact ⟨j,h⟩
  choose p hp using all
  have one : Injective p := by
    intro i j eq
    apply a.injective
    rw [← hp,← hp,eq]
  refine ⟨Equiv.ofBijective p ⟨one,Finite.injective_iff_surjective.mp one⟩,?_⟩
  change StrictMono (fun j ↦ g (p j))
  simpa only [hp] using a.strictMono

theorem arrange [Fintype V] {y : Fin 3 → V} (inj : Injective f) (one : Injective y)
    (cover : Set.range y = H ∪ W) (size : H.ncard = d) (sub : H ⊆ D)
    (small : W.Subsingleton) (away : Disjoint W D) (deg : d = 2 ∨ d = 3) :
    ∃ π : Equiv.Perm (Fin 3), StrictMono (fun j ↦ foot f (y (π j))) ∧
      ∀ j, j.val < d ↔ y (π j) ∈ D := by
  have hit (j) : y j ∈ H ∪ W := cover ▸ Set.mem_range_self j
  have pin (j) (off : y j ∉ D) := (hit j).resolve_left (fun h ↦ off (sub h))
  have uniq : Injective (fun j ↦ foot f (y j)) := by
    intro i j eq
    apply one
    by_cases hi : y i ∈ D
    · exact equal inj hi eq
    by_cases hj : y j ∈ D
    · exact (equal inj hj eq.symm).symm
    exact small (pin i hi) (pin j hj)
  obtain ⟨π,ord⟩ := sort _ uniq
  refine ⟨π,ord,?_⟩
  have first (j : Fin 3) (lt : j < 2) : y (π j) ∈ D :=
    foot_lt.mp ((ord lt).trans_le (foot_le f _))
  have all : (∀ j, y (π j) ∈ D) ↔ d = 3 := by
    have card : (Set.range y).ncard = 3 := by
      rw [Set.ncard_range_of_injective one,Nat.card_fin]
    have low : H ⊆ Set.range y := cover.symm ▸ Set.subset_union_left
    constructor
    · intro mem
      have high : Set.range y ⊆ H := by
        rintro _ ⟨j,rfl⟩
        obtain ⟨i,rfl⟩ := π.surjective j
        exact (hit _).resolve_right (fun h ↦ Set.disjoint_left.mp away h (mem i))
      rw [Set.Subset.antisymm high low] at card
      omega
    intro eq j
    have same := Set.eq_of_subset_of_ncard_le low (by omega)
    exact sub (same.symm ▸ Set.mem_range_self (π j))
  intro j
  constructor
  · intro lt
    rcases deg with rfl|h
    · exact first j lt
    exact all.mpr h j
  intro mem
  by_contra bad
  have last : j = 2 := by omega
  have := all.mp (fun i ↦ if h : i = j then h.symm ▸ mem else first i (by omega))
  omega

end GroupOptimization.DeltaModularIP.Shared.Mark.Fans

end

/-! # Grouping homogeneous triples into disjoint path intervals -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Mark

open Finset Matrix Module Binary Function Block Wing
open scoped Classical

variable {s d m n : ℕ}

def Interval (m : ℕ) (I : Set ℕ) : Prop :=
  I ⊆ Set.Iio m ∧ ∀ x ∈ I, ∀ y ∈ I, ∀ z, x ≤ z → z ≤ y → z ∈ I

def Tripod (d : ℕ) (g : Fin 3 → Fin 3 → ℕ) (Z : Fin 3 → Set ℕ) : Prop :=
  d = 3 ∧ ∀ j, g 1 j ∈ Z 0

def Parallel (d : ℕ) (g : Fin 3 → Fin 3 → ℕ) (Z : Fin 3 → Set ℕ) : Prop :=
  ∀ i j, j.val < d → g i j ∈ Z j

def Flanked (d : ℕ) (g : Fin 3 → Fin 3 → ℕ) (Z : Fin 3 → Set ℕ) : Prop :=
  ∃ a b c : Fin 3, a < b ∧ a ≠ c ∧ b ≠ c ∧ b.val < d ∧
    g 0 b < g 1 a ∧ g 1 b < g 2 a ∧
    (∀ i, g i a ∈ Z 0 ∧ g i b ∈ Z 0) ∧ (c.val < d → ∀ i, g i c ∈ Z 1)

structure Zones (f : Fin s → Fin 3 → ℕ) (d m n : ℕ)
    (q : Fin n → Fin 3 → Fin s) (Z : Fin n → Fin 3 → Set ℕ) : Prop where
  inj : Injective (Function.uncurry q)
  interval : ∀ i j, Interval m (Z i j)
  sep : ∀ i j k l, (i,j) ≠ (k,l) → Disjoint (Z i j) (Z k l)
  plan : ∀ i, Tripod d (f ∘ q i) (Z i) ∨ Parallel d (f ∘ q i) (Z i) ∨ Flanked d (f ∘ q i) (Z i)

end GroupOptimization.DeltaModularIP.Shared.Mark

end

/-! # Runs of positions in homogeneous triples

Orient the homogeneous family so that the middle entries increase.
Each adjacent pair is then globally separated or occurs in runs in
this order. If both pairs form runs, three indices witness a run of
whole triples.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Mark.Zoning

open Function

variable {s p d m n : ℕ} {f : Fin p → Fin 3 → ℕ}

def Apart (f : Fin p → Fin 3 → ℕ) (a b : Fin 3) : Prop :=
  ∀ i j, f i a < f j b

def Run (f : Fin p → Fin 3 → ℕ) (a b : Fin 3) : Prop :=
  ∀ ⦃i j⦄, i < j → f i b < f j a

theorem restrict (h : Positions p d m f) {q : Fin s → Fin p} (inj : Injective q) :
    Positions s d m (f ∘ q) := by
  refine ⟨h.degree,fun i ↦ h.sorted _,fun i ↦ h.onLine _,fun i ↦ h.hub _,?_⟩
  intro i j k l line eq
  have same := h.unique (q i) j (q k) l line eq
  exact Prod.ext (inj (congrArg Prod.fst same)) (show j = l from congrArg Prod.snd same)

theorem distinct (h : Positions p d m f) {i j : Fin p} (ne : i ≠ j)
    {a : Fin 3} (active : a.val < d) (b : Fin 3) : f i a ≠ f j b :=
  fun eq ↦ ne (congrArg Prod.fst (h.unique i a j b (h.onLine i a active) eq))

theorem reverse (h : Positions p d m f) (same : Consistent f) :
    Consistent (fun i : Fin p ↦ f i.rev) := by
  intro i j k l ij kl a b
  dsimp only
  by_cases line : a.val < d
  · have ji := Fin.rev_lt_rev.mpr ij
    have lk := Fin.rev_lt_rev.mpr kl
    have := distinct h ji.ne.symm line b
    have := distinct h lk.ne.symm line b
    have := same _ _ _ _ ji lk b a
    omega
  have bound (t) : f t b ≤ m := by
    by_cases hb : b.val < d
    · exact (h.onLine t b hb).le
    exact (h.hub t b (by omega)).le
  rw [h.hub _ a (by omega),h.hub _ a (by omega)]
  simp [not_lt.mpr (bound _)]

theorem orient {g : Fin s → Fin 3 → ℕ} (h : Positions s d m g)
    {q : Fin p → Fin s} (inj : Injective q) (same : Consistent (g ∘ q)) :
    ∃ r : Fin p → Fin s, Injective r ∧ Consistent (g ∘ r) ∧
      StrictMono (fun i ↦ g (r i) 1) := by
  by_cases up : ∃ i j, i < j ∧ g (q i) 1 < g (q j) 1
  · obtain ⟨i,j,ij,lt⟩ := up
    exact ⟨q,inj,same,fun _ _ ab ↦ (same _ _ _ _ ij ab 1 1).mp lt⟩
  have pos := restrict h inj
  refine ⟨fun i ↦ q i.rev,inj.comp Fin.rev_injective,reverse pos same,?_⟩
  intro i j ij
  have ji := Fin.rev_lt_rev.mpr ij
  have active : (1 : Fin 3).val < d := by have := h.degree; omega
  exact lt_of_le_of_ne (not_lt.mp fun lt ↦ up ⟨_,_,ji,lt⟩)
    (distinct pos ji.ne.symm active 1)

theorem classify (h : Positions p d m f) (same : Consistent f)
    (up : StrictMono (fun i ↦ f i 1)) {a b : Fin 3}
    (ab : a < b) (lo : a ≤ 1) (hi : 1 ≤ b) : Apart f a b ∨ Run f a b := by
  by_cases apart : Apart f a b
  · exact .inl apart
  unfold Apart at apart
  push Not at apart
  obtain ⟨i,j,le⟩ := apart
  have active : a.val < d := by have := h.degree; omega
  have lt : f j b < f i a := lt_of_le_of_ne le fun eq ↦
    ab.ne (congrArg Prod.snd (h.unique i a j b (h.onLine i a active) eq.symm))
  have ji : j < i := up.lt_iff_lt.mp
    (lt_of_le_of_lt ((h.sorted j).monotone hi) (lt_of_lt_of_le lt ((h.sorted i).monotone lo)))
  exact .inr fun _ _ kl ↦ (same _ _ _ _ ji kl b a).mp lt

def idx (i : Fin n) (j : Fin 3) : Fin (n * 3) := ⟨i.val * 3 + j.val,by omega⟩

theorem idx_inj : Injective (uncurry (@idx n)) := by
  rintro ⟨i,j⟩ ⟨k,l⟩ eq
  have val : i.val * 3 + j.val = k.val * 3 + l.val := congrArg Fin.val eq
  exact Prod.ext (show i = k by omega) (show j = l by omega)

theorem idx_lt {i k : Fin n} (ik : i < k) (j l : Fin 3) : idx i j < idx k l := by
  change i.val * 3 + j.val < k.val * 3 + l.val
  omega

theorem idx_mono (i : Fin n) : StrictMono (idx i) := by
  intro j l h
  change i.val * 3 + j.val < i.val * 3 + l.val
  omega

variable {g : Fin (n * 3) → Fin 3 → ℕ}

theorem combine (hn : 1 ≤ n) (same : Consistent g) (a : Run g 0 1) (b : Run g 1 2) :
    Run g 0 2 := by
  let i : Fin n := ⟨0,hn⟩
  have first := idx_mono i (by decide : (0 : Fin 3) < 1)
  have last := idx_mono i (by decide : (1 : Fin 3) < 2)
  exact fun _ _ lt ↦ (same _ _ _ _ (first.trans last) lt 2 0).mp ((b first).trans (a last))

theorem degree_three (hn : 1 ≤ n) (h : Positions (n * 3) d m g) (b : Run g 1 2) :
    d = 3 := by
  rcases h.degree with rfl | hd
  · let i : Fin n := ⟨0,hn⟩
    have lt := b (idx_mono i (by decide : (0 : Fin 3) < 1))
    rw [h.hub _ 2 (by decide)] at lt
    exact ((h.onLine _ 1 (by decide)).not_ge lt.le).elim
  exact hd

end GroupOptimization.DeltaModularIP.Shared.Mark.Zoning

/-! # Disjoint intervals for groups of three successive marks

The two endpoints witnessing membership in a band can come from any of
the three marks. Cutting the band off at m makes the sentinel band empty.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Mark.Zoning

variable {n d m : ℕ} {f : Fin (n * 3) → Fin 3 → ℕ} {i k : Fin n} {a b c t : Fin 3}

def band (f : Fin (n * 3) → Fin 3 → ℕ) (m : ℕ) (a b : Fin 3) (i : Fin n) : Set ℕ :=
  {x | x < m ∧ ∃ j l, f (idx i j) a ≤ x ∧ x ≤ f (idx i l) b}

theorem interval : Interval m (band f m a b i) := by
  refine ⟨fun _ h ↦ h.1,?_⟩
  rintro x ⟨_,j,_,left,_⟩ y ⟨small,_,l,_,right⟩ z xz zy
  exact ⟨zy.trans_lt small,j,l,left.trans xz,zy.trans right⟩

theorem contains (h : Positions (n * 3) d m f) (lo : a ≤ c) (hi : c ≤ b)
    (line : c.val < d) (i : Fin n) (j : Fin 3) : f (idx i j) c ∈ band f m a b i :=
  ⟨h.onLine _ _ line,j,j,(h.sorted _).monotone lo,(h.sorted _).monotone hi⟩

theorem separated (h : Apart f b c) :
    Disjoint (band f m a b i) (band f m c t k) := by
  apply Set.disjoint_left.mpr
  rintro x ⟨_,_,j,_,right⟩ ⟨_,l,_,left,_⟩
  exact (h (idx i j) (idx k l)).not_ge (left.trans right)

theorem runs (h : Run f a b) (ne : i ≠ k) :
    Disjoint (band f m a b i) (band f m a b k) := by
  apply Set.disjoint_left.mpr
  rintro x ⟨_,j,l,xj,xl⟩ ⟨_,p,q,xp,xq⟩
  rcases lt_or_gt_of_ne ne with ik | ki
  · exact (h (idx_lt ik l p)).not_ge (xp.trans xl)
  exact (h (idx_lt ki q j)).not_ge (xj.trans xq)

theorem singles (h : Positions (n * 3) d m f) (same : Consistent f) (a : Fin 3)
    (ne : i ≠ k) : Disjoint (band f m a a i) (band f m a a k) := by
  have ordered {u v : Fin n} (uv : u < v) :
      Disjoint (band f m a a u) (band f m a a v) := by
    apply Set.disjoint_left.mpr
    rintro x ⟨small,j,l,xj,xl⟩ ⟨_,p,q,xp,xq⟩
    have act : a.val < d := by
      by_contra! no
      rw [h.hub _ a no] at xj
      omega
    have lower := lt_of_le_of_ne (xj.trans xq) (distinct h (idx_lt uv j q).ne act a)
    exact ((same _ _ _ _ (idx_lt uv j q) (idx_lt uv l p) a a).mp lower).not_ge (xp.trans xl)
  exact (lt_or_gt_of_ne ne).elim ordered fun ki ↦ (ordered ki).symm

theorem empty_interval : Interval m ∅ :=
  ⟨Set.empty_subset _,fun _ hx ↦ hx.elim⟩

/-- Append an empty third zone when at most two bands are needed. -/
theorem pairwise {U V : Fin n → Set ℕ}
    (left : ∀ ⦃i k⦄, i ≠ k → Disjoint (U i) (U k))
    (right : ∀ ⦃i k⦄, i ≠ k → Disjoint (V i) (V k))
    (apart : ∀ i k, Disjoint (U i) (V k))
    (i : Fin n) (j : Fin 3) (k : Fin n) (l : Fin 3) (ne : (i,j) ≠ (k,l)) :
    Disjoint (![U i,V i,∅] j) (![U k,V k,∅] l) := by
  fin_cases j <;> fin_cases l
  · exact left (fun eq ↦ ne (Prod.ext eq rfl))
  · exact apart i k
  · exact Set.disjoint_empty _
  · exact (apart k i).symm
  · exact right (fun eq ↦ ne (Prod.ext eq rfl))
  · exact Set.disjoint_empty _
  all_goals exact Set.empty_disjoint _

end GroupOptimization.DeltaModularIP.Shared.Mark.Zoning

/-! # Tripod, parallel, and flanked zone plans -/

namespace GroupOptimization.DeltaModularIP.Shared.Mark

namespace Zoning

variable {n d m : ℕ} {f : Fin (n * 3) → Fin 3 → ℕ}

theorem parallel (h : Positions (n * 3) d m f) (same : Consistent f)
    (first : Apart f 0 1) (last : Apart f 1 2) :
    ∃ Z, Zones f d m n idx Z := by
  have apart {a b : Fin 3} (ab : a < b) : Apart f a b := by
    have all : (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 2) ∨ (a = 0 ∧ b = 2) := by omega
    rcases all with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact first
    · exact last
    exact fun i j ↦ (first i j).trans (last j j)
  refine ⟨fun i j ↦ band f m j j i,idx_inj,fun _ _ ↦ interval,?_,?_⟩
  · intro i j k l ne
    rcases lt_trichotomy j l with jl | rfl | lj
    · exact separated (apart jl)
    · exact singles h same j (fun eq ↦ ne (Prod.ext eq rfl))
    exact (separated (apart lj)).symm
  exact fun i ↦ Or.inr (Or.inl fun j _ line ↦ contains h le_rfl le_rfl line i j)

theorem flanked (h : Positions (n * 3) d m f) (same : Consistent f)
    (a b c : Fin 3) (ab : a < b) (ac : a ≠ c) (bc : b ≠ c) (line : b.val < d)
    (run : Run f a b) (apart : Apart f b c ∨ Apart f c a) :
    ∃ Z, Zones f d m n idx Z := by
  let U := band f m a b
  let V := band f m c c
  have dis (i k : Fin n) : Disjoint (U i) (V k) := by
    rcases apart with right | left
    · exact separated right
    exact (separated left).symm
  refine ⟨fun i ↦ ![U i,V i,∅],idx_inj,?_,pairwise (fun _ _ ↦ runs run)
    (fun _ _ ↦ singles h same c) dis,?_⟩
  · intro i j
    fin_cases j
    · exact interval
    · exact interval
    exact empty_interval
  intro i
  refine Or.inr (Or.inr ⟨a,b,c,ab,ac,bc,line,run (idx_mono i (by decide : (0 : Fin 3) < 1)),
    run (idx_mono i (by decide : (1 : Fin 3) < 2)),?_,?_⟩)
  · exact fun j ↦ ⟨contains h le_rfl ab.le (by omega) i j,contains h ab.le le_rfl line i j⟩
  exact fun small j ↦ contains h le_rfl le_rfl small i j

theorem tripod (h : Positions (n * 3) d m f) (degree : d = 3) (run : Run f 0 2) :
    ∃ Z, Zones f d m n idx Z := by
  let U := band f m 0 2
  refine ⟨fun i ↦ ![U i,∅,∅],idx_inj,?_,pairwise (U := U) (V := fun _ ↦ ∅)
    (fun _ _ ↦ runs run) (fun _ _ _ ↦ Set.disjoint_empty _) (fun _ _ ↦ Set.disjoint_empty _),?_⟩
  · intro i j
    fin_cases j
    · exact interval
    · exact empty_interval
    exact empty_interval
  intro i
  refine .inl ⟨degree,fun j ↦ ?_⟩
  exact contains h (show (0 : Fin 3) ≤ j by omega) (show j ≤ 2 by omega) (by omega) i 1

theorem plan (hn : 1 ≤ n) (h : Positions (n * 3) d m f) (same : Consistent f)
    (up : StrictMono (fun i ↦ f i 1)) : ∃ Z, Zones f d m n idx Z := by
  have first := classify h same up (by decide : (0 : Fin 3) < 1) (by decide) le_rfl
  have last := classify h same up (by decide : (1 : Fin 3) < 2) le_rfl (by decide)
  rcases first with a | a <;> rcases last with b | b
  · exact parallel h same a b
  · have := degree_three hn h b
    exact flanked h same 1 2 0 (by decide) (by decide) (by decide) (by omega) b (.inr a)
  · have := h.degree
    exact flanked h same 0 1 2 (by decide) (by decide) (by decide) (by omega) a (.inl b)
  exact tripod h (degree_three hn h b) (combine hn same a b)

end Zoning

theorem findZones :
    open Finset Matrix Module Binary Function Block Wing in
    open scoped Classical in
    ∀ (n : ℕ), 1 ≤ n → ∃ s : ℕ, 3 ≤ s ∧
      ∀ (d m : ℕ) (f : Fin s → Fin 3 → ℕ), Positions s d m f →
        ∃ q Z, Zones f d m n q Z := by
  intro n hn
  obtain ⟨s,large,choose⟩ := selectOrder (n * 3)
  refine ⟨s,large,fun d m f h ↦ ?_⟩
  obtain ⟨q,incr,same⟩ := choose f
  obtain ⟨r,inj,pattern,up⟩ := Zoning.orient h incr.injective same
  obtain ⟨Z,zones⟩ := Zoning.plan hn (Zoning.restrict h inj) pattern up
  exact ⟨fun i j ↦ r (Zoning.idx i j),Z,inj.comp zones.inj,zones.interval,zones.sep,zones.plan⟩

end GroupOptimization.DeltaModularIP.Shared.Mark

/-! # Connected sites for contracting a family of six-edge configurations -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Mark

open Finset Matrix Module Binary Function Block Wing
open scoped Classical

variable {ι C V : Type} {n : ℕ}

abbrev Site := Fin 3 ⊕ Bool

def across (G : Ends ι V) (i : ι) (A B : Set V) : Prop :=
  ∃ x ∈ A, ∃ y ∈ B, Meets G i x y

def Reads (G : Ends ι V) (e : Fin 3 → ι) (S : Site → Set V) (star outside : Bool) : Prop :=
  if star then ∀ j, across G (e j) (S (.inl j)) (S (.inr outside))
  else across G (e 0) (S (.inl 0)) (S (.inl 1)) ∧
       across G (e 1) (S (.inl 0)) (S (.inl 2)) ∧
       across G (e 2) (S (.inl 1)) (S (.inl 2))

structure Sites (G : Ends ι V) (W : Set V) (S : Fin n → Site → Set V) : Prop where
  small : W.Subsingleton
  joined : ∀ i j, Joined G Set.univ (S i j)
  apart : ∀ i j k, j ≠ k → Disjoint (S i j) (S i k)
  share : ∀ i i' j k, i ≠ i' → S i j ∩ S i' k ⊆ W

end GroupOptimization.DeltaModularIP.Shared.Mark

end

/-! # Potentials on connected sites

Pinning the internal edges makes the potential constant on each site.
Conversely, a common shift in each group makes the assigned potentials
agree at the possible shared vertex, so they extend to all vertices.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Mark.Contraction

open scoped Classical

variable {ι V : Type} {n : ℕ} {G : Ends ι V} {W : Set V} {S : Fin n → Site → Set V}

def pins (G : Ends ι V) (S : Fin n → Site → Set V) : Set ι :=
  {t | ∃ i j, G.tail t ∈ S i j ∧ G.head t ∈ S i j}

theorem constant (h : Sites G W S) {v : V → ZMod 2}
    (zero : ∀ t ∈ pins G S, G.diff v t = 0) (i : Fin n) (j : Site) :
    ∃ a, ∀ w ∈ S i j, v w = a := by
  by_cases ne : (S i j).Nonempty
  · obtain ⟨u,hu⟩ := ne
    refine ⟨v u,h.joined i j (fun w ↦ v w = v u) ?_ u hu rfl⟩
    rintro x hx y hy ⟨t,_,⟨tx,ty⟩|⟨ty,tx⟩⟩ eq
    · have mem : t ∈ pins G S := ⟨i,j,tx.symm ▸ hx,ty.symm ▸ hy⟩
      have same : v (G.head t) = v (G.tail t) := sub_eq_zero.mp (zero t mem)
      rw [ty,tx] at same
      exact same.trans eq
    have mem : t ∈ pins G S := ⟨i,j,ty.symm ▸ hy,tx.symm ▸ hx⟩
    have same : v (G.head t) = v (G.tail t) := sub_eq_zero.mp (zero t mem)
    rw [tx,ty] at same
    exact same.symm.trans eq
  exact ⟨0,fun w hw ↦ (ne ⟨w,hw⟩).elim⟩

theorem shift (h : Sites G W S) (q : Fin n → Site → ZMod 2) (i : Fin n) :
    ∃ k, ∀ j, ∀ w ∈ S i j, w ∈ W → q i j + k = 0 := by
  by_cases meets : ∃ j, ∃ w ∈ S i j, w ∈ W
  · obtain ⟨j,w,hw,old⟩ := meets
    refine ⟨-q i j,fun t u hu mem ↦ ?_⟩
    have same : w = u := h.small old mem
    have eq : j = t := by_contra fun ne ↦
      Set.disjoint_left.mp (h.apart i j t ne) hw (same.symm ▸ hu)
    rw [← eq,add_neg_cancel]
  exact ⟨0,fun j w hw old ↦ (meets ⟨j,w,hw,old⟩).elim⟩

theorem extend (h : Sites G W S) (q : Fin n → Site → ZMod 2) :
    ∃ (v : V → ZMod 2) (k : Fin n → ZMod 2),
      (∀ t ∈ pins G S, G.diff v t = 0) ∧ ∀ i j, ∀ w ∈ S i j, v w = q i j + k i := by
  choose k zero using shift h q
  have values (w : V) : ∃ a, ∀ i j, w ∈ S i j → a = q i j + k i := by
    by_cases used : ∃ i j, w ∈ S i j
    · obtain ⟨i,j,hw⟩ := used
      refine ⟨q i j + k i,fun l t ht ↦ ?_⟩
      by_cases same : i = l
      · subst l
        have eq : j = t := by_contra fun ne ↦ Set.disjoint_left.mp (h.apart i j t ne) hw ht
        rw [eq]
      have old := h.share i l j t same ⟨hw,ht⟩
      rw [zero i j w hw old,zero l t w ht old]
    exact ⟨0,fun i j hw ↦ (used ⟨i,j,hw⟩).elim⟩
  choose v val using values
  refine ⟨v,k,?_,fun i j w ↦ val w i j⟩
  rintro t ⟨i,j,tail,head⟩
  exact sub_eq_zero.mpr ((val _ i j head).trans (val _ i j tail).symm)

end GroupOptimization.DeltaModularIP.Shared.Mark.Contraction

/-! # A single group of three marks and the connected sets available to it -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Mark

open Finset Matrix Module Binary Function Block Wing
open scoped Classical

variable {ι V : Type}

def LinkSets (G : Ends ι V) (E : Set ι) (A B : Set V) : Prop :=
  ∃ x ∈ A, ∃ y ∈ B, Near G E x y

def CliqueThree (G : Ends ι V) (E : Set ι) (X : Fin 3 → Set V) : Prop :=
  ∀ j k, j ≠ k → LinkSets G E (X j) (X k)

def CenterThree (G : Ends ι V) (E : Set ι) (X : Fin 3 → Set V) (U : Set V) : Prop :=
  ∀ j, LinkSets G E (X j) U

def track {m : ℕ} (l : Fin m → V) (I : Set ℕ) : Set V :=
  {v | ∃ j : Fin m, j.val ∈ I ∧ l j = v}

/-- Mark 1 is the target. The flanking marks 0 and 2 may be used by
the exterior. E excludes the target labels of all groups. -/
structure Stage (G : Ends ι V) (E : Set ι) (d m : ℕ) (l : Fin m → V)
    (W R : Set V) (A : Fin 3 → Fin 3 → Set V) (g : Fin 3 → Fin 3 → ℕ)
    (Z : Fin 3 → Set ℕ) : Prop where
  pos : Positions 3 d m g
  line : Line G E l
  small : W.Subsingleton
  interval : ∀ j, Interval m (Z j)
  distinct : ∀ j k, j ≠ k → Disjoint (Z j) (Z k)
  room : ∀ j, track l (Z j) ⊆ R
  arms : ∀ i j, A i j ⊆ R
  joined : ∀ i j, Joined G E (A i j)
  free : ∀ i j, Disjoint (A i j) (Set.range l)
  sep : ∀ i j k h, (i,j) ≠ (k,h) → A i j ∩ A k h ⊆ W
  clear : ∀ i j, j.val < d → Disjoint (A i j) W
  common : ∀ i j, d ≤ j.val → W.Nonempty ∧ W ⊆ A i j
  endEdge : ∀ i j (h : j.val < d), ∃ v ∈ A i j,
    Near G E v (l ⟨g i j, pos.onLine i j h⟩)
  helper : ∀ i, i ≠ 1 → CliqueThree G E (A i) ∨
    ∃ U, U ⊆ R ∧ Joined G E U ∧ Disjoint U (Set.range l) ∧
      (∀ j k, Disjoint U (A j k)) ∧ CenterThree G E (A i) U

def Configuration (G : Ends ι V) (E : Set ι) (R : Set V) (B : Fin 3 → Set V) : Prop :=
  ∃ X : Fin 3 → Set V, (∀ j, B j ⊆ X j ∧ X j ⊆ R ∧ Joined G E (X j)) ∧
    (∀ j k, j ≠ k → Disjoint (X j) (X k)) ∧
    (CliqueThree G E X ∨ ∃ U, U ⊆ R ∧ Joined G E U ∧
      (∀ j, Disjoint U (X j)) ∧ CenterThree G E X U)

end GroupOptimization.DeltaModularIP.Shared.Mark

end

/-! # Binary representations with the original column labels

Number the labels temporarily to apply the binary cut and dual kernel
identity. On returning to the original labels each graphic representation
has precisely the binary differences of vertex potentials as its row space.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Mark.Classification

open Matrix Set BinaryMatroids GraphicMatroids
open scoped Classical

variable {ι : Type} {r s : ℕ} {M : Matroid ι}
    {A : Matrix (Fin r) ι (ZMod 2)} {B : Matrix (Fin s) ι (ZMod 2)}

theorem relabel {κ : Type} (q : κ ≃ ι) (ground : M.E = univ) (rep : Represents A M) :
    Represents (A.submatrix id q) (M.mapEquiv q.symm) := by
  intro X _
  rw [Matroid.mapEquiv_indep_iff,Equiv.symm_symm,rep _ (ground.symm ▸ subset_univ _)]
  exact (linearIndepOn_equiv q).symm

variable [Fintype ι]

theorem cut_eq_kernel (ground : M.E = univ) (rep : Represents A M)
    (opp : Represents B M.dual) :
    LinearMap.range A.vecMulLinear = LinearMap.ker B.mulVecLin := by
  let q := (Fintype.equivFin ι).symm
  have hg : (M.mapEquiv q.symm).E = univ := by
    rw [Matroid.mapEquiv_ground_eq,ground,image_univ,q.symm.surjective.range_eq]
  have hb := relabel q (show M.dual.E = univ from ground) opp
  rw [← show (M.mapEquiv q.symm).dual = M.dual.mapEquiv q.symm from
    Matroid.map_dual (hf := q.symm.injective.injOn)] at hb
  have eq := binary_cut_eq_dual_kernel hg (relabel q ground rep) hb
  ext x
  have test : x ∘ q ∈ LinearMap.range (A.submatrix id q).vecMulLinear ↔
      x ∈ LinearMap.ker B.mulVecLin := by
    rw [eq,LinearMap.mem_ker,LinearMap.mem_ker,mulVecLin_apply,mulVecLin_apply,
      submatrix_mulVec_equiv,Function.comp_assoc,Equiv.self_comp_symm,Function.comp_id]
    rfl
  rw [← test]
  constructor
  · rintro ⟨u,rfl⟩
    exact ⟨u,rfl⟩
  rintro ⟨u,hu⟩
  refine ⟨u,?_⟩
  funext j
  obtain ⟨i,rfl⟩ := q.surjective j
  exact congrFun hu i

/-- Two binary representations of the same full-ground matroid have
identical labelled row spaces, even with redundant rows. -/
theorem same_rows (ground : M.E = univ) (rep : Represents A M)
    (rep' : Represents B M) :
    LinearMap.range A.vecMulLinear = LinearMap.range B.vecMulLinear := by
  obtain ⟨_,_,opp⟩ := binary_dual (M := M) ⟨r,A,rep⟩
  exact (cut_eq_kernel ground rep opp).trans (cut_eq_kernel ground rep' opp).symm

theorem endpoint_matrix (ground : M.E = univ) (graphic : Graphic M) :
    ∃ (v : ℕ) (G : Ends ι (Fin v)) (D : Matrix (Fin v) ι (ZMod 2)),
      Represents D M ∧ LinearMap.range D.vecMulLinear = tension G := by
  obtain ⟨v,D,rep,ends⟩ := (graphic_iff_endpoint_rep M).mp graphic
  choose a b hab using fun j ↦ ends j (ground.symm ▸ mem_univ _)
  let G : Ends ι (Fin v) := ⟨a,b⟩
  have eq : D.vecMulLinear = G.diff := by
    apply LinearMap.ext
    intro t
    funext j
    change t ⬝ᵥ D.col j = t (b j) - t (a j)
    rw [hab j]
    simp only [dotProduct,endCol,mul_sub,Finset.sum_sub_distrib,mul_ite]
    simp
  exact ⟨v,G,D,rep,congrArg LinearMap.range eq⟩

end GroupOptimization.DeltaModularIP.Shared.Mark.Classification

/-! # From binary cut order to Seymour's exceptional-minor theorem

The projection rank is the rank of the same set of matroid columns.
Internal four-connectivity therefore excludes the separation induced by
an R12 minor. The size bound excludes R10 itself.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Mark.Classification

open Matrix Module Set BinaryMatroids GraphicMatroids
open scoped Classical

variable {ι : Type} [Fintype ι] {r : ℕ} {M : Matroid ι}
    {A : Matrix (Fin r) ι (ZMod 2)}

theorem projection_rank (rep : Represents A M) {S : Set ι} (hs : S ⊆ M.E) :
    BinaryMatroids.rank M S = finrank (ZMod 2)
      (Binary.project (Submodule.span (ZMod 2) (range A.row)) S) := by
  let D := A.submatrix id (Subtype.val : S → ι)
  rw [rank_columns rep hs,image_eq_range A.col S,Binary.project,Submodule.map_span,
    ← range_comp]
  change finrank (ZMod 2) (Submodule.span (ZMod 2) (range D.col)) =
    finrank (ZMod 2) (Submodule.span (ZMod 2) (range D.row))
  rw [← D.rank_eq_finrank_span_cols,← D.rank_eq_finrank_span_row]

theorem connectivity_eq (ground : M.E = univ) (rep : Represents A M) (S : Set ι) :
    connectivity M S =
      Binary.cutOrder (Submodule.span (ZMod 2) (range A.row)) S := by
  have all (X : Set ι) : X ⊆ M.E := by rw [ground]; exact subset_univ _
  rw [connectivity,ground,← compl_eq_univ_sdiff,projection_rank rep (all S),
    projection_rank rep (all Sᶜ),rank_columns rep (all univ),image_univ,
    ← A.rank_eq_finrank_span_cols,A.rank_eq_finrank_span_row]
  rfl

theorem three (ground : M.E = univ) (rep : Represents A M)
    (conn : InternalFour (Submodule.span (ZMod 2) (range A.row))) :
    KConnected 3 M := by
  rintro k hk S ⟨_,hs,ht,cut⟩
  have low := (conn.2 S).1
  rw [Nat.card_coe_set_eq,Nat.card_coe_set_eq] at low
  rw [ground,← compl_eq_univ_sdiff] at ht
  rw [connectivity_eq ground rep] at cut
  omega

theorem no_ten (ground : M.E = univ) (large : 11 ≤ Fintype.card ι) :
    ¬ Decomposition.IsR10Copy M := by
  rintro ⟨R,l,hR,rfl⟩
  have size := congrArg Set.ncard ground
  rw [Matroid.mapEmbedding_ground_eq,hR.1,image_univ,ncard_range_of_injective l.injective,
    Nat.card_fin,ncard_univ,Nat.card_eq_fintype_card] at size
  omega

theorem alternatives (ground : M.E = univ) (rep : Represents A M)
    (reg : BinaryMatroids.Regular M)
    (conn : InternalFour (Submodule.span (ZMod 2) (range A.row)))
    (large : 11 ≤ Fintype.card ι) : Graphic M ∨ Cographic M := by
  have hc := three ground rep conn
  by_contra! h
  obtain ⟨R,l,hR,minor⟩ :=
    Decomposition.main.1 ι M reg hc h.1 h.2 (no_ten ground large)
  obtain ⟨S,sep,hs,ht,_⟩ := SporadicMatroids.main.2 ι M R l reg hc hR minor
  rw [ground,← compl_eq_univ_sdiff] at ht
  have low := (conn.2 S).2
  rw [Nat.card_coe_set_eq,Nat.card_coe_set_eq] at low
  have cut := sep.2
  rw [connectivity_eq ground rep] at cut
  have := low hs ht
  omega

end GroupOptimization.DeltaModularIP.Shared.Mark.Classification

/-! # Classification of large internally four-connected regular spaces -/

namespace GroupOptimization.DeltaModularIP.Shared.Mark

open Classification BinaryMatroids

theorem classify :
    open Finset Matrix Module Binary Function Block Wing in
    open scoped Classical in
    ∀ {ι : Type} [Fintype ι] (B : Submodule (ZMod 2) (ι → ZMod 2)),
      Regular B → InternalFour B → 11 ≤ Fintype.card ι →
      ∃ (v : ℕ) (G : Ends ι (Fin v)), B = tension G ∨ dual B = tension G := by
  intro ι _ U reg conn large
  obtain ⟨r,T,tu,rfl⟩ := reg
  let A := T.map (Int.castRingHom (ZMod 2))
  obtain ⟨M,⟨ground,rep⟩,_⟩ := exists_column_matroid A Set.univ
  have regular : BinaryMatroids.Regular M := ⟨r,T,tu,(tuReduction r T tu M).mpr rep⟩
  rcases alternatives ground rep regular conn large with h | h
  · obtain ⟨v,G,D,hd,eq⟩ := endpoint_matrix ground h
    have rows : Binary.rowSpace T = LinearMap.range A.vecMulLinear :=
      SetLike.ext fun _ ↦ Triangular.mem_rowSpace_iff
    exact ⟨v,G,.inl (rows.trans ((same_rows ground rep hd).trans eq))⟩
  have hg : M.dual.E = Set.univ := ground
  obtain ⟨v,G,D,hd,eq⟩ := endpoint_matrix hg h
  have cycles : Binary.dual (Binary.rowSpace T) = LinearMap.ker A.mulVecLin :=
    SetLike.ext fun _ ↦ Triangular.cycle_iff
  have opp : Represents A M.dual.dual := by rwa [Matroid.dual_dual]
  exact ⟨v,G,.inr (cycles.trans ((cut_eq_kernel hg hd opp).symm.trans eq))⟩

end GroupOptimization.DeltaModularIP.Shared.Mark

/-! # Assembling the groups while retaining the original marked edges -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Mark

open Finset Matrix Module Binary Function Block Wing
open scoped Classical

variable {ι C V : Type} {n : ℕ}

structure Rooms (G : Ends ι V) (e : C → Fin 3 → ι) (a : C → Fin 3 → V)
    (τ : Fin n → C) (W : Set V) (R : Fin n → Set V) : Prop where
  inj : Injective τ
  small : W.Subsingleton
  share : ∀ i j, i ≠ j → R i ∩ R j ⊆ W
  clear : ∀ i u, IsStar G (e (τ i)) u (a (τ i)) → ∀ j, u ∉ R j
  config : ∀ i, Configuration G (off e τ) (R i) (fun j ↦ {a (τ i) j})

end GroupOptimization.DeltaModularIP.Shared.Mark

end

/-! # Bounding the cut order by differences of boundary potentials

Subtracting the common boundary potential allows the potential on a
shore to be extended by zero. Thus the projection modulo the section
needs at most one difference per boundary vertex other than a reference.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Mark

open Binary Module
open scoped Classical

namespace RankBoundary

variable {ι V : Type} (G : Ends ι V) (S : Set ι)

theorem supported (v : V → ZMod 2) (c : ZMod 2) (constant : ∀ a ∈ border G S, v a = c) :
    restrictCoords (ZMod 2) S (G.diff v) ∈ sectionSpace (tension G) S := by
  let w := (touches G S).indicator (fun a ↦ v a - c)
  have onS (i : ι) (hi : i ∈ S) (a : V) (ha : Incident G i a) : w a = v a - c :=
    Set.indicator_of_mem (show a ∈ touches G S from ⟨i,hi,ha⟩) _
  have offS (i : ι) (hi : i ∈ Sᶜ) (a : V) (ha : Incident G i a) : w a = 0 := by
    by_cases mem : a ∈ touches G S
    · rw [show w a = v a - c from Set.indicator_of_mem mem _,constant a ⟨mem,i,hi,ha⟩,sub_self]
    exact Set.indicator_of_notMem mem _
  refine mem_sectionSpace.mpr ⟨G.diff w,⟨w,rfl⟩,?_,?_⟩
  · funext i
    change w (G.head i) - w (G.tail i) = 0
    rw [offS i i.property _ (.inr rfl),offS i i.property _ (.inl rfl),sub_self]
  funext i
  change w (G.head i) - w (G.tail i) = v (G.head i) - v (G.tail i)
  rw [onS i i.property _ (.inr rfl),onS i i.property _ (.inl rfl),sub_sub_sub_cancel_right]

theorem bound [Fintype ι] [Fintype V] {κ : Type} [Fintype κ]
    (m : (V → ZMod 2) →ₗ[ZMod 2] (κ → ZMod 2))
    (constant : ∀ v, m v = 0 → ∃ c, ∀ a ∈ border G S, v a = c) :
    cutOrder (tension G) S ≤ Fintype.card κ := by
  let f := (restrictCoords (ZMod 2) S).comp G.diff
  have image : LinearMap.range f = project (tension G) S := by
    rw [project,tension,LinearMap.range_comp]
  have sub : (LinearMap.ker m).map f ≤ sectionSpace (tension G) S := by
    rintro _ ⟨v,hv,rfl⟩
    obtain ⟨c,hc⟩ := constant v (LinearMap.mem_ker.mp hv)
    exact supported G S v c hc
  have rank := f.finrank_range_add_finrank_ker
  rw [image] at rank
  have le : finrank (ZMod 2) (LinearMap.range m) ≤ Fintype.card κ := by
    simpa only [finrank_pi] using (LinearMap.range m).finrank_le
  have := Submodule.finrank_mono sub
  have := Submodule.finrank_mono (inf_le_right : LinearMap.ker m ⊓ LinearMap.ker f ≤ _)
  have := finrank_map_add_finrank_inf_ker (LinearMap.ker m) f
  have := m.finrank_range_add_finrank_ker
  have := cutOrder_add_finrank_sectionSpace (tension G) S
  omega

end RankBoundary

theorem boundaryRank :
    open Finset Matrix Function Block Wing in
    ∀ {ι V : Type} [Fintype ι] [Fintype V] (G : Ends ι V) (S : Set ι),
      cutOrder (tension G) S ≤ width G S - 1 := by
  intro ι V _ _ G S
  by_cases nonempty : (border G S).Nonempty
  · obtain ⟨u,hu⟩ := nonempty
    let D := border G S \ {u}
    let m : (V → ZMod 2) →ₗ[ZMod 2] (D → ZMod 2) :=
      { toFun := fun v a ↦ v a - v u
        map_add' := by intro x y; ext; simp; abel
        map_smul' := by intro a v; ext; simp [mul_sub] }
    have size : Fintype.card D = width G S - 1 := by
      rw [← Nat.card_eq_fintype_card,Nat.card_coe_set_eq,Set.ncard_sdiff_singleton_of_mem hu]
      rfl
    rw [← size]
    refine RankBoundary.bound G S m fun v hv ↦ ⟨v u,fun a ha ↦ ?_⟩
    by_cases same : a = u
    · rw [same]
    exact sub_eq_zero.mp (congrFun hv ⟨a,ha,same⟩)
  refine (RankBoundary.bound G S (κ := Fin 0) 0 ?_).trans (by simp)
  exact fun _ _ ↦ ⟨0,fun a ha ↦ (nonempty ⟨a,ha⟩).elim⟩

end GroupOptimization.DeltaModularIP.Shared.Mark
