import GeneralDeltaChallenges.AstraPlanarSlots
import Mathlib.Topology.Instances.Real.Lemmas

/-! # The simultaneous planar constructions (12.5) -/

set_option autoImplicit false
noncomputable section
namespace GroupOptimization.GeneralDeltaIP.Astra.Planar

open FlowScalar ResiduePatterns FlowPrivate Paper.S6.Tables Paper.S6.Planar GroupSFM GroupSFM.Machine
open GroupConstrainedIP
open scoped Classical
namespace Network
variable (D : Data)

abbrev Point := ℝ × ℝ

/-- The open arc is the image of the open parameter interval. -/
def Track (a b : Point) (U : Set Point) :=
  ∃ γ : ℝ → Point, ContinuousOn γ (Set.Icc 0 1) ∧ Set.InjOn γ (Set.Icc 0 1) ∧
    γ 0 = a ∧ γ 1 = b ∧ U = γ '' Set.Ioo 0 1

variable {E V : Type}

structure Drawing (G : Paper.S6.Planar.Graph E V) (f : V → Point) (U : E → Set Point) : Prop where
  vertices : Function.Injective f
  arcs : ∀ e, Track (f (G.t e)) (f (G.h e)) (U e)
  avoids : ∀ e v, f v ∉ U e
  separate : ∀ e e', e ≠ e' → Disjoint (U e) (U e')

/-- A drawing in the upper half-plane with the three terminals ordered on
its boundary line. The open lower half-plane belongs to the outer face. -/
def Outside (G : Paper.S6.Planar.Graph E V) (t : Fin 3 → V) :=
  ∃ f U, Drawing G f U ∧ (∀ v, 0 ≤ (f v).2) ∧ (∀ e, ∀ z ∈ U e, 0 ≤ z.2) ∧
    (∀ i, (f (t i)).2 = 0) ∧ StrictMono fun i ↦ (f (t i)).1

abbrev Site := Fin (3+D.n)
def port (i : Fin 3) : Site D := i.castAdd D.n

def bare : Paper.S6.Planar.Graph (Fin D.a) (Site D) := ⟨D.tail,D.head⟩

def triangle : Paper.S6.Planar.Graph D.Edge (Site D) :=
  ⟨Sum.elim D.tail (port D),Sum.elim D.head (fun i ↦ port D (i+1))⟩

def fixed : Triple := ![-D.base 0,-D.base 0-D.base 1,0]

def inflows [Fintype E] (G : Paper.S6.Planar.Graph E (Site D)) (q : Triple) (x : E → ℤ) :=
  ∀ v, G.balance x v = ∑ i, q i * unit (port D i) v

def full (q : Triple) (x : D.Edge → ℤ) :=
  D.allowed (fixed D) x ∧ inflows D (triangle D) q x

def binary (q : Triple) (x : Fin D.a → ℤ) :=
  (∀ e, Bit (x e)) ∧ inflows D (bare D) q x

def binaryCost (x : Fin D.a → ℤ) := ∑ e, D.c e * x e

abbrev Cell := Fin (D.p+1) × Fin (D.m+1)
abbrev Vertex := Cell D ⊕ Fin 3
abbrev Rim := Fin D.m ⊕ Fin D.p
abbrev Link := D.Edge ⊕ Rim D

def leaf (i : Fin 3) : Vertex D := .inr i

def start (e : Arc D.p D.m) : Cell D := (e.1.castSucc,e.2.1.castSucc)
def stop (e : Arc D.p D.m) : Cell D :=
  let r := e.1
  let a := e.2.1
  ![(r.succ,a.castSucc),(r.castSucc,a.succ),(r.succ,a.succ)] e.2.2

def anchor (i : Fin 3) : Cell D :=
  (⟨D.p-D.cut i,by omega⟩,⟨min (D.cut i-D.p) D.m,by omega⟩)

def first : Rim D → Cell D
  | .inl a => (Fin.last _,a.castSucc)
  | .inr r => (r.castSucc,Fin.last _)
def last : Rim D → Cell D
  | .inl a => (Fin.last _,a.succ)
  | .inr r => (r.succ,Fin.last _)

def corners : Paper.S6.Planar.Graph (Link D) (Vertex D) :=
  ⟨Sum.elim (Sum.elim (Sum.inl ∘ stop D ∘ D.index.symm) (leaf D)) (Sum.inl ∘ first D),
   Sum.elim (Sum.elim (Sum.inl ∘ start D ∘ D.index.symm) (Sum.inl ∘ anchor D)) (Sum.inl ∘ last D)⟩

def lower : Link D → ℤ := Sum.elim (D.lower D.shift) (fun _ ↦ 0)
def upper : Link D → ℤ := Sum.elim (D.upper D.shift) (fun _ ↦ 0)
def costs : Link D → ℤ := Sum.elim (Sum.elim D.c (fun _ ↦ 0)) (fun _ ↦ 0)
def cornerCost (z : Link D → ℤ) := ∑ i, costs D i * z i

def tension (q : Triple) (z : Link D → ℤ) :=
  (lower D ≤ z ∧ z ≤ upper D) ∧ ∃ y, (corners D).gradient y = z ∧
    ∀ i, y (leaf D i) - y (leaf D (i+1)) = q i

/-- Empty minima are represented by the absence of a feasible solution. -/
def minimum (Ω : Finset Triple) (f : Triple → ℤ) (b : Triple)
    (price : (E → ℤ) → ℤ) (F : Triple → (E → ℤ) → Prop) :=
  (∀ q x, F q x → b + q ∈ Ω ∧ f (b + q) - D.K ≤ price x) ∧
    ∀ q, b + q ∈ Ω → ∃ x, F q x ∧ price x = f (b + q) - D.K

structure Correct (ρ : ℕ) (Ω : Finset Triple) (f : Triple → ℤ) : Prop where
  domain : D.base ∈ Ω
  lex : ∀ q ∈ Ω, q 0 ≤ D.base 0 ∧ (q 0 = D.base 0 → q 1 ≤ D.base 1)
  offset : D.K = f D.base
  flow_plane : Outside (triangle D) (port D)
  flow_connected : (triangle D).connected
  flow_loopless : (triangle D).loopless
  flow_size : (triangle D).small ρ
  flow_width : D.width (fixed D)
  flow_cost : minimum D Ω f 0 D.cost (full D)
  tension_plane : Outside (corners D) (leaf D)
  tension_connected : (corners D).connected
  tension_loopless : (corners D).loopless
  tension_size : (corners D).small ρ
  tension_width : ∀ e, 0 ≤ upper D e - lower D e ∧ upper D e - lower D e ≤ 1
  tension_cost : minimum D Ω f 0 (cornerCost D) (tension D)
  only_triangle : ∀ j, (D.tail j ∉ Set.range (port D)) ∨ (D.head j ∉ Set.range (port D))
  binary_cost : minimum D Ω f D.base (binaryCost D) (binary D)

def source (Ω : Finset Triple) (f : Triple → ℤ) (e : Fin Ω.card ≃ Ω) :=
  Value.pair (.pair (.idx 1) (.rat 1))
    (.vec Ω.card fun i ↦ .pair (.integerVector (e i).val) (.pair (.idx 0) (.rat (f (e i).val))))

/-- Machine output uses the row-major decoder above. The same integral
cost vector is used in the full, binary and tension networks. -/
def Realizations : Prop :=
  ∃ (q : ICode) (a b : ℕ), ∀ (Ω : Finset Triple) (f : Triple → ℤ) (e : Fin Ω.card ≃ Ω)
    (ρ : ℕ) (l u : Triple), 1 ≤ ρ → Ω.Nonempty → (∀ x, x ∈ Ω ↔ Box l u x) →
    (∀ i, u i - l i ≤ 2 * ρ) → RootsOn l u f →
    Runs q a b Ω.card (source Ω f e) fun out ↦ ∃ D : Data, out = D.encode ∧ Correct D ρ Ω f

end Network

end GroupOptimization.GeneralDeltaIP.Astra.Planar
