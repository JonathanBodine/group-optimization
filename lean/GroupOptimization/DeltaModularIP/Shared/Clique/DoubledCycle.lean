import GroupOptimization.DeltaModularIP.Shared.Clique.Count
import GroupOptimization.DeltaModularIP.Shared.Relations.GroupChoice
import Mathlib.Combinatorics.Pigeonhole

/-! # Using clique potentials to bound clean sections -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Clique

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations

variable {E M : Type}

/-- Joint space of physical words and their vertex potentials. -/
structure Potentials (U : Space E) (B : Relations.Rel E M) (q : Arc M → E) : Prop where
  columns : B.map (phys E M) = U
  constant : Sum.elim (0 : Bits E) (1 : Bits M) ∈ B
  edges : ∀ x ∈ B, ∀ e : Arc M, x (.inl (q e)) = x (.inr e.val.1) + x (.inr e.val.2)

/-- Repair by restricting row words. On the column side this quotients
by a bounded-dimensional kernel. Pair generation is required after
every choice of pins in the physical labels. -/
def Repair : Prop :=
  ∀ D : ℕ, 2 ≤ D → ∃ b : ℕ, ∀ {E M : Type} [Fintype E] [Fintype M]
    (L : Submodule ℚ (E → ℚ)) (B : Relations.Rel E M) (q : Arc M → E),
    rho L ≤ D → Potentials (modTwo L) B q → B.map (marks E M) = ⊤ →
    ∃ B' : Relations.Rel E M, B' ≤ B ∧ finrank (ZMod 2) B ≤ finrank (ZMod 2) B' + b ∧
      Sum.elim (0 : Bits E) (1 : Bits M) ∈ B' ∧ PairGen (dual B')

end GroupOptimization.DeltaModularIP.Shared.Clique

end

/-! # The spanning case and reversal of pins for a specified clique -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Clique

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Block

variable {E V M : Type} {U W : Space E} {B : Relations.Rel E M} {Q P : Set E}
    {n D b l : ℕ} {q : Edge n → E}

def Specified (U : Space E) (q : Edge n → E) (P : Set E) :=
  Injective q ∧ Disjoint (Set.range q) P ∧ Replication.copies (center U P) q = gradient n

def Total (U : Space E) (q : Edge n → E) := ∀ x ∈ U, (∀ e, x (q e) = 0) → x = 0

def CompleteAt (U : Space E) (q : Edge n → E) :=
  Injective q ∧ Replication.copies U q = gradient n ∧ Total U q

def WithCap [Fintype E] (D : ℕ) (U : Space E) :=
  ∃ L : Submodule ℚ (E → ℚ), rho L ≤ D ∧ modTwo L = U

def Display [Fintype E] (U : Space E) (Q : Set E) (b l : ℕ) :=
  ∃ (C M : Type) (_ : Fintype C) (_ : Fintype M) (tag : E → C)
    (A W : Space E) (f : Bits E →ₗ[ZMod 2] Bits M),
    W ≤ U ∧ distance U W ≤ b ∧ dual W = A ⊓ LinearMap.ker f ∧ Pair.Cells A tag f ∧
      Pair.Marked tag Q l

end GroupOptimization.DeltaModularIP.Shared.Clique

end

/-! # Repair when the complete list spans -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Clique

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Block

variable {E V M : Type} {U W : Space E} {B : Relations.Rel E M} {Q P : Set E}
    {n D b l : ℕ} {q : Edge n → E}

def cuts (a b : E → V) : Bits V →ₗ[ZMod 2] Bits E :=
  LinearMap.pi fun i ↦ (LinearMap.proj (a i) : Bits V →ₗ[ZMod 2] ZMod 2) + LinearMap.proj (b i)

def Graphical (W : Space E) :=
  ∃ (V : Type) (_ : Fintype V) (a b : E → V), W = LinearMap.range (cuts a b)

def Determined (B : Relations.Rel E M) :=
  ∀ x ∈ B, marks E M x = 0 → x = 0

def StartAt (D b : ℕ) :=
  ∀ {E : Type} [Fintype E] (U : Space E) (n : ℕ) (q : Edge n → E),
    WithCap D U → 1 ≤ n → CompleteAt U q → Display U (Set.range q) b 1

end GroupOptimization.DeltaModularIP.Shared.Clique

end

/-! # Restoring a pin at bounded cost -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Clique

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Block

def RepairAt (D b : ℕ) : Prop :=
  ∀ {E M : Type} [Fintype E] [Fintype M]
    (L : Submodule ℚ (E → ℚ)) (B : Relations.Rel E M) (q : Arc M → E),
    rho L ≤ D → Potentials (modTwo L) B q → B.map (marks E M) = ⊤ →
    ∃ B' : Relations.Rel E M, B' ≤ B ∧ finrank (ZMod 2) B ≤ finrank (ZMod 2) B' + b ∧
      Sum.elim (0 : Bits E) (1 : Bits M) ∈ B' ∧ PairGen (dual B')

def Improve (D b l N : ℕ) : Prop :=
  ∀ {E : Type} [Fintype E] (U : Space E) (n : ℕ) (q : Edge n → E) (P : Set E),
    N ≤ n → WithCap D U → Specified U q P →
      Display U (Set.range q) (b+1) l → Display U (Set.range q) b l

def Reconstruction : Prop :=
  ∀ D b, 2 ≤ D → RepairAt D b → ∃ l N, 1 ≤ l ∧ Improve D b l N

end GroupOptimization.DeltaModularIP.Shared.Clique

end

/-! # Bounding the number of retained clique labels in one cell -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Clique

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Block

variable {E V M : Type} {U W : Space E} {B : Relations.Rel E M} {Q P : Set E}
    {n D b l : ℕ} {q : Edge n → E}

def edgeRank (S : Set (Edge n)) := finrank (ZMod 2) (project (gradient n) S)

def limit (b : ℕ) := 2^(b+2)

end GroupOptimization.DeltaModularIP.Shared.Clique

end

/-! # Refining a partition with pair-generated traces -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Clique

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Block

variable {E M C V : Type}

def Independent (A : Space E) (tag : E → C) :=
  ∀ S : Set C, ∀ x ∈ A, (tag ⁻¹' S).indicator x ∈ A

def Refines (t : E → V) (tag : E → C) := ∀ i j, t i = t j → tag i = tag j

def Parents [Fintype E] (U : Space E) {n : ℕ} (q : Edge n → E) (b : ℕ) :=
  ∃ (C M : Type) (_ : Fintype C) (_ : Fintype M) (tag : E → C)
    (A W : Space E) (f : Bits E →ₗ[ZMod 2] Bits M),
    W ≤ U ∧ distance U W ≤ b ∧ dual W = A ⊓ LinearMap.ker f ∧
    4 ≤ Fintype.card M ∧ Independent A tag ∧ Pair.Mapping A f ∧
    ∀ c, b+2 < edgeRank (q ⁻¹' (tag ⁻¹' {c}))ᶜ

def Triangle : Prop :=
  ∀ {E C M : Type} [Fintype E] [Fintype C] [Fintype M]
    (tag : E → C) (A : Space E) (f : Bits E →ₗ[ZMod 2] Bits M),
    4 ≤ Fintype.card M → Independent A tag → Pair.Mapping A f →
    ∃ (J V : Type) (_ : Fintype J) (_ : Fintype V) (t : E → J)
      (B : Space E) (h : Bits E →ₗ[ZMod 2] Bits V),
      Refines t tag ∧ A ⊓ LinearMap.ker f = B ⊓ LinearMap.ker h ∧ Pair.Cells B t h

def Recover : Prop :=
  ∀ D b, 2 ≤ D → RepairAt D b → ∃ N : ℕ, ∀ {E : Type} [Fintype E]
    (U : Space E) (n : ℕ) (q : Edge n → E) (P : Set E), N ≤ n → WithCap D U →
    Specified U q P → Display U (Set.range q) (b+1) (limit b) → Parents U q b

end GroupOptimization.DeltaModularIP.Shared.Clique

end

/-! # Simultaneous nonzero readings on a coordinate component -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Clique

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Block

variable {E : Type}

def ClosedOn (A : Space E) (S : Set E) := ∀ x ∈ A, S.indicator x ∈ A

def Component (A : Space E) (S : Set E) :=
  S.Nonempty ∧ ClosedOn A S ∧ ∀ R ⊆ S, R.Nonempty → ClosedOn A R → R = S

end GroupOptimization.DeltaModularIP.Shared.Clique

end

/-! # Private words and the extra bits in a clique display -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Clique

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Block

variable {E M C : Type} {U W A : Space E} {S P : Set E} {n k b l : ℕ}

/-- The coordinate components are the cells. The private equations are
recorded by their kernel A, before the public readings f and gain bits g. -/
structure SplitDisplay [Fintype E] [Fintype M] (U : Space E) (Q : Set E) (l : ℕ)
    (t : E → E) (A W : Space E) (f : Bits E →ₗ[ZMod 2] Bits M)
    (g : Bits E →ₗ[ZMod 2] Bits (Fin k)) : Prop where
  le : W ≤ U
  dist : distance U W ≤ k
  visible : dual W = A ⊓ LinearMap.ker f
  extra : dual U = dual W ⊓ LinearMap.ker g
  cells : Pair.Cells A t f
  indecomposable : ∀ i, Component A (t ⁻¹' {t i})
  marked : Pair.Marked t Q l

end GroupOptimization.DeltaModularIP.Shared.Clique

end

/-! # Recording the missing equations in the dual

Use coordinates on the image of the larger dual in the quotient by
the smaller dual. Extend the coordinate map to the ambient quotient
and pad unused positions by zero.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Clique

open Module Binary Relations Function

private theorem coordinates (P : Type) [AddCommGroup P] [Module (ZMod 2) P]
    [FiniteDimensional (ZMod 2) P] {k : ℕ} (small : finrank (ZMod 2) P ≤ k) :
    ∃ q : P →ₗ[ZMod 2] Bits (Fin k), Injective q := by
  let m := finrank (ZMod 2) P
  let e : P ≃ₗ[ZMod 2] Bits (Fin m) :=
    LinearEquiv.ofFinrankEq _ _ (by rw [finrank_pi,Fintype.card_fin])
  let q : P →ₗ[ZMod 2] Bits (Fin k) :=
    LinearMap.pi fun i ↦ if h : i.val < m then
      (LinearMap.proj (⟨i.val,h⟩ : Fin m)).comp e.toLinearMap else 0
  refine ⟨q,fun x y eq ↦ e.injective ?_⟩
  funext i
  have atIndex := congrFun eq (Fin.castLE small i)
  simpa [q,i.isLt] using atIndex

theorem gainSplit :
    open Finset Matrix Cap Saturation in
    open scoped Classical in
    open Block in
    ∀ {E : Type} [Fintype E] (U W : Space E) (k : ℕ), W ≤ U → distance U W ≤ k →
      ∃ g : Bits E →ₗ[ZMod 2] Bits (Fin k), dual U = dual W ⊓ LinearMap.ker g := by
  intro E _ U W k sub dist
  have incl : dual U ≤ dual W := dual_antitone sub
  let P := (dual W).map (dual U).mkQ
  have small : finrank (ZMod 2) P ≤ k := by
    have dim := finrank_map_add_finrank_inf_ker (dual W) (dual U).mkQ
    rw [Submodule.ker_mkQ,inf_eq_right.mpr incl] at dim
    rw [← distance_dual,distance,inf_eq_left.mpr incl] at dist
    unfold P
    omega
  obtain ⟨q,inj⟩ := coordinates P small
  obtain ⟨g,extn⟩ := q.exists_extend
  refine ⟨g.comp (dual U).mkQ,le_antisymm (le_inf incl ?_) ?_⟩
  · intro x hx
    have zero : (dual U).mkQ x = 0 := by
      rw [← LinearMap.mem_ker,Submodule.ker_mkQ]
      exact hx
    rw [LinearMap.mem_ker,LinearMap.comp_apply,zero,map_zero]
  rintro x ⟨hx,hg⟩
  let y : P := ⟨(dual U).mkQ x,⟨x,hx,rfl⟩⟩
  have value : g ((dual U).mkQ x) = q y := DFunLike.congr_fun extn y
  change g ((dual U).mkQ x) = 0 at hg
  rw [value,map_eq_zero_iff _ inj] at hg
  have zero : (dual U).mkQ x = 0 := Subtype.ext_iff.mp hg
  rwa [← LinearMap.mem_ker,Submodule.ker_mkQ] at zero

end GroupOptimization.DeltaModularIP.Shared.Clique

/-! # Local scalar gains on the contacts of one component -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Clique

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Block

variable {E M C : Type} {U W A : Space E} {S P : Set E} {n k b l : ℕ}

def contacts (X : Space E) (f : Bits E →ₗ[ZMod 2] Bits M) := live (X.map f)

def Carries (X : Space E) (f : Bits E →ₗ[ZMod 2] Bits M) (g : Bits E →ₗ[ZMod 2] ZMod 2)
    (i j : M) (b : ZMod 2) : Prop :=
  ∃ x, Pair.Elementary X x ∧ f x = pair i j ∧ g x = b

end GroupOptimization.DeltaModularIP.Shared.Clique

end

/-! # Recording the gain with a public trace -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Clique.Scalar

open Relations Module Function
open scoped Classical

variable {E M : Type} {X : Space E} {f : Bits E →ₗ[ZMod 2] Bits M}
    {g : Bits E →ₗ[ZMod 2] ZMod 2}

/-- If the gain annihilates the kernel on the component, it is given by
a potential on the public coordinates. -/
theorem potential [Fintype M] (kill : ∀ x ∈ X, f x = 0 → g x = 0) :
    ∃ σ : Bits M, ∀ x ∈ X, g x = f x ⬝ᵥ σ := by
  let r := f.comp X.subtype
  obtain ⟨p,hp⟩ := r.rangeRestrict.exists_rightInverse_of_surjective r.range_rangeRestrict
  obtain ⟨q,hq⟩ := p.exists_extend
  let h := g.comp (X.subtype.comp q)
  have dot (v : Bits M) : h v = v ⬝ᵥ (fun i ↦ h (Pi.single i 1)) := by
    have expand : v = ∑ i, v i • (Pi.single i 1 : Bits M) := by
      funext j
      simp [Finset.sum_apply,Pi.single_apply]
    conv => lhs; rw [expand,map_sum]
    simp only [map_smul,smul_eq_mul,dotProduct]
  refine ⟨fun i ↦ h (Pi.single i 1),fun x hx ↦ ?_⟩
  rw [← dot]
  have comp : f (q (f x)) = f x := by
    let a : X := ⟨x,hx⟩
    change r (q (r a)) = r a
    rw [show q (r a) = p (r.rangeRestrict a) from DFunLike.congr_fun hq (r.rangeRestrict a)]
    exact congrArg Subtype.val (DFunLike.congr_fun hp (r.rangeRestrict a))
  have zero := kill (x - q (f x)) (X.sub_mem hx (q _).property)
    (by rw [map_sub,comp,sub_self])
  rw [map_sub] at zero
  exact sub_eq_zero.mp zero

def tuple (y : Bits M) (b : ZMod 2) : Bits (Option M) := fun i ↦ i.elim b y

def record (f : Bits E →ₗ[ZMod 2] Bits M) (g : Bits E →ₗ[ZMod 2] ZMod 2) :
    Bits E →ₗ[ZMod 2] Bits (Option M) where
  toFun x := tuple (f x) (g x)
  map_add' x y := by funext i; cases i <;> simp [tuple]
  map_smul' c x := by funext i; cases i <;> simp [tuple]

theorem tuple_eq {y z : Bits M} {b c : ZMod 2} (eq : tuple y b = tuple z c) :
    y = z ∧ b = c :=
  ⟨funext fun i ↦ congrFun eq (some i),congrFun eq none⟩

theorem tuple_ne {y : Bits M} (ny : y ≠ 0) (b : ZMod 2) : tuple y b ≠ 0 :=
  fun eq ↦ ny (funext fun i ↦ congrFun eq (some i))

theorem both {u : Bits E} (hu : u ∈ X) (fu : f u = 0) (gu : g u ≠ 0)
    {y : Bits M} (hy : y ∈ X.map f) (b : ZMod 2) : tuple y b ∈ X.map (record f g) := by
  obtain ⟨x,hx,rfl⟩ := hy
  have one : g u = 1 := (by decide : ∀ a : ZMod 2, a ≠ 0 → a = 1) _ gu
  refine ⟨x + (b - g x) • u,X.add_mem hx (X.smul_mem _ hu),?_⟩
  change tuple (f _) (g _) = _
  rw [map_add,map_smul,fu,smul_zero,add_zero,map_add,map_smul,one,smul_eq_mul,mul_one,
    add_sub_cancel]

theorem rank [Fintype M] (X : Space E) (f : Bits E →ₗ[ZMod 2] Bits M)
    (g : Bits E →ₗ[ZMod 2] ZMod 2) :
    finrank (ZMod 2) (X.map (record f g)) ≤ finrank (ZMod 2) (X.map f) + 1 := by
  let Y := X.map (record f g)
  have mem (z : Y) : z.val ∘ some ∈ X.map f := by
    obtain ⟨x,hx,eq⟩ := z.property
    exact ⟨x,hx,funext fun i ↦ congrFun eq (some i)⟩
  let split (z : Y) : ↥(X.map f) × ZMod 2 := (⟨z.val ∘ some,mem z⟩,z.val none)
  have inj : Injective split := by
    intro a b eq
    apply Subtype.ext
    funext i
    cases i with
    | none => exact congrArg Prod.snd eq
    | some i => exact congrFun (congrArg Subtype.val (congrArg Prod.fst eq)) i
  have size := Fintype.card_le_of_injective split inj
  rw [Fintype.card_prod,Module.card_eq_pow_finrank (K := ZMod 2) (V := Y),
    Module.card_eq_pow_finrank (K := ZMod 2) (V := ↥(X.map f)),ZMod.card,← pow_succ] at size
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp size

end GroupOptimization.DeltaModularIP.Shared.Clique.Scalar

end

/-! # A private plane through a prescribed elementary word -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Clique

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Block

variable {E M C : Type} {U W A : Space E} {S P : Set E} {n k b l : ℕ}

def eraseWord (w : Bits E) : Bits E →ₗ[ZMod 2] Bits E where
  toFun x := (support w)ᶜ.indicator x
  map_add' x y := by funext i; by_cases hi : i ∈ support w <;> simp [hi]
  map_smul' a x := by funext i; by_cases hi : i ∈ support w <;> simp [hi]

def CrossesWord (X : Space E) (w z : Bits E) :=
  z ∈ X ∧ Pair.Elementary (X.map (eraseWord w)) (eraseWord w z) ∧
    (∃ i ∈ support w, z i = 1) ∧ (∃ i ∈ support w, z i = 0)

/-- A full section with no public kernel, containing the prescribed word.
Every contact reading on that section is an actual label. -/
structure PublicSection (X : Space E) (f : Bits E →ₗ[ZMod 2] Bits M)
    (w : Bits E) (D : Set E) : Prop where
  kept : w ∈ center X Dᶜ
  equal : (center X Dᶜ).map f = X.map f
  faithful : ∀ x ∈ center X Dᶜ, f x = 0 → x = 0
  slot : ∀ i ∈ contacts X f, ∃ e ∈ D, ∀ x ∈ center X Dᶜ, x e = f x i

end GroupOptimization.DeltaModularIP.Shared.Clique

end

/-! # Preserving a specified subclique with distinct cells -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Clique

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Block

variable {E M C : Type} {U W A : Space E} {S P : Set E} {n k b l : ℕ}

def onEdges {s : ℕ} (a : Fin s ↪o Fin n) (e : Edge s) : Edge n :=
  ⟨(a e.val.1, a e.val.2), a.strictMono e.property⟩

end GroupOptimization.DeltaModularIP.Shared.Clique

end

/-! # Identifying contacts by pinned private words -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Clique

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Block

variable {E M C : Type} {U W A : Space E} {S P : Set E} {n k b l : ℕ}

def pinTrace (A : Space E) (P : Set E) (f : Bits E →ₗ[ZMod 2] Bits M) :=
  (center A Pᶜ).map f

def Identifies (A : Space E) (P : Set E) (tag : E → C)
    (f : Bits E →ₗ[ZMod 2] Bits M) (i j : M) : Prop :=
  ∃ c : C, ∃ x ∈ A, support x ⊆ P ∩ (tag ⁻¹' {c}) ∧ f x = pair i j

structure Classes [Fintype M] (A : Space E) (P : Set E) (tag : E → C)
    (f : Bits E →ₗ[ZMod 2] Bits M) (p : M → M) : Prop where
  ker : LinearMap.ker (collapse p) = pinTrace A P f
  same : ∀ i j, p i = p j ↔ pair i j ∈ pinTrace A P f
  connected : ∀ i j, p i = p j → Relation.ReflTransGen (Identifies A P tag f) i j

/-- One edge label, cancelled in its private space using only pins of
the same cell. -/
def LocalWord (A : Space E) (P : Set E) (tag : E → C) (q : E) (w : Bits E) : Prop :=
  w ∈ A ∧ w q = 1 ∧ support w ⊆ (insert q P) ∩ (tag ⁻¹' {tag q})

end GroupOptimization.DeltaModularIP.Shared.Clique

end

/-! # Simulating a scalar choice by three private sections -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Clique

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Block

variable {E M C R : Type} {A X U W : Space E} {S D P : Set E} {k n l : ℕ}
    {f : Bits E →ₗ[ZMod 2] Bits M} {g : Bits E →ₗ[ZMod 2] Bits (Fin k)}
    {β : Fin k} {tag : E → C}

abbrev Reading (M : Type) (k : ℕ) := Bits M →ₗ[ZMod 2] Bits (Fin k)

structure SectionGain (X : Space E) (S D : Set E) (f : Bits E →ₗ[ZMod 2] Bits M)
    (g : Bits E →ₗ[ZMod 2] Bits (Fin k)) (h : Reading M k) : Prop where
  sub : D ⊆ S
  equal : (center X Dᶜ).map f = X.map f
  faithful : ∀ x ∈ center X Dᶜ, f x = 0 → x = 0
  slot : ∀ i ∈ contacts X f, ∃ e ∈ D, ∀ x ∈ center X Dᶜ, x e = f x i
  value : ∀ x ∈ center X Dᶜ, g x = h (f x)

def LiftsBit (X : Space E) (f : Bits E →ₗ[ZMod 2] Bits M)
    (g : Bits E →ₗ[ZMod 2] Bits (Fin k)) (β : Fin k) (a : Bits M →ₗ[ZMod 2] ZMod 2) :=
  ∀ y ∈ X.map f, y ≠ 0 → ∃ x, Pair.Elementary X x ∧ f x = y ∧ g x β = a y

end GroupOptimization.DeltaModularIP.Shared.Clique

end

/-! # Three scalar tests on a binary plane -/

namespace GroupOptimization.DeltaModularIP.Shared.Clique

open Module Relations

variable {M : Type}

/-- Three pointwise matches suffice for agreement at both generators.
If no single match suffices, the two errors at each generator cancel. -/
private theorem at_two (A : Set (Bits M →ₗ[ZMod 2] ZMod 2))
    (b : Bits M →ₗ[ZMod 2] ZMod 2) (y z : Bits M)
    (hy : ∃ a ∈ A, a y = b y) (hz : ∃ a ∈ A, a z = b z)
    (hs : ∃ a ∈ A, a (y+z) = b (y+z)) :
    ∃ a ∈ A, ∃ c ∈ A, ∃ d ∈ A, (a+c+d) y = b y ∧ (a+c+d) z = b z := by
  by_cases both : ∃ a ∈ A, a y = b y ∧ a z = b z
  · obtain ⟨a,ha,ay,az⟩ := both
    exact ⟨a,ha,a,ha,a,ha,by simp [CharTwo.add_self_eq_zero,ay,az]⟩
  obtain ⟨a,ha,ay⟩ := hy
  obtain ⟨c,hc,cz⟩ := hz
  obtain ⟨d,hd,ds⟩ := hs
  rw [map_add,map_add] at ds
  have az : a z ≠ b z := fun h ↦ both ⟨a,ha,ay,h⟩
  have cy : c y ≠ b y := fun h ↦ both ⟨c,hc,h,cz⟩
  have dy : d y ≠ b y := by
    intro h
    rw [h] at ds
    exact both ⟨d,hd,h,add_left_cancel ds⟩
  have dz : d z ≠ b z := by
    intro h
    rw [h] at ds
    exact both ⟨d,hd,add_right_cancel ds,h⟩
  have eq : ∀ s t u : ZMod 2, s ≠ u → t ≠ u → s = t := by decide
  refine ⟨a,ha,c,hc,d,hd,?_,?_⟩
  · rw [LinearMap.add_apply,LinearMap.add_apply,ay,eq _ _ _ dy cy,
      add_assoc,CharTwo.add_self_eq_zero,add_zero]
  rw [LinearMap.add_apply,LinearMap.add_apply,cz,eq _ _ _ dz az,
    add_comm (a z),add_assoc,CharTwo.add_self_eq_zero,add_zero]

/-- Agreement at every individual nonzero vector of a binary plane
implies global agreement with the sum of three allowed functionals. -/
theorem threeTests :
    open Finset Matrix Binary Function Cap Saturation in
    open scoped Classical in
    open Block in
    ∀ {M : Type} [Fintype M] (Y : Space M) (A : Set (Bits M →ₗ[ZMod 2] ZMod 2))
      (b : Bits M →ₗ[ZMod 2] ZMod 2), finrank (ZMod 2) Y ≤ 2 → A.Nonempty →
      (∀ y ∈ Y, y ≠ 0 → ∃ a ∈ A, a y = b y) →
      ∃ q : Fin 3 → Bits M →ₗ[ZMod 2] ZMod 2, (∀ i, q i ∈ A) ∧
        ∀ y ∈ Y, ∑ i, q i y = b y := by
  intro M _ Y A b dim nonempty matchAt
  have test (y : Y) : ∃ a ∈ A, a y = b y := by
    by_cases zero : y.val = 0
    · obtain ⟨a,ha⟩ := nonempty
      exact ⟨a,ha,by rw [zero,map_zero,map_zero]⟩
    exact matchAt _ y.property zero
  let basis := finBasis (ZMod 2) Y
  let v (i : ℕ) : Y := if h : i < finrank (ZMod 2) Y then basis ⟨i,h⟩ else 0
  obtain ⟨a,ha,c,hc,d,hd,first,second⟩ :=
    at_two A b (v 0) (v 1) (test _) (test _) (test (v 0 + v 1))
  have agree : (a+c+d).comp Y.subtype = b.comp Y.subtype := by
    apply basis.ext
    intro i
    have hv : v i.val = basis i := dite_eq_left i.isLt
    rw [← hv]
    rcases (show i.val = 0 ∨ i.val = 1 by omega) with h|h
    · rw [h]; exact first
    rw [h]; exact second
  refine ⟨![a,c,d],?_,?_⟩
  · intro i
    fin_cases i
    · exact ha
    · exact hc
    exact hd
  intro y hy
  rw [Fin.sum_univ_three]
  exact DFunLike.congr_fun agree (⟨y,hy⟩ : Y)

end GroupOptimization.DeltaModularIP.Shared.Clique

/-! # The marked clique after identifying all pin pairs -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Clique

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Block

variable {E M C : Type} {U W A : Space E} {S P : Set E} {n k b l : ℕ}

def Reads [Fintype E] [Fintype M] (A : Space E) (f : Bits E →ₗ[ZMod 2] Bits M)
    (x : Bits E) (y : Bits M) := ∀ z ∈ A, z ⬝ᵥ x = f z ⬝ᵥ y

/-- Keep a distinct identification class for each original vertex, with
the actual public pair for each marked label oriented to its endpoints. -/
structure ClassModel [Fintype M] (A : Space E) (P : Set E) (tag : E → C)
    (f : Bits E →ₗ[ZMod 2] Bits M) (q : Edge n → E) (p : M → M) (r : Fin n → M) : Prop where
  classes : Classes A P tag f p
  sep : Injective (p ∘ r)
  labels : Injective (tag ∘ q)
  pairs : ∀ e, ∃ (w : Bits E) (a b : M), LocalWord A P tag (q e) w ∧ f w = pair a b ∧
    p a = p (r e.val.1) ∧ p b = p (r e.val.2)

end GroupOptimization.DeltaModularIP.Shared.Clique

end

/-! # Reading the remaining links of a private section -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Clique

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Block

variable {E M C R : Type} {A X U W : Space E} {S D P : Set E} {k n l : ℕ}
    {f : Bits E →ₗ[ZMod 2] Bits M} {g : Bits E →ₗ[ZMod 2] Bits (Fin k)}
    {β : Fin k} {tag : E → C}

def LabelRule [Fintype M] (X : Space E) (f : Bits E →ₗ[ZMod 2] Bits M)
    (r : M) :=
  let T := contacts X f
  (T.Nonempty → r ∈ T) ∧
  (∀ x ∈ X, ∑ i, f x i = 0) ∧
  ∀ i ∈ T, i ≠ r → pair r i ∈ X.map f

structure Released (X : Space E) (S : Set E) (f : Bits E →ₗ[ZMod 2] Bits M)
    (g : Bits E →ₗ[ZMod 2] Bits (Fin k)) (r : M) (h : Reading M k)
    (J : Set E) (slot : M → E) : Prop where
  inside : J ⊆ S
  indep : ∀ x ∈ X, support x ⊆ J → x = 0
  link : ∀ i ∈ contacts X f, i ≠ r → slot i ∈ S ∧ slot i ∉ J ∧
    ∃ x ∈ X, support x ⊆ insert (slot i) J ∧ x (slot i) = 1 ∧
      f x = pair r i ∧ g x = h (pair r i)

def Traced [Fintype E] [Fintype M] (A : Space E) (f : Bits E →ₗ[ZMod 2] Bits M)
    (g : Bits E →ₗ[ZMod 2] Bits (Fin k)) (x : Bits E) (p : Bits M) (u : Bits (Fin k)) :=
  ∀ z ∈ A, z ⬝ᵥ x = f z ⬝ᵥ p + g z ⬝ᵥ u

end GroupOptimization.DeltaModularIP.Shared.Clique

end

/-! # Graphs with vector gains as exact column lists -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Clique

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Block

variable {E M C R : Type} {A X U W : Space E} {S D P : Set E} {k n l : ℕ}
    {f : Bits E →ₗ[ZMod 2] Bits M} {g : Bits E →ₗ[ZMod 2] Bits (Fin k)}
    {β : Fin k} {tag : E → C}

def GraphList {I : Type} (U : Space E) (a b : I → M) (h : I → Bits (Fin k)) :=
  ∃ q : I → E, (∀ x ∈ U, ∃ (p : Bits M) (u : Bits (Fin k)),
    ∀ i, x (q i) = p (a i) + p (b i) + h i ⬝ᵥ u) ∧
    ∀ (p : Bits M) (u : Bits (Fin k)), ∃ x ∈ U, ∀ i, x (q i) = p (a i) + p (b i) + h i ⬝ᵥ u

def privateSpace (A : Space E) (tag : E → C) (i : C) := center A (tag ⁻¹' {i})ᶜ

def boundary (A : Space E) (tag : E → C) (f : Bits E →ₗ[ZMod 2] Bits M) (i : C) :=
  contacts (privateSpace A tag i) f

abbrev Wire (T : C → Set M) (r : C → M) :=
  {z : C × M // z.2 ∈ T z.1 ∧ z.2 ≠ r z.1}

variable {T : C → Set M} {r : C → M}

def Wire.source (z : Wire T r) := r z.val.1
def Wire.target (z : Wire T r) := z.val.2

def Wire.gain (h : C → Reading M k) (z : Wire T r) :=
  h z.val.1 (pair z.source z.target)

end GroupOptimization.DeltaModularIP.Shared.Clique

end

/-! # Complete bipartite lists with a doubled matching -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Clique

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Block

abbrev Node (n : ℕ) := Fin n × Bool
abbrev Link (n : ℕ) := (Fin n × Fin n) ⊕ Fin n

variable {E M I : Type} {U : Space E} {k n l : ℕ}

def src : Link n → Node n := Sum.elim (fun ij ↦ (ij.1,false)) (fun i ↦ (i,false))
def dst : Link n → Node n := Sum.elim (fun ij ↦ (ij.2,true)) (fun i ↦ (i,true))

def Doubled (U : Space E) (k n : ℕ) :=
  ∃ h : Link n → Bits (Fin k), GraphList U src dst h ∧ ∀ i, h (.inl (i,i)) ≠ h (.inr i)

/-- The two lists differ by a common independent bit. The first list
ranges exactly over the even vectors. -/
def DoubledCycle (U : Space E) (m : ℕ) :=
  ∃ r s : Fin m → E,
    (∀ x ∈ U, (∑ i, x (r i)) = 0 ∧ ∃ t, ∀ i, x (s i) = t + x (r i)) ∧
    ∀ v : Bits (Fin m), ∑ i, v i = 0 → ∀ t : ZMod 2,
      ∃ x ∈ U, ∀ i, x (r i) = v i ∧ x (s i) = t + v i

end GroupOptimization.DeltaModularIP.Shared.Clique

end

/-! # Pinning a common forest in three gain graphs -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Clique

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Block

variable {E M I : Type} {U : Space E} {k n l : ℕ}
    {a b : I → M} {d : Bits I} {C : Node n → Set M} {J : Set I}
    {q : Link n → I} {p : Bits M}

def Between (a b : I → M) (L R : Set M) (e : I) :=
  (a e ∈ L ∧ b e ∈ R) ∨ (b e ∈ L ∧ a e ∈ R)

def flag : Link n → ZMod 2 := Sum.elim (fun _ ↦ 0) (fun _ ↦ 1)

/-- The common shape of three branch models. Connectivity is stated
by testing binary functions on the internal edges. -/
structure Shape (a b : I → M) (C : Node n → Set M) (J : Set I) (q : Link n → I) : Prop where
  active : ∀ i, (C i).Nonempty
  apart : Pairwise (fun i j ↦ Disjoint (C i) (C j))
  within : ∀ e ∈ J, ∃ i, a e ∈ C i ∧ b e ∈ C i
  connected : ∀ y : Bits M, (∀ e ∈ J, y (a e) = y (b e)) →
    ∀ i, ∀ x ∈ C i, ∀ z ∈ C i, y x = y z
  cross : ∀ j, Between a b (C (src j)) (C (dst j)) (q j)

structure Pattern (a b : I → M) (d : Bits I) (C : Node n → Set M) (J : Set I)
    (q : Link n → I) (p : Bits M) : Prop extends Shape a b C J q where
  zero : ∀ e ∈ J, d e = p (a e) + p (b e)
  values : ∀ j, d (q j) + p (a (q j)) + p (b (q j)) = flag j

structure Forest (a b : I → M) (J F : Set I) : Prop where
  sub : F ⊆ J
  free : ∀ d : Bits I, ∃ p : Bits M, ∀ e ∈ F, d e = p (a e) + p (b e)
  span : ∀ p : Bits M, (∀ e ∈ F, p (a e) = p (b e)) → ∀ e ∈ J, p (a e) = p (b e)

def shifted (a b : I → M) (q : Link n → I) (h : I → Bits (Fin k)) (θ : M → Bits (Fin k))
    (j : Link n) := h (q j) + θ (a (q j)) + θ (b (q j))

end GroupOptimization.DeltaModularIP.Shared.Clique

end

/-! # Readings on the projection away from an elementary word -/

namespace GroupOptimization.DeltaModularIP.Shared.Clique.Grow

open Relations Function

variable {E : Type} {X : Space E} {w z : Bits E} {g : Bits E →ₗ[ZMod 2] ZMod 2}

theorem one {i : E} (hi : i ∈ support w) : w i = 1 :=
  (by decide : ∀ a : ZMod 2, a ≠ 0 → a = 1) _ hi

/-- Every reading that vanishes on the erased elementary word descends. -/
theorem descend [Fintype E] (hw : Pair.Elementary X w) (hg : g w = 0) :
    ∃ h : Bits E →ₗ[ZMod 2] ZMod 2, ∀ x ∈ X, h (eraseWord w x) = g x := by
  have kill : ∀ x ∈ X, eraseWord w x = 0 → g x = 0 := by
    intro x hx vanish
    by_cases zero : x = 0
    · rw [zero,map_zero]
    have sub : support x ⊆ support w := by
      intro i hi
      by_contra out
      exact hi ((Set.indicator_of_mem (show i ∈ (support w)ᶜ from out) x).symm.trans
        (congrFun vanish i))
    have back := hw.2.2 x hx zero sub
    have eq : x = w := by
      funext i
      by_cases hit : i ∈ support x
      · exact (one hit).trans (one (sub hit)).symm
      have miss : i ∉ support w := fun hi ↦ hit (back hi)
      simp only [mem_support,not_not] at hit miss
      rw [hit,miss]
    exact eq.symm ▸ hg
  obtain ⟨σ,hσ⟩ := Scalar.potential kill
  exact ⟨dotProductBilin (ZMod 2) (ZMod 2) σ,
    fun x hx ↦ (dotProduct_comm σ (eraseWord w x)).trans (hσ x hx).symm⟩

/-- An erased word which cannot be lifted unchanged must have both bits
on the erased support in every lift. -/
theorem mixed (hw : w ∈ X) (hz : z ∈ X) (outside : eraseWord w z ∉ X) :
    (∃ i ∈ support w, z i = 1) ∧ (∃ i ∈ support w, z i = 0) := by
  have varies (c : ZMod 2) : ∃ i ∈ support w, z i ≠ c := by
    by_contra! constant
    apply outside
    have eq : eraseWord w z = z - c • w := by
      funext i
      change (support w)ᶜ.indicator z i = z i - c * w i
      by_cases hit : i ∈ support w
      · have out : i ∉ (support w)ᶜ := fun h ↦ h hit
        rw [Set.indicator_of_notMem out,constant i hit,one hit,mul_one,sub_self]
      have zero : w i = 0 := not_not.mp hit
      rw [Set.indicator_of_mem (show i ∈ (support w)ᶜ from hit),zero,mul_zero,sub_zero]
    rw [eq]
    exact X.sub_mem hz (X.smul_mem _ hw)
  obtain ⟨i,hi,ni⟩ := varies 0
  obtain ⟨j,hj,nj⟩ := varies 1
  exact ⟨⟨i,hi,one (w := z) (i := i) ni⟩,⟨j,hj,
    (by decide : ∀ a : ZMod 2, a ≠ 1 → a = 0) _ nj⟩⟩

end GroupOptimization.DeltaModularIP.Shared.Clique.Grow

/-! # Counting edge labels by the rank of their projection

Single-vertex potentials distinguish all edge labels. The binary
simple-space bound then counts labels by distinct linear forms.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Clique

open Binary Block

namespace EdgeTests

variable {n : ℕ}

theorem detects (e : Edge n) (a : Fin n) :
    difference n (Pi.single a 1) e ≠ 0 ↔ e.val.1 = a ∨ e.val.2 = a := by
  have ne := e.property.ne
  by_cases h : e.val.1 = a
  · subst a
    simp [difference,ne.symm]
  by_cases k : e.val.2 = a
  · subst a
    simp [difference,ne]
  simp [difference,h,k]

theorem simple (n : ℕ) : Simple (gradient n) := by
  refine ⟨fun i _ ↦ ?_,fun i _ j _ eq ↦ ?_,fun i ↦ .inr ⟨i,Set.mem_univ _,fun _ _ ↦ rfl⟩⟩
  · exact ⟨_,⟨Pi.single i.val.1 1,rfl⟩,(detects i _).mpr (.inl rfl)⟩
  have same (a : Fin n) : (i.val.1 = a ∨ i.val.2 = a) ↔ (j.val.1 = a ∨ j.val.2 = a) := by
    rw [← detects,← detects,eq _ (show difference n (Pi.single a 1) ∈ gradient n from ⟨_,rfl⟩)]
  have lo := (same i.val.1).mp (.inl rfl)
  have hi := (same i.val.2).mp (.inr rfl)
  have := i.property
  have := j.property
  exact Subtype.ext (Prod.ext (by omega) (by omega))

end EdgeTests

theorem countEdges :
    open Finset Matrix Module Function Cap Saturation in
    open scoped Classical in
    open Relations in
    ∀ n (S : Set (Edge n)), S.ncard ≤ 2^(edgeRank S) := by
  intro n S
  rw [← Nat.card_coe_set_eq]
  exact (simpleBound _ (EdgeTests.simple n) S).le

end GroupOptimization.DeltaModularIP.Shared.Clique

/-! # One side of every partition spans the complete edge list

Two differences with disjoint supports come from potentials such that
each pair of vertices agrees on at least one potential. A pair separated
by the first forces the second potential to be constant everywhere.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Clique

open Binary Module

namespace EdgeTests

variable {n : ℕ}

theorem spans (S : Set (Edge n))
    (h : ∀ x ∈ gradient n, (∀ i ∈ S, x i = 0) → x = 0) :
    edgeRank S = finrank (ZMod 2) (gradient n) := by
  have inj : Function.Injective ((restrictCoords (ZMod 2) S).domRestrict (gradient n)) := by
    intro x y eq
    apply Subtype.ext
    apply sub_eq_zero.mp
    apply h _ ((gradient n).sub_mem x.property y.property)
    exact fun i hi ↦ sub_eq_zero.mpr (congrFun eq ⟨i,hi⟩)
  have rank := LinearMap.finrank_range_of_inj inj
  rwa [LinearMap.range_domRestrict] at rank

theorem constant_of_disjoint {x y : Fin n → ZMod 2}
    (nz : difference n x ≠ 0)
    (sep : ∀ i, difference n x i = 0 ∨ difference n y i = 0) :
    difference n y = 0 := by
  have pairs (a b : Fin n) (ne : x a ≠ x b) : y a = y b := by
    rcases lt_trichotomy a b with lt|rfl|gt
    · exact sub_eq_zero.mp ((sep ⟨(a,b),lt⟩).resolve_left (sub_ne_zero.mpr ne))
    · exact (ne rfl).elim
    exact (sub_eq_zero.mp ((sep ⟨(b,a),gt⟩).resolve_left (sub_ne_zero.mpr ne.symm))).symm
  obtain ⟨e,he⟩ := Function.ne_iff.mp nz
  have ne : x e.val.1 ≠ x e.val.2 := sub_ne_zero.mp he
  have same (a : Fin n) : y a = y e.val.1 := by
    by_cases eq : x a = x e.val.1
    · exact (pairs a _ (eq.trans_ne ne)).trans (pairs _ _ ne).symm
    exact pairs a _ eq
  exact funext fun i ↦ sub_eq_zero.mpr ((same i.val.1).trans (same i.val.2).symm)

end EdgeTests

theorem eitherSpans :
    open Finset Matrix Function Cap Saturation in
    open scoped Classical in
    open Relations Block in
    ∀ n (S : Set (Edge n)), edgeRank S = finrank (ZMod 2) (gradient n) ∨
      edgeRank Sᶜ = finrank (ZMod 2) (gradient n) := by
  intro n S
  by_cases h : ∀ x ∈ gradient n, (∀ i ∈ S, x i = 0) → x = 0
  · exact .inl (EdgeTests.spans S h)
  push Not at h
  obtain ⟨_,⟨x,rfl⟩,zero,nz⟩ := h
  right
  apply EdgeTests.spans
  rintro _ ⟨y,rfl⟩ off
  apply EdgeTests.constant_of_disjoint nz
  intro i
  by_cases hi : i ∈ S
  · exact .inl (zero i hi)
  exact .inr (off i hi)

end GroupOptimization.DeltaModularIP.Shared.Clique

/-! # Singleton cells for a graphical comparison space

The vertex map adds the two endpoint units of each selected edge.
Its kernel is perpendicular to the cuts, and every individual edge
has a public reading supported on at most two vertices.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Clique

open Relations Binary Finset Function
open scoped Classical

theorem singletons :
    open Matrix Module Cap Saturation in
    open Block in
    ∀ {E : Type} [Fintype E] (U W : Space E) (Q : Set E) (b : ℕ),
      W ≤ U → distance U W ≤ b → Graphical W → Display U Q b 1 := by
  rintro E _ U W Q b le cost ⟨V,iv,a,c,rfl⟩
  let f : Bits E →ₗ[ZMod 2] Bits V :=
    ∑ i, (LinearMap.proj i : Bits E →ₗ[ZMod 2] ZMod 2).smulRight (pair (a i) (c i))
  have apply (x : Bits E) : f x = ∑ i, x i • pair (a i) (c i) := by
    simp [f,LinearMap.sum_apply]
  have dot (x : Bits E) (u : Bits V) : u ⬝ᵥ f x = cuts a c u ⬝ᵥ x := by
    rw [apply,dotProduct_sum]
    refine sum_congr rfl fun i _ ↦ ?_
    rw [dotProduct_smul,smul_eq_mul,pair,dotProduct_add,dotProduct_single,
      dotProduct_single,mul_one,mul_one,mul_comm]
    rfl
  refine ⟨E,V,inferInstance,iv,id,⊤,_,f,le,cost,?_,⟨?_,?_,?_⟩,?_⟩
  · rw [top_inf_eq]
    ext x
    rw [mem_dual,LinearMap.mem_ker]
    constructor
    · intro h
      funext v
      have zero := h _ ⟨Pi.single v 1,rfl⟩
      rw [← dot,single_dotProduct,one_mul] at zero
      exact zero
    rintro zero _ ⟨u,rfl⟩
    rw [← dot,zero,dotProduct_zero]
  · exact fun _ _ _ ↦ Submodule.mem_top
  · intro x _
    have zero : cuts a c 1 = 0 := funext fun _ ↦ CharTwo.add_self_eq_zero (1 : ZMod 2)
    have eq := dot x 1
    rw [zero,zero_dotProduct] at eq
    simpa [dotProduct] using eq
  · intro i
    refine ⟨{a i,c i},?_,?_⟩
    · rw [Nat.card_coe_set_eq]
      by_cases h : a i = c i
      · simp [h]
      rw [Set.ncard_pair h]
      decide
    intro x _ sub
    rw [apply,sum_eq_single_of_mem i (mem_univ _)]
    · intro v hv
      by_contra off
      have ha : v ≠ a i := fun eq ↦ off (.inl eq)
      have hc : v ≠ c i := fun eq ↦ off (.inr eq)
      exact hv (by simp [pair,ha,hc])
    intro j _ ne
    have zero : x j = 0 := not_ne_iff.mp fun h ↦ ne (sub h)
    rw [zero,zero_smul]
  intro i
  rw [Nat.card_coe_set_eq]
  exact (Set.ncard_le_ncard (show Q ∩ id ⁻¹' {i} ⊆ {i} from Set.inter_subset_right)).trans_eq
    (Set.ncard_singleton _)

end GroupOptimization.DeltaModularIP.Shared.Clique

/-! # Three faithful sections for a prescribed scalar reading -/

namespace GroupOptimization.DeltaModularIP.Shared.Clique

open Relations Function Block

namespace TripleSections

variable {E M : Type} {k : ℕ} {X : Space E} {S D : Set E} {w : Relations.Bits E}
  {f : Relations.Bits E →ₗ[ZMod 2] Relations.Bits M}

/-- Extend each gain coordinate from a faithful section to the ambient public space. -/
theorem extend [Fintype M] (sub : D ⊆ S) (p : PublicSection X f w D)
    (g : Relations.Bits E →ₗ[ZMod 2] Relations.Bits (Fin k)) :
    ∃ h, SectionGain X S D f g h := by
  let coord : Fin k → Relations.Bits (Fin k) →ₗ[ZMod 2] ZMod 2 := fun i ↦ LinearMap.proj i
  have kill (i : Fin k) : ∀ x ∈ center X Dᶜ, f x = 0 → (coord i).comp g x = 0 := by
    intro x hx zero
    rw [p.faithful x hx zero,map_zero]
  choose σ hσ using fun i ↦ Scalar.potential (kill i)
  let h : Reading M k := LinearMap.pi fun i ↦ dotProductBilin (ZMod 2) (ZMod 2) (σ i)
  refine ⟨h,sub,p.equal,p.faithful,p.slot,?_⟩
  intro x hx
  funext i
  exact (hσ i x hx).trans (dotProduct_comm (f x) (σ i))

/-- When the public image is zero the empty set has no slots to supply. -/
theorem empty (zero : ∀ y ∈ X.map f, y = 0)
    (g : Relations.Bits E →ₗ[ZMod 2] Relations.Bits (Fin k)) :
    SectionGain X S ∅ f g 0 := by
  have trivial (x : Relations.Bits E) (hx : x ∈ center X (∅ : Set E)ᶜ) : x = 0 := by
    have sub : support x ⊆ (∅ : Set E) := (Pair.mem_onSet.mp hx).2
    exact funext fun i ↦ by_contra fun hi ↦ sub (show i ∈ support x from hi)
  refine ⟨Set.empty_subset _,?_,fun x hx _ ↦ trivial x hx,?_,?_⟩
  · apply le_antisymm
    · rintro _ ⟨x,hx,rfl⟩
      exact ⟨x,hx.1,rfl⟩
    intro y hy
    rw [zero y hy]
    exact Submodule.zero_mem _
  · rintro i ⟨y,hy,ne⟩
    exact (ne (congrFun (zero y hy) i)).elim
  · intro x hx
    rw [trivial x hx,map_zero,map_zero,map_zero]

end TripleSections

theorem threeSections_of_tests (tests : (
    open Finset Matrix Module Binary Cap Saturation in
    open scoped Classical in
    ∀ {M : Type} [Fintype M] (Y : Space M) (A : Set (Bits M →ₗ[ZMod 2] ZMod 2))
      (b : Bits M →ₗ[ZMod 2] ZMod 2), finrank (ZMod 2) Y ≤ 2 → A.Nonempty →
      (∀ y ∈ Y, y ≠ 0 → ∃ a ∈ A, a y = b y) →
      ∃ q : Fin 3 → Bits M →ₗ[ZMod 2] ZMod 2, (∀ i, q i ∈ A) ∧
        ∀ y ∈ Y, ∑ i, q i y = b y)) (sec : (
    open Finset Matrix Module Binary Cap Saturation in
    open scoped Classical in
    ∀ {E M : Type} [Fintype E] [Fintype M] (A : Space E) (S : Set E), Component A S →
      let X := center A Sᶜ
      ∀ f : Bits E →ₗ[ZMod 2] Bits M, finrank (ZMod 2) (X.map f) ≤ 2 →
      ∀ w, Pair.Elementary X w → f w ≠ 0 → ∃ D ⊆ S, PublicSection X f w D)) :
    open Finset Matrix Module Binary Cap Saturation in
    open scoped Classical in
    ∀ {E M : Type} {k : ℕ} [Fintype E] [Fintype M] (A : Space E) (S : Set E), Component A S →
      let X := center A Sᶜ
      ∀ (f : Bits E →ₗ[ZMod 2] Bits M) (g : Bits E →ₗ[ZMod 2] Bits (Fin k))
        (β : Fin k) (a : Bits M →ₗ[ZMod 2] ZMod 2),
      finrank (ZMod 2) (X.map f) ≤ 2 → LiftsBit X f g β a →
      ∃ (D : Fin 3 → Set E) (h : Fin 3 → Reading M k),
        (∀ i, SectionGain X S (D i) f g (h i)) ∧ ∀ y ∈ X.map f, ∑ i, h i y β = a y := by
  intro E M k _ _ A S comp X f g β a rank lifts
  let choices : Set (Relations.Bits M →ₗ[ZMod 2] ZMod 2) :=
    {b | ∃ D h, SectionGain X S D f g h ∧ ∀ y, h y β = b y}
  have agrees (y) (hy : y ∈ X.map f) (ny : y ≠ 0) : ∃ b ∈ choices, b y = a y := by
    obtain ⟨x,hx,rfl,val⟩ := lifts y hy ny
    obtain ⟨D,sub,pub⟩ := sec A S comp f rank x hx ny
    obtain ⟨h,gain⟩ := TripleSections.extend sub pub g
    let proj : Relations.Bits (Fin k) →ₗ[ZMod 2] ZMod 2 := LinearMap.proj β
    exact ⟨proj.comp h,⟨D,h,gain,fun _ ↦ rfl⟩,(congrFun (gain.value x pub.kept) β).symm.trans val⟩
  have some : choices.Nonempty := by
    by_cases active : ∃ y ∈ X.map f, y ≠ 0
    · obtain ⟨y,hy,ny⟩ := active
      obtain ⟨b,hb,_⟩ := agrees y hy ny
      exact ⟨b,hb⟩
    push Not at active
    exact ⟨0,∅,0,TripleSections.empty active g,fun _ ↦ rfl⟩
  obtain ⟨q,allowed,eq⟩ := tests _ choices a rank some agrees
  change ∀ i, ∃ D h, SectionGain X S D f g h ∧ ∀ y, h y β = q i y at allowed
  choose D h spec using allowed
  refine ⟨D,h,fun i ↦ (spec i).1,fun y hy ↦ ?_⟩
  exact (Finset.sum_congr rfl (fun i _ ↦ (spec i).2 y)).trans (eq y hy)

end GroupOptimization.DeltaModularIP.Shared.Clique

/-! # Repairing a clique of terminal potentials with extra dependent terminals -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Clique

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Block

variable {E M I T V : Type} {U X : Space E} {B H : Relations.Rel E M}
    {b D : ℕ} {p : M → M} {q : Arc M → E}
    {φ : I → M} {a : Set M}

def Captured [Fintype E] (B : Relations.Rel E M) (w : Bits E) :=
  ∀ z ∈ B, marks E M z = 0 → w ⬝ᵥ phys E M z = 0

def insideWords (B : Relations.Rel E M) [Fintype E] [Fintype M] :=
  (dual B).map (phys E M)

/-- Every minimal physical word determined by the marks reads a pair.
This property also applies on an arbitrary subset of the physical labels. -/
def SimpleWords [Fintype E] [Fintype M] (B : Relations.Rel E M) :=
  ∀ w, Pair.Elementary (insideWords B) w →
    ∃ i j : M, ∀ x ∈ B, w ⬝ᵥ phys E M x = x (.inr i) + x (.inr j)

def Keyed [Fintype E] [Fintype M] (B : Relations.Rel E M) (p : M → M) :=
  B.map (marks E M) = Replication.copies ⊤ p ∧ SimpleWords B

end GroupOptimization.DeltaModularIP.Shared.Clique

end

/-! # Cyclic differences and prescribing potentials on disjoint families -/

namespace GroupOptimization.DeltaModularIP.Shared.Clique.Doubling

open Finset Matrix Function Relations
open scoped Classical

variable {m k n : ℕ}

theorem constant (even : Even m) (b : ZMod 2) : (∑ _ : Fin m, b) = 0 := by
  rw [sum_const, card_univ, Fintype.card_fin]
  obtain ⟨d,eq⟩ := even
  rw [eq,add_smul,CharTwo.add_self_eq_zero]

theorem cyclic (pos : 1 ≤ m) (even : Even m) :
    ∃ next : Fin m → Fin m,
      (∀ (f : Bits (Fin m)) (b : ZMod 2), ∑ i, (f i + f (next i) + b) = 0) ∧
      ∀ (v : Bits (Fin m)), ∑ i, v i = 0 → ∀ b : ZMod 2,
        ∃ f : Bits (Fin m), ∀ i, f i + f (next i) + b = v i := by
  cases m with
  | zero => omega
  | succ m =>
    let next : Fin (m+1) → Fin (m+1) := Fin.lastCases 0 (fun i ↦ i.succ)
    have sum (f : Bits (Fin (m+1))) : ∑ i, (f i + f (next i)) = 0 := by
      rw [Fin.sum_univ_castSucc]
      simp only [next,Fin.lastCases_castSucc,Fin.lastCases_last]
      rw [← Translates.telescope f,add_comm (f (Fin.last m)),CharTwo.add_self_eq_zero]
    refine ⟨next,fun f b ↦ ?_,?_⟩
    · rw [sum_add_distrib,sum,constant even,add_zero]
    intro v hv b
    let w := fun i ↦ v i + b
    have total : ∑ i, w i = 0 := by
      simp only [w,sum_add_distrib,hv,constant even,zero_add]
    obtain ⟨f,read⟩ := Translates.prefixes (fun i : Fin m ↦ w i.castSucc)
    have all (i) : f i + f (next i) = w i := by
      cases i using Fin.lastCases with
      | cast i => simpa only [next,Fin.lastCases_castSucc] using read i
      | last =>
        rw [Fin.sum_univ_castSucc] at total
        simp_rw [← read] at total
        rw [← Translates.telescope f] at total
        simp only [next,Fin.lastCases_last]
        exact (by decide : ∀ a b c : ZMod 2, a + b + c = 0 → b + a = c) _ _ _ total
    refine ⟨f,fun i ↦ ?_⟩
    rw [all]
    exact (by decide : ∀ a b : ZMod 2, a + b + b = a) _ _

theorem choose_bit {a d : Bits (Fin k)} (ne : a ≠ d) (t : ZMod 2) :
    ∃ u, a ⬝ᵥ u + d ⬝ᵥ u = t := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp ne
  refine ⟨Pi.single i t,?_⟩
  rw [dotProduct_single,dotProduct_single]
  exact (by decide : ∀ a b t : ZMod 2, a ≠ b → a*t+b*t = t) _ _ _ hi

theorem prescribe (A B : Fin m ↪ Fin n) (dis : ∀ i j, A i ≠ B j)
    (a b : Fin m → Bool → ZMod 2) :
    ∃ p : Bits (Node n), (∀ i j, p (A i,j) = a i j) ∧ ∀ i j, p (B i,j) = b i j := by
  refine ⟨fun z ↦ if z.1 ∈ Set.range A then extend A a 0 z.1 z.2
    else extend B b 0 z.1 z.2,?_,?_⟩
  · intro i j
    simp only [Set.mem_range_self,ite_true,A.injective.extend_apply]
  · intro i j
    have out : B i ∉ Set.range A := by
      rintro ⟨l,eq⟩
      exact dis l i eq
    simp only [ite_eq_right out,B.injective.extend_apply]

end GroupOptimization.DeltaModularIP.Shared.Clique.Doubling

/-! # Pinning the three connecting edges between consecutive doubled edges -/

namespace GroupOptimization.DeltaModularIP.Shared.Clique.Doubling

open Finset Matrix Function Relations Block
open scoped Classical

variable {E : Type} {U : Space E} {m k n : ℕ}

/-- Three sets of pinned labels are read as zero. -/
private theorem pins (x : Bits E) (a b c : Fin m → E) :
    x ∈ center U (Set.range a ∪ Set.range b ∪ Set.range c) ↔
      x ∈ U ∧ ∀ i, x (a i) = 0 ∧ x (b i) = 0 ∧ x (c i) = 0 := by
  rw [center,Submodule.mem_inf,LinearMap.mem_ker]
  refine and_congr_right fun _ ↦ ⟨fun h i ↦ ?_,fun h ↦ ?_⟩
  · exact ⟨congrFun h ⟨_,.inl (.inl ⟨i,rfl⟩)⟩,congrFun h ⟨_,.inl (.inr ⟨i,rfl⟩)⟩,
      congrFun h ⟨_,.inr ⟨i,rfl⟩⟩⟩
  · funext e
    change x e.val = 0
    rcases e with ⟨_,(⟨i,rfl⟩|⟨i,rfl⟩)|⟨i,rfl⟩⟩
    · exact (h i).1
    · exact (h i).2.1
    · exact (h i).2.2

theorem pin (pos : 1 ≤ m) (even : Even m)
    (A B : Fin m ↪ Fin n) (dis : ∀ i j, A i ≠ B j)
    {h : Link n → Bits (Fin k)} (list : GraphList U src dst h)
    (a d b c e : Bits (Fin k)) (ne : a ≠ d)
    (ha : ∀ i, h (.inl (A i,A i)) = a) (hd : ∀ i, h (.inr (A i)) = d)
    (hb : ∀ i, h (.inl (B i,B i)) = b)
    (hc : ∀ i j, h (.inl (A i,B j)) = c)
    (he : ∀ i j, h (.inl (B j,A i)) = e) :
    ∃ P, DoubledCycle (center U P) m := by
  obtain ⟨next,total,realize⟩ := cyclic pos even
  obtain ⟨q,read,write⟩ := list
  let r := fun i ↦ q (.inl (A i,A i))
  let s := fun i ↦ q (.inr (A i))
  let z := fun i ↦ q (.inl (B i,A i))
  let y := fun i ↦ q (.inl (B i,B i))
  let w := fun i ↦ q (.inl (A (next i),B i))
  let P := Set.range z ∪ Set.range y ∪ Set.range w
  let offset (u : Bits (Fin k)) := c ⬝ᵥ u + b ⬝ᵥ u + e ⬝ᵥ u
  have values (x : Bits E) (p : Bits (Node n)) (u : Bits (Fin k))
      (evalAt : ∀ i, x (q i) = p (src i) + p (dst i) + h i ⬝ᵥ u) (i : Fin m) :
      x (r i) = p (A i,false) + p (A i,true) + a ⬝ᵥ u ∧
      x (s i) = p (A i,false) + p (A i,true) + d ⬝ᵥ u ∧
      x (z i) = p (B i,false) + p (A i,true) + e ⬝ᵥ u ∧
      x (y i) = p (B i,false) + p (B i,true) + b ⬝ᵥ u ∧
      x (w i) = p (A (next i),false) + p (B i,true) + c ⬝ᵥ u := by
    simp only [r,s,z,y,w,evalAt,src,dst,Sum.elim_inl,Sum.elim_inr,ha,hd,hb,hc,he,
      and_self]
  refine ⟨P,r,s,?_,?_⟩
  · intro x hx
    obtain ⟨mem,zero⟩ := (pins x z y w).mp hx
    obtain ⟨p,u,evalAt⟩ := read x mem
    have right (i) : p (A i,true) = p (A (next i),false) + offset u := by
      obtain ⟨_,_,ez,ey,ew⟩ := values x p u evalAt i
      have h0 := zero i
      rw [ez,ey,ew] at h0
      exact (by decide : ∀ l r v w b c e : ZMod 2,
        v + r + e = 0 ∧ v + w + b = 0 ∧ l + w + c = 0 → r = l + (c + b + e))
          _ _ _ _ _ _ _ h0
    constructor
    · refine Eq.trans (Finset.sum_congr rfl fun i _ ↦ ?_)
        (total (fun i ↦ p (A i,false)) (offset u + a ⬝ᵥ u))
      rw [(values x p u evalAt i).1,right]
      simp only [add_assoc]
    refine ⟨a ⬝ᵥ u + d ⬝ᵥ u,fun i ↦ ?_⟩
    obtain ⟨hr,hs,_⟩ := values x p u evalAt i
    rw [hr,hs]
    exact (by decide : ∀ x a d : ZMod 2, x + d = a + d + (x + a)) _ _ _
  intro v hv t
  obtain ⟨u,bit⟩ := choose_bit ne t
  obtain ⟨f,hf⟩ := realize v hv (offset u + a ⬝ᵥ u)
  obtain ⟨p,pa,pb⟩ := prescribe A B dis
    (fun i j ↦ if j then f (next i) + offset u else f i)
    (fun i j ↦ if j then f (next i) + c ⬝ᵥ u else f (next i) + c ⬝ᵥ u + b ⬝ᵥ u)
  obtain ⟨x,hx,evalAt⟩ := write p u
  refine ⟨x,(pins x z y w).mpr ⟨hx,fun i ↦ ?_⟩,fun i ↦ ?_⟩
  · obtain ⟨_,_,ez,ey,ew⟩ := values x p u evalAt i
    simp only [ez,ey,ew,pa,pb,offset,Bool.false_eq_true,ite_false,ite_true]
    exact (by decide : ∀ f b c e : ZMod 2,
      f+c+b+(f+(c+b+e))+e = 0 ∧ f+c+b+(f+c)+b = 0 ∧ f+(f+c)+c = 0) _ _ _ _
  · obtain ⟨hr,hs,_⟩ := values x p u evalAt i
    simp only [hr,hs,pa,Bool.false_eq_true,ite_false,ite_true,← hf,← bit]
    exact (by decide : ∀ l r b a d : ZMod 2,
      l + (r + b) + a = l+r+(b+a) ∧ l+(r+b)+d = a+d+(l+r+(b+a))) _ _ _ _ _

end GroupOptimization.DeltaModularIP.Shared.Clique.Doubling

/-! # Pasting the repaired interior to exterior pair equations -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Clique

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Block

variable {E T V : Type} {U X : Space E} {I : Set E} {B H : Relations.Rel E T}
    {a c : Bits E → T ⊕ V} {x : Bits E} {p : T → T} {m : Bits T} {v : Bits V}
    {z : Bits (E ⊕ T)} {b D : ℕ}

/-- The endpoint functions are queried only on elementary exterior words. -/
def Checks [Fintype E] (X : Space E) (a c : Bits E → T ⊕ V)
    (x : Bits E) (m : Bits T) (v : Bits V) :=
  ∀ y, Pair.Elementary X y →
    y ⬝ᵥ x = Sum.elim m v (a y) + Sum.elim m v (c y)

def Fits [Fintype E] (I : Set E) (X : Space E) (a c : Bits E → T ⊕ V)
    (x : Bits E) (z : Bits (E ⊕ T)) (v : Bits V) :=
  Set.EqOn (phys E T z) x I ∧ Checks X a c x (marks E T z) v

def Stitched [Fintype E] (I : Set E) (X : Space E) (a c : Bits E → T ⊕ V)
    (H : Relations.Rel E T) (x : Bits E) :=
  ∃ z ∈ H, ∃ v, Fits I X a c x z v

structure Seam [Fintype E] (U : Space E) (I : Set E) (X : Space E)
    (a c : Bits E → T ⊕ V) (B : Relations.Rel E T) : Prop where
  exterior : Pair.Supported X Iᶜ
  rows : ∀ x, x ∈ U ↔ Stitched I X a c B x
  extend : ∀ z ∈ B, ∀ v, ∃ x, Fits I X a c x z v

end GroupOptimization.DeltaModularIP.Shared.Clique

end

/-! # Restricting a doubled matching to a common choice -/

namespace GroupOptimization.DeltaModularIP.Shared.Clique

open Relations Finset Function

namespace TripleMinor

variable {E : Type} {m n k : ℕ}

/-- Restrict the two shores and both copies of the matching by the same embedding. -/
def links (f : Fin n ↪ Fin m) : Link n → Link m :=
  Sum.map (Prod.map f f) f

theorem smaller {U : Space E} {h : Link m → Bits (Fin k)}
    (list : GraphList U src dst h) (f : Fin n ↪ Fin m) :
    GraphList U src dst (h ∘ links f) := by
  let v : Node n → Node m := Prod.map f id
  have inj : Injective v := by
    rintro ⟨i,b⟩ ⟨j,c⟩ eq
    have same : b = c := congrArg (fun x : Node m ↦ x.2) eq
    exact Prod.ext (f.injective (congrArg Prod.fst eq)) same
  have left (j : Link n) : src (links f j) = v (src j) := by cases j <;> rfl
  have right (j : Link n) : dst (links f j) = v (dst j) := by cases j <;> rfl
  obtain ⟨q,read,make⟩ := list
  refine ⟨q ∘ links f,?_,?_⟩
  · intro x hx
    obtain ⟨p,u,val⟩ := read x hx
    exact ⟨p ∘ v,u,fun j ↦ by simpa only [left,right,comp_apply] using val (links f j)⟩
  intro p u
  obtain ⟨x,hx,val⟩ := make (extend v p 0) u
  exact ⟨x,hx,fun j ↦ by simpa only [left,right,inj.extend_apply,comp_apply] using val (links f j)⟩

end TripleMinor

theorem selectDoubles :
    open Matrix Module Binary Cap Saturation in
    open scoped Classical in
    open Block in
    ∀ {E : Type} [Fintype E] {k n : ℕ} (U : Fin 3 → Space E)
      (h : Fin 3 → Link (3*n) → Bits (Fin k)),
      (∀ t, GraphList (U t) src dst (h t)) →
      (∀ i, ∃ t, h t (.inl (i,i)) ≠ h t (.inr i)) → ∃ t, Doubled (U t) k n := by
  intro E _ k n U h lists differ
  choose t ht using differ
  have size : (univ : Finset (Fin 3)).card * n ≤ (univ : Finset (Fin (3*n))).card := by
    simp
  obtain ⟨a,_,large⟩ := exists_le_card_fiber_of_mul_le_card_of_maps_to
    (f := t) (fun _ _ ↦ mem_univ _) univ_nonempty size
  obtain ⟨S,sub,num⟩ := exists_subset_card_eq large
  let f := S.orderEmbOfFin num
  refine ⟨a,_,TripleMinor.smaller (lists a) f.toEmbedding,?_⟩
  intro i
  have eq : t (f i) = a := (mem_filter.mp (sub (S.orderEmbOfFin_mem num i))).2
  exact eq ▸ ht (f i)

end GroupOptimization.DeltaModularIP.Shared.Clique

/-! # The scalar discrepancy after shifting the forest gains -/

namespace GroupOptimization.DeltaModularIP.Shared.Clique.TripleMinor

open Relations Finset

variable {I M : Type} {k n : ℕ} {a b : I → M} {J F : Set I}
    {d : Bits I} {C : Node n → Set M} {q : Link n → I} {p : Bits M}

theorem potentials (forest : Forest a b J F) (h : I → Bits (Fin k)) :
    ∃ θ : M → Bits (Fin k), ∀ e ∈ F, h e = θ (a e) + θ (b e) := by
  choose r hr using fun i ↦ forest.free (fun e ↦ h e i)
  exact ⟨fun x i ↦ r i x,fun e he ↦ funext fun i ↦ hr i e he⟩

/-- On the endpoints of a model link we may read any branch representatives.
The value of a sum of two potentials is independent of the link orientation. -/
theorem ends (shape : Shape a b C J q) (y : Bits M)
    (same : ∀ e ∈ J, y (a e) = y (b e)) (j : Link n)
    {x z : M} (hx : x ∈ C (src j)) (hz : z ∈ C (dst j)) :
    y (a (q j)) + y (b (q j)) = y x + y z := by
  have conn := shape.connected y same
  rcases shape.cross j with ⟨ha,hb⟩|⟨hb,ha⟩
  · rw [conn _ _ ha _ hx,conn _ _ hb _ hz]
  · rw [conn _ _ ha _ hz,conn _ _ hb _ hx,add_comm]

/-- If all three contracted matching gains agreed at one pair, their sum at the
chosen bit would also agree, contradicting the two distinct pattern flags. -/
theorem mismatch (pat : Pattern a b d C J q p) (forest : Forest a b J F)
    (h : Fin 3 → I → Bits (Fin k)) (β : Fin k)
    (sum : ∀ e, ∑ t, h t e β = d e) (θ : Fin 3 → M → Bits (Fin k))
    (fit : ∀ t, ∀ e ∈ F, h t e = θ t (a e) + θ t (b e)) (i : Fin n) :
    ∃ t, shifted a b q (h t) (θ t) (.inl (i,i)) ≠ shifted a b q (h t) (θ t) (.inr i) := by
  let r (x : M) := ∑ t, θ t x β
  let y (x : M) := r x + p x
  have same : ∀ e ∈ J, y (a e) = y (b e) := by
    apply forest.span
    intro e he
    have eq : r (a e) + r (b e) = p (a e) + p (b e) := by
      rw [← pat.zero e (forest.sub he),← sum e]
      simp only [r,← sum_add_distrib, fit _ e he,Pi.add_apply]
    exact (show ∀ a b c d : ZMod 2, a+b = c+d → a+c = b+d by decide) _ _ _ _ eq
  have value (j : Link n) :
      (∑ t, shifted a b q (h t) (θ t) j β) =
        flag j + (y (a (q j)) + y (b (q j))) := by
    simp only [shifted,Pi.add_apply,sum_add_distrib,sum,← pat.values j]
    exact (show ∀ a b c d e : ZMod 2,
      a + b + c = a + d + e + (b + d + (c + e)) by decide) _ (r _) (r _) _ _
  obtain ⟨x,hx⟩ := pat.active (i,false)
  obtain ⟨z,hz⟩ := pat.active (i,true)
  by_contra! equal
  have eq := Finset.sum_congr (s₁ := univ) rfl (fun t _ ↦ congrFun (equal t) β)
  rw [value,value,ends pat.toShape y same (.inl (i,i)) hx hz,
    ends pat.toShape y same (.inr i) hx hz] at eq
  exact zero_ne_one (add_right_cancel eq)

end GroupOptimization.DeltaModularIP.Shared.Clique.TripleMinor

/-! # Independent terminal evaluations and restoring the other points -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Clique

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Block

variable {E M I T V : Type} {U X : Space E} {B H : Relations.Rel E M}
    {b D : ℕ} {p : M → M} {q : Arc M → E}
    {φ : I → M} {a : Set M}

def sample (E : Type) {M : Type} (a : Set M) : Bits (E ⊕ M) →ₗ[ZMod 2] Bits a :=
  (restrictCoords (ZMod 2) a).comp (marks E M)

def Sampled [Fintype E] [Fintype M] (H : Relations.Rel E M) (a : Set M) (p : a → a) :=
  H.map (sample E a) = Replication.copies ⊤ p ∧
    (∀ x ∈ H, sample E a x = 0 → marks E M x = 0) ∧
    4 ≤ (Set.range p).ncard

def SamplePairs [Fintype E] [Fintype M] (H : Relations.Rel E M) (a : Set M) :=
  ∀ w, Pair.Elementary (insideWords H) w →
    ∃ i j : a, ∀ x ∈ H, w ⬝ᵥ phys E M x = x (.inr i.val) + x (.inr j.val)

end GroupOptimization.DeltaModularIP.Shared.Clique

end

/-! # A common terminal evaluation in a family of pair readings -/

namespace GroupOptimization.DeltaModularIP.Shared.Clique

open Relations
open scoped Classical

/-- A pair reading vanishes on a coordinate unit only if that coordinate
is absent or cancels. In particular a nonzero value needs an endpoint. -/
private theorem endpoint {M : Type} {x y z : M}
    (nz : (Pi.single x 1 : Bits M) y + (Pi.single x 1 : Bits M) z ≠ 0) :
    x = y ∨ x = z := by
  by_contra! miss
  exact nz (by simp [miss.1.symm,miss.2.symm])

theorem anchor :
    open Finset Matrix Module Binary Function Cap Saturation in
    open Block in
    ∀ {I M : Type} [Fintype I] [Fintype M] (p : I → M)
      (h : Bits M →ₗ[ZMod 2] ZMod 2),
      4 ≤ (Set.range p).ncard →
      (∀ i, ∃ a b, ∀ v, h v + v (p i) = v (p a) + v (p b)) →
      ∃ j, ∀ v, h v = v (p j) := by
  intro I M _ _ p h many tests
  obtain ⟨_,i,rfl⟩ := Set.nonempty_of_ncard_ne_zero
    (show (Set.range p).ncard ≠ 0 by omega)
  obtain ⟨a,b,read⟩ := tests i
  by_cases ia : p i = p a
  · exact ⟨b,fun v ↦ add_right_cancel (show h v + v (p i) = v (p b) + v (p i) by
      rw [read,ia,add_comm])⟩
  by_cases ib : p i = p b
  · exact ⟨a,fun v ↦ add_right_cancel (show h v + v (p i) = v (p a) + v (p i) by
      rw [read,ib])⟩
  by_cases ab : p a = p b
  · refine ⟨i,fun v ↦ add_right_cancel (show h v + v (p i) = v (p i) + v (p i) by
      rw [read,ab,CharTwo.add_self_eq_zero,CharTwo.add_self_eq_zero])⟩
  -- A fourth point would force a pair to have at least three distinct endpoints.
  have miss : ¬ Set.range p ⊆ {p i,p a,p b} := by
    intro sub
    have eq : ({p i,p a,p b} : Set M).ncard = 3 := by
      rw [Set.ncard_insert_of_notMem (by simp [ia,ib]),Set.ncard_pair ab]
    have le := Set.ncard_le_ncard sub
    omega
  obtain ⟨_,⟨j,rfl⟩,out⟩ := Set.not_subset.mp miss
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff,not_or] at out
  obtain ⟨c,d,next⟩ := tests j
  have ci : p i = p c ∨ p i = p d := by
    apply endpoint
    rw [← next]
    have hi := read (Pi.single (p i) 1)
    intro zero
    simp [out.1] at zero
    simp [Ne.symm ia,Ne.symm ib,zero] at hi
  have ca : p a = p c ∨ p a = p d := by
    apply endpoint
    rw [← next]
    have ha := read (Pi.single (p a) 1)
    simp [ia,Ne.symm ab] at ha
    simp [out.2.1,ha]
  have cb : p b = p c ∨ p b = p d := by
    apply endpoint
    rw [← next]
    have hb := read (Pi.single (p b) 1)
    simp [ib,ab] at hb
    simp [out.2.2,hb]
  grind

end GroupOptimization.DeltaModularIP.Shared.Clique
