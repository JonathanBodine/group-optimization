import GroupOptimization.DeltaModularIP.Shared.Clique.Clean
import GroupOptimization.DeltaModularIP.Shared.Signed.Normalize

/-! # Replacing each star by links through a single contact -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Clique

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Block Signed

variable {M C E : Type} {n k l : ℕ} {T : C → Set M} {R : C → M → ZMod 2 → Prop}
    {r : C → M} {w : C → Bits M} {G H : Net (M ⊕ C)} {p : Bits (M ⊕ C)}
    {B : Node n → Set (M ⊕ C)}

def arms (T : C → Set M) (R : C → M → ZMod 2 → Prop) : Net (M ⊕ C) where
  adj
    | .inl x, .inr i, a => x ∈ T i ∧ R i x a
    | .inr i, .inl x, a => x ∈ T i ∧ R i x a
    | _, _, _ => False
  symm := by rintro (x|i) (y|j) b h <;> exact h
  ne := by rintro (x|i) (y|j) b h <;> first | exact False.elim h | simp

def Wire.bit (w : C → Bits M) (z : Wire T r) := w z.val.1 z.source + w z.val.1 z.target

def RootChoice (T : C → Set M) (r : C → M) :=
  ∀ i, (T i).Nonempty → r i ∈ T i

def Allowed (T : C → Set M) (R : C → M → ZMod 2 → Prop) (w : C → Bits M) :=
  ∀ i, ∀ x ∈ T i, R i x (w i x)

/-- A selected bit on every arm agrees with the prescribed signed edges
in the model, after undoing its switch. -/
structure ArmData (T : C → Set M) (H : Net (M ⊕ C)) (p : Bits (M ⊕ C))
    (B : Node n → Set (M ⊕ C)) (w : C → Bits M) (r : C → M) : Prop where
  roots : RootChoice T r
  ordinary : ∀ j, ∃ x, Sum.inl x ∈ B j
  internal : ∀ j i, Sum.inr i ∈ B j → Sum.inl (r i) ∈ B j ∧ H.adj (.inr i) (.inl (r i)) 0
  edge : ∀ ⦃x y a⦄, H.adj x y a → ∃ v i,
    ((x = .inl v ∧ y = .inr i) ∨ (y = .inl v ∧ x = .inr i)) ∧
      v ∈ T i ∧ w i v = p (.inr i) + a + p (.inl v)

end GroupOptimization.DeltaModularIP.Shared.Clique

end

/-! # Excluding the signed obstruction in each coordinate of the display -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Clique

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Block Signed

variable {M E : Type} {k l : ℕ} {U A W : Space E} {Q : Set E} {tag : E → E}
    {f : Bits E →ₗ[ZMod 2] Bits M} {g : Bits E →ₗ[ZMod 2] Bits (Fin k)}
    {β : Fin k} {σ : E → Bits M} {F : E → Set M} {w : E → Bits M} {r : E → M}

def offer (σ : E → Bits M) (F : E → Set M) (i : E) (x : M) (b : ZMod 2) :=
  b = σ i x ∨ x ∈ F i

structure ScalarSystem [Fintype M] (A : Space E) (tag : E → E)
    (f : Bits E →ₗ[ZMod 2] Bits M) (g : Bits E →ₗ[ZMod 2] Bits (Fin k))
    (β : Fin k) (σ : E → Bits M) (F : E → Set M) : Prop where
  inside : ∀ i, F i ⊆ boundary A tag f i
  exactBits : ∀ i, ∀ u ∈ boundary A tag f i, ∀ v ∈ boundary A tag f i, u ≠ v → ∀ b,
    Carries (privateSpace A tag i) f ((LinearMap.proj β).comp g) u v b ↔
      b = σ i u + σ i v ∨ u ∈ F i ∨ v ∈ F i
  fixed : ∀ i, (boundary A tag f i).Nonempty → F i = ∅ →
    ∀ x ∈ privateSpace A tag i, g x β = f x ⬝ᵥ σ i

end GroupOptimization.DeltaModularIP.Shared.Clique

end

/-! # Placing the pin classes in the incidence graph -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Clique

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Block Signed

variable {M E C : Type} {k l n s : ℕ} {A : Space E} {P : Set E} {tag : E → C}
    {f : Bits E →ₗ[ZMod 2] Bits M} {T : C → Set M} {q : Edge n → E}
    {p : M → M} {r : Fin n → M} {B X : Set (M ⊕ C)} {Y : Set M}
    {L : Fin n → Set (M ⊕ C)}

def stars (T : C → Set M) := arms T (fun _ _ _ ↦ True)

def retained (Y : Set M) : Set (M ⊕ C) := (Sum.inl '' Y)ᶜ

end GroupOptimization.DeltaModularIP.Shared.Clique

end

/-! # Assigning incidence centers to disjoint classes -/

namespace GroupOptimization.DeltaModularIP.Shared.Clique.Branches

open Function

variable {M C : Type} {n : ℕ} {T : C → Set M} {p : M → M} {s : Fin n → M}
    {t : Edge n → C} {i j : Fin n} {c : C}

def Heavy (T : C → Set M) (p : M → M) (s : Fin n → M) (i : Fin n) (c : C) :=
  ∃ x ∈ T c, ∃ y ∈ T c, x ≠ y ∧ p x = s i ∧ p y = s i

/-- First reserve centers that join two contacts in one class. Of the
remaining centers, use those assigned to a clique edge at its first end. -/
def Own (T : C → Set M) (p : M → M) (s : Fin n → M) (t : Edge n → C)
    (i : Fin n) (c : C) :=
  Heavy T p s i c ∨ ((∀ j, ¬ Heavy T p s j c) ∧ (∃ x ∈ T c, p x = s i) ∧
    ∃ e, t e = c ∧ e.val.1 = i)

def branch (T : C → Set M) (p : M → M) (s : Fin n → M) (t : Edge n → C)
    (i : Fin n) : Set (M ⊕ C) :=
  {v | Sum.elim (fun x ↦ p x = s i) (Own T p s t i) v}

theorem Own.hit (h : Own T p s t i c) : ∃ x ∈ T c, p x = s i := by
  rcases h with ⟨x,hx,_,_,_,px,_⟩|h
  · exact ⟨x,hx,px⟩
  exact h.2.1

variable [Fintype M]

/-- Any two other distinct contacts must include a member of the class. -/
theorem Heavy.meet (h : Heavy T p s i c) (size : (T c).ncard ≤ 3)
    {a b : M} (ha : a ∈ T c) (hb : b ∈ T c) (ne : a ≠ b) :
    p a = s i ∨ p b = s i := by
  obtain ⟨x,hx,y,hy,xy,px,py⟩ := h
  by_contra! none
  have dis : Disjoint ({a,b} : Set M) {x,y} := by
    apply Set.disjoint_left.mpr
    rintro v (rfl|rfl) (rfl|rfl) <;> tauto
  have sub : ({a,b} : Set M) ∪ {x,y} ⊆ T c := by
    rintro v ((rfl|rfl)|(rfl|rfl)) <;> assumption
  have count := (Set.ncard_le_ncard sub).trans size
  rw [Set.ncard_union_eq dis,Set.ncard_pair ne,Set.ncard_pair xy] at count
  contradiction

theorem Own.unique (h : Own T p s t i c) (k : Own T p s t j c)
    (size : (T c).ncard ≤ 3) (sep : Injective s) (labels : Injective t) : i = j := by
  rcases h with h|h <;> rcases k with k|k
  · obtain ⟨x,hx,y,hy,ne,px,py⟩ := h
    rcases k.meet size hx hy ne with eq|eq
    · exact sep (px.symm.trans eq)
    exact sep (py.symm.trans eq)
  · exact (k.1 _ h).elim
  · exact (h.1 _ k).elim
  obtain ⟨e,he,rfl⟩ := h.2.2
  obtain ⟨f,hf,rfl⟩ := k.2.2
  rw [labels (he.trans hf.symm)]

theorem covers (sep : Injective s) (e : Edge n) (size : (T (t e)).ncard ≤ 3)
    {a b : M} (ha : a ∈ T (t e)) (hb : b ∈ T (t e))
    (pa : p a = s e.val.1) (pb : p b = s e.val.2) :
    Own T p s t e.val.1 (t e) ∨ Own T p s t e.val.2 (t e) := by
  by_cases h : ∃ i, Heavy T p s i (t e)
  · obtain ⟨i,hi⟩ := h
    have ne : a ≠ b := fun eq ↦ e.property.ne (sep (pa.symm.trans (eq.symm ▸ pb)))
    rcases hi.meet size ha hb ne with eq|eq
    · exact .inl (.inl ((sep (pa.symm.trans eq)).symm ▸ hi))
    exact .inr (.inl ((sep (pb.symm.trans eq)).symm ▸ hi))
  exact .inl (.inr ⟨fun i hi ↦ h ⟨i,hi⟩,⟨a,ha,pa⟩,e,rfl,rfl⟩)

theorem apart (size : ∀ c, (T c).ncard ≤ 3) (sep : Injective s) (labels : Injective t) :
    Pairwise (fun i j ↦ Disjoint (branch T p s t i) (branch T p s t j)) := by
  intro i j ne
  apply Set.disjoint_left.mpr
  rintro (x|c) hi hj
  · exact ne (sep ((show p x = s i from hi).symm.trans hj))
  exact ne (Own.unique hi hj (size c) sep labels)

end GroupOptimization.DeltaModularIP.Shared.Clique.Branches

/-! # A balanced region in the public incidence graph -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Clique

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Block Signed

variable {M E : Type} {k l : ℕ} {U A W : Space E} {Q : Set E} {tag : E → E}
    {f : Bits E →ₗ[ZMod 2] Bits M} {g : Bits E →ₗ[ZMod 2] Bits (Fin k)}
    {β : Fin k} {σ : E → Bits M} {F : E → Set M} {w : E → Bits M} {r : E → M}

variable {n z : ℕ} {Y : Set M} {B : Set (M ⊕ E)}
    {P : Set E} {q : Edge n → E} {p : M → M} {r : Fin n → M}

def publicPart (B : Set (M ⊕ E)) := Sum.inl ⁻¹' B

/-- Every elementary traversal between two retained contacts has zero gain.
For a fully retained, positive-rank cell this holds on its entire private space. -/
structure Cleared (A : Space E) (tag : E → E) (f : Bits E →ₗ[ZMod 2] Bits M)
    (g : Bits E →ₗ[ZMod 2] Bits (Fin k)) (R : Set M) : Prop where
  through : ∀ i, ∀ u ∈ R, ∀ v ∈ R, u ≠ v → ∀ x,
    Pair.Elementary (privateSpace A tag i) x → f x = pair u v → g x = 0
  whole : ∀ i, (boundary A tag f i).Nonempty → boundary A tag f i ⊆ R →
    ∀ x ∈ privateSpace A tag i, g x = 0

structure Region [Fintype M] (A : Space E) (P : Set E) (tag : E → E)
    (f : Bits E →ₗ[ZMod 2] Bits M) (q : Edge n → E) (p : M → M) (r : Fin n → M)
    (Y : Set M) (B : Set (M ⊕ E)) : Prop where
  classes : ClassModel A P tag f q p r
  inside : B ⊆ retained Y
  closed : Closed (stars (boundary A tag f)) (retained Y) B
  away : ∀ i x, p x = p (r i) → x ∉ Y
  reps : ∀ i, r i ∈ publicPart B
  model : ∃ L : Fin n → Set (M ⊕ E), Full (stars (boundary A tag f)) L ∧
    (∀ i, L i ⊆ B) ∧ ∀ i x, Sum.inl x ∈ L i ↔ x ∈ publicPart B ∧ p x = p (r i)

end GroupOptimization.DeltaModularIP.Shared.Clique

end

/-! # Restricting the public equations to an interior region -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Clique

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Block Signed

variable {E M C : Type} {n s z k l : ℕ} {A U W : Space E} {tag : E → E}
    {f : Bits E →ₗ[ZMod 2] Bits M} {g : Bits E →ₗ[ZMod 2] Bits (Fin k)}
    {P Q : Set E} {Y R O : Set M} {B : Set (M ⊕ E)}
    {p : M → M} {r : Fin n → M} {q : Edge n → E} {β : Fin k}

def inners (T : C → Set M) (R : Set M) (i : C) : Set M :=
  if (T i ∩ R).Nontrivial then T i ∩ R else ∅

def fold (A : Space E) (f : Bits E →ₗ[ZMod 2] Bits M) (O : Set M) :=
  A ⊓ LinearMap.ker ((restrictCoords (ZMod 2) O).comp f)

def SeparateEnds (T : C → Set M) (R O : Set M) :=
  ∀ i j, (inners T R i).Nonempty → (inners T R j).Nonempty →
    ∀ v ∈ O, v ∈ T i → v ∈ T j → i = j

/-- The release needs to supply only the chosen links. It does not
assert anything about the remaining deleted contacts. -/
structure Slots (X : Space E) (S : Set E) (f : Bits E →ₗ[ZMod 2] Bits M)
    (g : Bits E →ₗ[ZMod 2] Bits (Fin k)) (T : Set M) (r : M) (h : M → Bits (Fin k))
    (J : Set E) (slot : M → E) : Prop where
  inside : J ⊆ S
  used : J.Nonempty → T.Nonempty
  indep : ∀ x ∈ X, support x ⊆ J → x = 0
  link : ∀ v ∈ T, v ≠ r → slot v ∈ S ∧ slot v ∉ J ∧
    ∃ x ∈ X, support x ⊆ insert (slot v) J ∧ x (slot v) = 1 ∧
      f x = pair r v ∧ g x = h v

end GroupOptimization.DeltaModularIP.Shared.Clique

end

/-! # Realizing an optional through gain on the two visible contacts -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Clique

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Block Signed

variable {E M C : Type} {n s z k l : ℕ} {A U W : Space E} {tag : E → E}
    {f : Bits E →ₗ[ZMod 2] Bits M} {g : Bits E →ₗ[ZMod 2] Bits (Fin k)}
    {P Q : Set E} {Y R O : Set M} {B : Set (M ⊕ E)}
    {p : M → M} {r : Fin n → M} {q : Edge n → E} {β : Fin k}

def ThroughBit (A : Space E) (tag : E → E) (f : Bits E →ₗ[ZMod 2] Bits M)
    (g : Bits E →ₗ[ZMod 2] Bits (Fin k)) (R O : Set M)
    (β : Fin k) (i : E) (_ : M) (a : ZMod 2) :=
  a = 0 ∨ ∃ u ∈ R, ∃ v ∈ R, u ≠ v ∧ ∃ x,
    Pair.Elementary (privateSpace (fold A f O) tag i) x ∧ f x = pair u v ∧ g x β = 1

end GroupOptimization.DeltaModularIP.Shared.Clique

end

/-! # The incidence graph on the retained public vertices -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Clique

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Block Signed

variable {M C : Type} {n : ℕ} {T : C → Set M} {B : Set (M ⊕ C)} {Y : Set M}

def trimPart (T : C → Set M) (B : Set (M ⊕ C)) :=
  B ∩ {x | Sum.elim (fun _ ↦ True) (fun i ↦ (inners T (publicPart B) i).Nonempty) x}

end GroupOptimization.DeltaModularIP.Shared.Clique

end

/-! # Eliminating all folded through gains in one more selection -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Clique

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Block Signed

variable {E M C : Type} {n s z k l : ℕ} {A U W : Space E} {tag : E → E}
    {f : Bits E →ₗ[ZMod 2] Bits M} {g : Bits E →ₗ[ZMod 2] Bits (Fin k)}
    {P Q : Set E} {Y R O : Set M} {B : Set (M ⊕ E)}
    {p : M → M} {r : Fin n → M} {q : Edge n → E} {β : Fin k}

def NoThroughGain (A : Space E) (tag : E → E) (f : Bits E →ₗ[ZMod 2] Bits M)
    (g : Bits E →ₗ[ZMod 2] Bits (Fin k)) (R Y : Set M) :=
  ∀ i, ∀ u ∈ R, ∀ v ∈ R, u ≠ v → ∀ x,
    Pair.Elementary (privateSpace (fold A f (R ∪ Y)ᶜ) tag i) x → f x = pair u v → g x = 0

end GroupOptimization.DeltaModularIP.Shared.Clique

end

/-! # A single old cell carries every visible pair of a folded component -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Clique

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Block Signed

variable {E M C : Type} {n s z k l : ℕ} {A U W : Space E} {tag : E → E}
    {f : Bits E →ₗ[ZMod 2] Bits M} {g : Bits E →ₗ[ZMod 2] Bits (Fin k)}
    {P Q : Set E} {Y R O : Set M} {B : Set (M ⊕ E)}
    {p : M → M} {r : Fin n → M} {q : Edge n → E} {β : Fin k}
    {X : Space E} {T : E → Set M} {t : E → E} {i j : E} {u v : M}

def Pieces (X : Space E) (t : E → E) :=
  Independent X t ∧ ∀ e, Component X (t ⁻¹' {t e})

def Focused (T : E → Set M) (tag t : E → E) (R : Set M) :=
  ∀ e e', t e = t e' → ∀ u ∈ T (tag e) ∩ R, ∀ v ∈ T (tag e') ∩ R,
    u ≠ v → tag e = tag e'

def exterior (O : Set M) : Set (M ⊕ C) :=
  {z | Sum.elim (fun x ↦ x ∈ O) (fun _ ↦ True) z}

def Coupled (T : E → Set M) (O : Set M) (i j : E) :=
  Joined (stars T) (exterior O) (.inr i) (.inr j)

def sees (X : Space E) (t : E → E) (f : Bits E →ₗ[ZMod 2] Bits M) (R : Set M)
    (i : E) := boundary X t f i ∩ R

def ParentCell (T : E → Set M) (tag t : E → E) (R : Set M) (i j : E) :=
  (∃ e, t e = i ∧ tag e = j) ∧
    ∀ e, t e = i → (T (tag e) ∩ R).Nonempty → tag e = j

end GroupOptimization.DeltaModularIP.Shared.Clique

end

/-! # Public readings of the folded components -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Clique

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Block Signed

variable {E M C : Type} {n s z k l : ℕ} {A U W : Space E} {tag : E → E}
    {f : Bits E →ₗ[ZMod 2] Bits M} {g : Bits E →ₗ[ZMod 2] Bits (Fin k)}
    {P Q : Set E} {Y R O : Set M} {B : Set (M ⊕ E)}
    {p : M → M} {r : Fin n → M} {q : Edge n → E} {β : Fin k}
    {X : Space E} {T : E → Set M} {t : E → E} {i j : E} {u v : M}

/-- The ordinary coordinates still use their original names. The
coordinates in Y and the gains will form the finite set of hub values. -/
structure Visible [Fintype M] (X : Space E) (t : E → E)
    (f : Bits E →ₗ[ZMod 2] Bits M) (g : Bits E →ₗ[ZMod 2] Bits (Fin k))
    (R Y : Set M) : Prop where
  pieces : Pieces X t
  apart : Disjoint R Y
  live : ∀ x ∈ X, support (f x) ⊆ R ∪ Y
  even : ∀ x ∈ X, ∑ v, f x v = 0
  small : ∀ i, (sees X t f R i).ncard ≤ 3
  pair : ∀ i, ∀ x, Pair.Elementary (privateSpace X t i) x →
    ∀ u ∈ R, ∀ v ∈ R, u ≠ v → f x u ≠ 0 → f x v ≠ 0 →
      f x = Relations.pair u v ∧ g x = 0
  three : ∀ i, 3 ≤ (sees X t f R i).ncard → ∀ x ∈ privateSpace X t i,
    support (f x) ⊆ R ∧ g x = 0

def Represents (T H : E → Set M) :=
  ∃ φ : E → E, Set.InjOn φ {i | (T i).Nonempty} ∧
    ∀ i, (T i).Nonempty → T i ⊆ H (φ i)

end GroupOptimization.DeltaModularIP.Shared.Clique

end

/-! # A folded display with witnesses for the original specified subclique -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Clique

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Block Signed

variable {E M C : Type} {n s z k l : ℕ} {A U W : Space E} {tag : E → E}
    {f : Bits E →ₗ[ZMod 2] Bits M} {g : Bits E →ₗ[ZMod 2] Bits (Fin k)}
    {P Q : Set E} {Y R O : Set M} {B : Set (M ⊕ E)}
    {p : M → M} {r : Fin n → M} {q : Edge n → E} {β : Fin k}
    {X : Space E} {T : E → Set M} {t : E → E} {i j : E} {u v : M}

structure Witnesses [Fintype M] (X : Space E) (f : Bits E →ₗ[ZMod 2] Bits M)
    (P : Set E) (q : Edge n → E) (p : M → M) (r : Fin n → M) : Prop where
  distinct : Injective (p ∘ r)
  pins : ∀ x ∈ X, support x ⊆ P → collapse p (f x) = 0
  pair : ∀ e, ∃ x ∈ X, support x ⊆ insert (q e) P ∧
    f x = Relations.pair (r e.val.1) (r e.val.2)

structure Folded [Fintype E] [Fintype M] (U X : Space E) (t : E → E)
    (f : Bits E →ₗ[ZMod 2] Bits M) (g : Bits E →ₗ[ZMod 2] Bits (Fin k))
    (R Y : Set M) (P : Set E) (q : Edge n → E) (p : M → M) (r : Fin n → M)
    (L : Fin n → Set (M ⊕ E)) : Prop where
  duality : dual U = X ⊓ LinearMap.ker f ⊓ LinearMap.ker g
  visible : Visible X t f g R Y
  labels : Witnesses X f P q p r
  away : ∀ i x, p x = p (r i) → x ∉ Y
  reps : ∀ i, r i ∈ R
  full : Full (stars (sees X t f R)) L
  ordinary : ∀ i x, Sum.inl x ∈ L i ↔ x ∈ R ∧ p x = p (r i)

end GroupOptimization.DeltaModularIP.Shared.Clique

end

/-! # Marks carried by the visible components -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Clique

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Block Signed

variable {E M C : Type} {n s z k l : ℕ} {A U W : Space E} {tag : E → E}
    {f : Bits E →ₗ[ZMod 2] Bits M} {g : Bits E →ₗ[ZMod 2] Bits (Fin k)}
    {P Q : Set E} {Y R O : Set M} {B : Set (M ⊕ E)}
    {p : M → M} {r : Fin n → M} {q : Edge n → E} {β : Fin k}
    {X : Space E} {T : E → Set M} {t : E → E} {i j : E} {u v : M}
    {L : Fin n → Set (M ⊕ E)}

abbrev Hub {M : Type} (Y : Set M) (k : ℕ) := Bits Y × Bits (Fin k)

def hub (Y : Set M) (f : Bits E →ₗ[ZMod 2] Bits M)
    (g : Bits E →ₗ[ZMod 2] Bits (Fin k)) (x : Bits E) : Hub Y k :=
  (fun y ↦ f x y.val,g x)

def Single (R : Set M) (v : M) (z : Bits M) :=
  v ∈ R ∧ R.indicator z = Pi.single v 1

def Spoke (X : Space E) (t : E → E) (f : Bits E →ₗ[ZMod 2] Bits M)
    (g : Bits E →ₗ[ZMod 2] Bits (Fin k)) (R Y : Set M) (i : E) (h : Hub Y k) :=
  ∃ x, Pair.Elementary (privateSpace X t i) x ∧ hub Y f g x = h ∧ ∃ v, Single R v (f x)

end GroupOptimization.DeltaModularIP.Shared.Clique

end

/-! # Projecting the ends of each arm to ordinary vertices -/

namespace GroupOptimization.DeltaModularIP.Shared.Clique.ArmPattern

open Relations Signed

variable {M C : Type} {n : ℕ} {T : C → Set M} {r : C → M} {w : C → Bits M}
  {H : Net (M ⊕ C)} {p : Bits (M ⊕ C)} {B : Node n → Set (M ⊕ C)}
  {x y : M ⊕ C} {a : ZMod 2} {j : Node n}

def base (r : C → M) : M ⊕ C → M := Sum.elim id r

theorem inside (data : ArmData T H p B w r) (hx : x ∈ B j) :
    Sum.inl (base r x) ∈ B j := by
  cases x with
  | inl => exact hx
  | inr i => exact (data.internal j i hx).1

private theorem root_value (data : ArmData T H p B w r) {i : C}
    (hi : Sum.inr i ∈ B j) : w i (r i) = p (.inr i) + p (.inl (r i)) := by
  obtain ⟨v,c,ends,_,val⟩ := data.edge (data.internal j i hi).2
  simp only [reduceCtorEq, Sum.inl.injEq, Sum.inr.injEq, false_and, false_or] at ends
  obtain ⟨rfl,rfl⟩ := ends
  simpa using val

/-- A non-collapsed arm gives a wire. Its bit is the sum of the two arm
labels at the center, so the contribution of that center cancels. -/
theorem wire (data : ArmData T H p B w r) {j' : Node n}
    (hx : x ∈ B j) (hy : y ∈ B j') (edge : H.adj x y a)
    (ne : base r x ≠ base r y) :
    ∃ e : Wire T r,
      ((e.source = base r x ∧ e.target = base r y) ∨
       (e.source = base r y ∧ e.target = base r x)) ∧
      e.bit w = a + p (.inl e.source) + p (.inl e.target) := by
  obtain ⟨v,i,ends,hit,val⟩ := data.edge edge
  have arm (neq : v ≠ r i) {l : Node n} (hi : Sum.inr i ∈ B l) :
      Wire.bit w (⟨(i,v),hit,neq⟩ : Wire T r) = a + p (.inl (r i)) + p (.inl v) := by
    change w i (r i) + w i v = _
    rw [root_value data hi,val]
    exact (show ∀ c d a b : ZMod 2, c + d + (c + a + b) = a + d + b by decide) _ _ _ _
  rcases ends with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact ⟨⟨(i,v),hit,ne⟩,.inr ⟨rfl,rfl⟩,arm ne hy⟩
  · exact ⟨⟨(i,v),hit,ne.symm⟩,.inl ⟨rfl,rfl⟩,arm ne.symm hx⟩

theorem crossing (model : SimpleExtra H B) (data : ArmData T H p B w r) (s : Link n) :
    ∃ e : Wire T r, Between Wire.source Wire.target
      (Sum.inl ⁻¹' B (src s)) (Sum.inl ⁻¹' B (dst s)) e ∧
      e.bit w + p (.inl e.source) + p (.inl e.target) = flag s := by
  have ne : src s ≠ dst s := by cases s <;> simp [src,dst]
  have link : Joins H (B (src s)) (B (dst s)) (flag s) := by
    cases s with
    | inl => exact model.link _ _ ne
    | inr i => exact model.extra i
  obtain ⟨x,hx,y,hy,edge⟩ := link
  have ax := inside data hx
  have by' := inside data hy
  have diff : base r x ≠ base r y := by
    intro eq
    rw [eq] at ax
    exact Set.disjoint_left.mp (model.apart ne) ax by'
  obtain ⟨e,ends,val⟩ := wire data hx hy edge diff
  refine ⟨e,?_,?_⟩
  · rcases ends with ⟨left,right⟩|⟨left,right⟩
    · exact .inl ⟨left.symm ▸ ax,right.symm ▸ by'⟩
    · exact .inr ⟨right.symm ▸ ax,left.symm ▸ by'⟩
  rw [val]
  exact (show ∀ a b c : ZMod 2, a + b + c + b + c = a by decide) _ _ _

end GroupOptimization.DeltaModularIP.Shared.Clique.ArmPattern

/-! # The signed model induces a pattern on the rooted wires -/

namespace GroupOptimization.DeltaModularIP.Shared.Clique

open Relations Signed

namespace ArmPattern

variable {M C : Type} {n : ℕ} {T : C → Set M} {r : C → M} {w : C → Bits M}
  {H : Net (M ⊕ C)} {p : Bits (M ⊕ C)} {B : Node n → Set (M ⊕ C)}

def internal (B : Node n → Set (M ⊕ C)) (w : C → Bits M) (p : Bits (M ⊕ C)) :
    Set (Wire T r) :=
  {e | (∃ j, Sum.inl e.source ∈ B j ∧ Sum.inl e.target ∈ B j) ∧
    e.bit w = p (.inl e.source) + p (.inl e.target)}

/-- A function constant on internal wires extends by the value at each
root and is constant along the original clean paths. -/
theorem constant (data : ArmData T H p B w r) {y : Bits M}
    (same : ∀ e : Wire T r, e ∈ internal B w p → y e.source = y e.target)
    {j : Node n} {x z : M ⊕ C} {a : ZMod 2} {S : Set (M ⊕ C)}
    {d : ℕ} {c : Cost (M ⊕ C)}
    (path : Trip H.clean c x z a S d) (sub : S ⊆ B j) :
    y (base r x) = y (base r z) := by
  induction path with
  | nil => rfl
  | @step x u z b a S d adj _ tail ih =>
    obtain ⟨hx,rest⟩ := Set.insert_subset_iff.mp sub
    apply Eq.trans _ (ih rest)
    by_cases eq : base r x = base r u
    · rw [eq]
    have hu := rest tail.left
    obtain ⟨e,ends,val⟩ := wire data hx hu adj.1 eq
    rw [adj.2,zero_add] at val
    have ax := inside data hx
    have au := inside data hu
    rcases ends with ⟨left,right⟩ | ⟨left,right⟩
    · have he := same e ⟨⟨j,left.symm ▸ ax,right.symm ▸ au⟩,val⟩
      rwa [left,right] at he
    · have he := same e ⟨⟨j,left.symm ▸ au,right.symm ▸ ax⟩,val⟩
      rw [left,right] at he
      exact he.symm

end ArmPattern

open ArmPattern in
theorem armPattern :
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open Block in
    ∀ {M C : Type} {n : ℕ} (T : C → Set M) (H : Net (M ⊕ C)) (p : Bits (M ⊕ C))
      (B : Node n → Set (M ⊕ C)) (w : C → Bits M) (r : C → M),
      SimpleExtra H B → ArmData T H p B w r →
      ∃ J q, Pattern (Wire.source (T := T) (r := r)) Wire.target (Wire.bit w)
        (fun j ↦ Sum.inl ⁻¹' B j) J q (p ∘ Sum.inl) := by
  intro M C n T H p B w r model data
  choose q spec using crossing model data
  refine ⟨internal B w p,q,⟨data.ordinary,?_,fun _ h ↦ h.1,?_,fun s ↦ (spec s).1⟩,
    fun _ h ↦ h.2,fun s ↦ (spec s).2⟩
  · intro i j ne
    exact Set.disjoint_left.mpr fun _ hx hy ↦ Set.disjoint_left.mp (model.apart ne) hx hy
  intro y same j x hx z hz
  obtain ⟨_,_,sub,path⟩ := model.tree j (.inl x) hx (.inl z) hz
  exact constant data same path sub

end GroupOptimization.DeltaModularIP.Shared.Clique

/-! # Isolating deleted centers and locating ordinary vertices -/

namespace GroupOptimization.DeltaModularIP.Shared.Clique

open Finset Signed
open scoped Classical

namespace Centers

variable {M C : Type} {T : C → Set M} {X S : Set (M ⊕ C)}
    {Y : Set M} {x y : M ⊕ C} {w : Cost (M ⊕ C)} {a : ZMod 2} {d : ℕ}

def labels (T : C → Set M) : M ⊕ C → Set M
  | .inl x => {x}
  | .inr i => T i

theorem cover [Fintype M] [Fintype C] (small : ∀ i, (T i).ncard ≤ 3)
    (X : Set (M ⊕ C)) : ∃ Y, Y.ncard ≤ 3 * X.ncard ∧ ∀ x ∈ X, labels T x ⊆ Y := by
  let F := fun x ↦ (labels T x).toFinset
  refine ⟨↑(X.toFinset.biUnion F),?_,?_⟩
  · rw [Set.ncard_coe_finset,Set.ncard_eq_toFinset_card',mul_comm]
    refine card_biUnion_le.trans ?_
    calc
      _ ≤ ∑ _ ∈ X.toFinset, 3 := by
        apply sum_le_sum
        intro x _
        rw [show (F x).card = (labels T x).ncard from (Set.ncard_eq_toFinset_card' _).symm]
        cases x with
        | inl => simp [labels]
        | inr i => exact small i
      _ = _ := by simp
  · intro x hx z hz
    exact mem_biUnion.mpr ⟨x,Set.mem_toFinset.mpr hx,Set.mem_toFinset.mpr hz⟩

/-- Every surviving edge has both endpoints outside the original deletion. -/
theorem avoids (cover : ∀ x ∈ X, labels T x ⊆ Y)
    (edge : (stars T).adj x y a) (hx : x ∈ retained Y) (hy : y ∈ retained Y) :
    y ∈ Xᶜ := by
  intro hit
  cases y with
  | inl z => exact hy ⟨z,cover _ hit (Set.mem_singleton _),rfl⟩
  | inr i =>
    cases x with
    | inl z => exact hx ⟨z,cover _ hit edge.1,rfl⟩
    | inr => exact False.elim edge

theorem outside (cover : ∀ x ∈ X, labels T x ⊆ Y) (path : Trip (stars T) w x y a S d)
    (start : x ∈ Xᶜ) (keep : S ⊆ retained Y) : S ⊆ Xᶜ := by
  induction path with
  | nil => exact Set.singleton_subset_iff.mpr start
  | step edge _ tail ih =>
    obtain ⟨hx,rest⟩ := Set.insert_subset_iff.mp keep
    exact Set.insert_subset start (ih (avoids cover edge hx (rest tail.left)) rest)

theorem same (none : ¬ ∃ x, Sum.inl x ∈ S)
    (path : Trip (stars T) w x y a X d) (sub : X ⊆ S) : x = y := by
  cases path with
  | nil => rfl
  | @step x z _ _ _ _ _ adj _ tail =>
    exfalso
    cases x with
    | inl u => exact none ⟨u,sub (Set.mem_insert _ _)⟩
    | inr i =>
      cases z with
      | inl v => exact none ⟨v,sub (Set.mem_insert_of_mem _ tail.left)⟩
      | inr => exact False.elim adj

end Centers

theorem dropCenters :
    open Matrix Module Binary Function Cap Saturation in
    open Relations Block in
    ∀ {M C : Type} [Fintype M] [Fintype C] (T : C → Set M) (X B : Set (M ⊕ C)),
      (∀ i, (T i).ncard ≤ 3) → B ⊆ Xᶜ → Closed (stars T) Xᶜ B →
      ∃ Y : Set M, Y.ncard ≤ 3*X.ncard ∧
        Closed (stars T) (retained Y) (B ∩ retained Y) := by
  intro M C _ _ T X B small sub closed
  obtain ⟨Y,size,cover⟩ := Centers.cover small X
  refine ⟨Y,size,?_⟩
  intro x hx y hy a S path keep
  exact Set.subset_inter (closed x hx.1 y hy.1 a S path
    (Centers.outside cover path (sub hx.1) keep)) keep

theorem touchesOrdinary :
    open Matrix Module Binary Function Cap Saturation in
    open Relations Block in
    ∀ {M C : Type} [Fintype M] [Fintype C] {n : ℕ} (T : C → Set M)
      (L : Fin n → Set (M ⊕ C)), (∀ i, (T i).ncard ≤ 3) → 5 ≤ n → Full (stars T) L →
      ∀ i, ∃ x, Sum.inl x ∈ L i := by
  intro M C _ _ n T L small big full i
  by_contra none
  obtain ⟨x|c,hx⟩ := full.1 i
  · exact none ⟨x,hx⟩
  let D : Set (M ⊕ C) := Sum.inl '' T c
  have cover : ({i}ᶜ : Set (Fin n)) ⊆ {j | ¬ Disjoint (L j) D} := by
    intro j hj
    obtain ⟨_,u,hu,v,hv,edge⟩ := full.2.2.2 i j (Ne.symm (show j ≠ i from hj))
    obtain ⟨_,_,sub,path⟩ := full.2.2.1 i _ hx _ hu
    obtain rfl := Centers.same none path sub
    cases v with
    | inl z => exact Set.not_disjoint_iff.mpr ⟨_,hv,z,edge.1,rfl⟩
    | inr => exact False.elim edge
  have bound := (Set.ncard_le_ncard cover).trans ((touched L full.2.1 D).trans
    ((show D.ncard ≤ (T c).ncard from Set.ncard_image_le).trans (small c)))
  rw [Set.ncard_compl,Set.ncard_singleton,Nat.card_fin] at bound
  omega

end GroupOptimization.DeltaModularIP.Shared.Clique

/-! # Choosing contact roots and labels for the arms of a simple model -/

namespace GroupOptimization.DeltaModularIP.Shared.Clique

open Function Relations Signed
open scoped Classical

namespace ArmChoice

variable {M C : Type} {n : ℕ} {T : C → Set M} {R : C → M → ZMod 2 → Prop}
    {H : Net (M ⊕ C)} {p : Bits (M ⊕ C)} {B : Node n → Set (M ⊕ C)}

private theorem first {V : Type} {G : Net V} {S : Set V} {x y : V}
    (path : Joined G.clean S x y) (ne : x ≠ y) : ∃ z ∈ S, G.adj x z 0 := by
  obtain ⟨b,L,sub,h⟩ := path
  unfold Signed.Path at h
  generalize (0 : ℕ) = d at h
  cases h with
  | nil => exact (ne rfl).elim
  | step adj _ tail =>
    exact ⟨_,sub (Set.mem_insert_of_mem _ tail.left),adj.2 ▸ adj.1⟩

theorem neighbor (sub : H.Sub ((arms T R).shift p)) (model : SimpleExtra H B)
    {j : Node n} {i : C} (hi : Sum.inr i ∈ B j) :
    ∃ x ∈ T i, Sum.inl x ∈ B j ∧ H.adj (.inr i) (.inl x) 0 := by
  have other : ∃ v ∈ B j, Sum.inr i ≠ v := by
    obtain ⟨u,hu,v,hv,ne⟩ := model.room j
    by_cases same : Sum.inr i = u
    · exact ⟨v,hv,same.symm ▸ ne⟩
    exact ⟨u,hu,same⟩
  obtain ⟨v,hv,ne⟩ := other
  obtain ⟨x|t,hx,edge⟩ := first (model.tree j _ hi _ hv) ne
  · exact ⟨x,(sub edge).1,hx,edge⟩
  exact False.elim (sub edge)

theorem root [Nonempty M] (sub : H.Sub ((arms T R).shift p)) (model : SimpleExtra H B)
    (i : C) : ∃ x, ((T i).Nonempty → x ∈ T i) ∧
      ∀ j, Sum.inr i ∈ B j → Sum.inl x ∈ B j ∧ H.adj (.inr i) (.inl x) 0 := by
  by_cases used : ∃ j, Sum.inr i ∈ B j
  · obtain ⟨j,hj⟩ := used
    obtain ⟨x,hx,mem,edge⟩ := neighbor sub model hj
    refine ⟨x,fun _ ↦ hx,fun l hl ↦ ⟨?_,edge⟩⟩
    have eq : j = l := by_contra fun ne ↦ Set.disjoint_left.mp (model.apart ne) hj hl
    exact eq ▸ mem
  have possible : ∃ x, (T i).Nonempty → x ∈ T i := by
    by_cases h : (T i).Nonempty
    · obtain ⟨x,hx⟩ := h
      exact ⟨x,fun _ ↦ hx⟩
    exact ⟨Classical.arbitrary M,fun non ↦ (h non).elim⟩
  obtain ⟨x,hx⟩ := possible
  exact ⟨x,hx,fun j hj ↦ (used ⟨j,hj⟩).elim⟩

theorem label (possible : ∀ i, ∀ x ∈ T i, ∃ a, R i x a)
    (sub : H.Sub ((arms T R).shift p)) (model : SimpleExtra H B)
    (i : C) (x : M) : ∃ b, (x ∈ T i → R i x b) ∧
      ∀ a, H.adj (.inr i) (.inl x) a → b = p (.inr i) + a + p (.inl x) := by
  by_cases used : ∃ a, H.adj (.inr i) (.inl x) a
  · obtain ⟨a,ha⟩ := used
    exact ⟨_,fun _ ↦ (sub ha).2,fun c hc ↦ by rw [model.unique ha hc]⟩
  have free : ∃ b, x ∈ T i → R i x b := by
    by_cases mem : x ∈ T i
    · obtain ⟨b,hb⟩ := possible i x mem
      exact ⟨b,fun _ ↦ hb⟩
    exact ⟨0,fun hx ↦ (mem hx).elim⟩
  obtain ⟨b,hb⟩ := free
  exact ⟨b,hb,fun a ha ↦ (used ⟨a,ha⟩).elim⟩

end ArmChoice

theorem chooseArms :
    open Finset Matrix Module Binary Cap Saturation in
    open Block in
    ∀ {M C : Type} [Nonempty M] {n : ℕ} (T : C → Set M) (R : C → M → ZMod 2 → Prop),
      (∀ i, ∀ x ∈ T i, ∃ a, R i x a) →
      ∀ (p : Bits (M ⊕ C)) (H : Net (M ⊕ C)) (B : Node n → Set (M ⊕ C)),
      H.Sub ((arms T R).shift p) → SimpleExtra H B →
      ∃ w r, Allowed T R w ∧ ArmData T H p B w r := by
  intro M C _ n T R possible p H B sub model
  choose r roots internal using ArmChoice.root sub model
  choose w allowed edge using ArmChoice.label possible sub model
  refine ⟨w,r,allowed,roots,?_,fun j i ↦ internal i j,?_⟩
  · intro j
    obtain ⟨x|i,h⟩ := model.active j
    · exact ⟨x,h⟩
    exact ⟨r i,(internal i j h).1⟩
  rintro (x|i) (y|j) a adj
  · exact False.elim (sub adj)
  · exact ⟨x,j,.inl ⟨rfl,rfl⟩,(sub adj).1,edge j x a (H.symm adj)⟩
  · exact ⟨y,i,.inr ⟨rfl,rfl⟩,(sub adj).1,edge i y a adj⟩
  exact False.elim (sub adj)

end GroupOptimization.DeltaModularIP.Shared.Clique

/-! # Choosing untouched branches in the common part -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Clique

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Signed

theorem keepBranches :
    open Relations Block in
    ∀ {V : Type} [Fintype V] {n s : ℕ} (G : Net V) (L : Fin n → Set V)
      (D B : Set V), Full G L → Closed G D (B ∩ D) →
      s + Dᶜ.ncard ≤ {i | (L i ∩ B).Nonempty}.ncard →
      ∃ a : Fin s ↪o Fin n, (∀ i, L (a i) ⊆ D) ∧ Full G (fun i ↦ L (a i) ∩ (B ∩ D)) := by
  intro V _ n s G L D B full closed many
  let S := {i | (L i ∩ B).Nonempty}
  let X := {i | ¬ Disjoint (L i) Dᶜ}
  have good : s ≤ (S \ X).ncard := by
    have ub : X.ncard ≤ Dᶜ.ncard := touched L full.2.1 Dᶜ
    have cover : S ⊆ (S \ X) ∪ X := by
      intro i hi
      by_cases bad : i ∈ X
      · exact .inr bad
      exact .inl ⟨hi,bad⟩
    have size := (Set.ncard_le_ncard cover).trans (Set.ncard_union_le _ _)
    change s + Dᶜ.ncard ≤ S.ncard at many
    omega
  obtain ⟨T,sub,card⟩ := Set.exists_subset_card_eq good
  have h : T.toFinset.card = s := by
    rw [Set.toFinset_card,← Nat.card_eq_fintype_card,Nat.card_coe_set_eq,card]
  let a := T.toFinset.orderEmbOfFin h
  have hit (i : Fin s) : a i ∈ S \ X :=
    sub (Set.mem_toFinset.mp (T.toFinset.orderEmbOfFin_mem h i))
  have safe (i : Fin s) : L (a i) ⊆ D := by
    intro x hx
    by_contra bad
    exact (hit i).2 (Set.not_disjoint_iff.mpr ⟨x,hx,bad⟩)
  have model : Full G (L ∘ a) :=
    ⟨fun i ↦ full.1 _,fun _ _ d ↦ full.2.1 (a.injective.ne d),fun i ↦ full.2.2.1 _,
      fun _ _ d ↦ full.2.2.2 _ _ (a.injective.ne d)⟩
  refine ⟨a,safe,closedModel G (L ∘ a) D _ model closed safe ?_⟩
  intro i
  obtain ⟨x,hx,mem⟩ := (hit i).1
  exact ⟨x,hx,mem,safe i hx⟩

end GroupOptimization.DeltaModularIP.Shared.Clique

end

/-! # Connectivity of folded components through exterior contacts -/

namespace GroupOptimization.DeltaModularIP.Shared.Clique

open Relations Function Signed Finset
open scoped Classical

variable {E M : Type} {A : Space E} {tag : E → E} {f : Bits E →ₗ[ZMod 2] Bits M}
    {x : Bits E} {v : M} {O : Set M}

theorem Independent.boundary_witness [Fintype E] (split : Independent A tag)
    (hx : x ∈ A) (hit : f x v ≠ 0) : ∃ e ∈ support x, v ∈ boundary A tag f (tag e) := by
  let w (i : E) := (tag ⁻¹' {i}).indicator x
  have total : ∑ i, w i = x := by
    funext e
    simp only [Finset.sum_apply]
    rw [sum_eq_single_of_mem (tag e) (mem_univ _)]
    · exact Set.indicator_of_mem (show e ∈ tag ⁻¹' {tag e} from rfl) x
    intro i _ ne
    exact Set.indicator_of_notMem (show e ∉ tag ⁻¹' {i} from Ne.symm ne) x
  simp only [← total,map_sum,Finset.sum_apply] at hit
  obtain ⟨i,_,hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero hit
  have mem : w i ∈ privateSpace A tag i :=
    Wing.mem_center_iff.mpr ⟨split {i} x hx,fun _ he ↦ Set.indicator_of_notMem he x⟩
  have nz : w i ≠ 0 := fun eq ↦ hi (by rw [eq,map_zero]; rfl)
  obtain ⟨e,he⟩ := Function.ne_iff.mp nz
  have inside : e ∈ tag ⁻¹' {i} := by
    by_contra out
    exact he (Set.indicator_of_notMem out x)
  refine ⟨e,fun zero ↦ he ((Set.indicator_of_mem inside x).trans zero),?_⟩
  rw [show tag e = i from inside]
  exact ⟨_,⟨w i,mem,rfl⟩,hi⟩

namespace Coupled

variable {T : E → Set M} {i j l : E}

theorem via (h : Coupled T O i j) (hv : v ∈ O) (hj : v ∈ T j) (hl : v ∈ T l) :
    Coupled T O i l := by
  have first := Signed.Joined.extend h (z := Sum.inl v) (b := 0)
    (show (stars T).adj (.inr j) (.inl v) 0 from ⟨hj,trivial⟩) hv
  exact first.extend (z := Sum.inr l) (b := 0) ⟨hl,trivial⟩ trivial

/-- No exterior coordinate can receive a contribution from both sides
of a union of whole connected components of the exterior graph. -/
theorem closed [Fintype E] (split : Independent A tag) (f : Bits E →ₗ[ZMod 2] Bits M)
    (O : Set M) (i : E) :
    ClosedOn (fold A f O) (tag ⁻¹' {j | Coupled (boundary A tag f) O i j}) := by
  let S := {j | Coupled (boundary A tag f) O i j}
  intro x hx
  let y := (tag ⁻¹' S).indicator x
  have hy : y ∈ A := split S x hx.1
  refine ⟨hy,LinearMap.mem_ker.mpr ?_⟩
  funext v
  have zero : f x v = 0 := congrFun (LinearMap.mem_ker.mp hx.2) v
  change f y v = 0
  by_contra hit
  obtain ⟨e,he,ve⟩ := split.boundary_witness hy hit
  have inside : tag e ∈ S := by
    by_contra out
    exact he (Set.indicator_of_notMem (show e ∉ tag ⁻¹' S from out) x)
  have other : f (x-y) v ≠ 0 := by
    rw [map_sub,Pi.sub_apply,zero,zero_sub,neg_ne_zero]
    exact hit
  obtain ⟨d,hd,vd⟩ := split.boundary_witness (A.sub_mem hx.1 hy) other
  have reach : d ∈ tag ⁻¹' S := via inside v.property ve vd
  exact hd (sub_eq_zero.mpr (Set.indicator_of_mem reach x).symm)

end Coupled

theorem foldConnections :
    open Matrix Module Binary Cap Saturation in
    open Block in
    ∀ {E M : Type} [Fintype E] (A : Space E) (tag t : E → E)
      (f : Bits E →ₗ[ZMod 2] Bits M) (O : Set M),
      Independent A tag → Pieces (fold A f O) t →
      ∀ e e', t e = t e' → Coupled (boundary A tag f) O (tag e) (tag e') := by
  intro E M _ A tag t f O split pieces e e' eq
  let S := tag ⁻¹' {j | Coupled (boundary A tag f) O (tag e) j}
  let D := t ⁻¹' {t e}
  have inside : e ∈ S := Signed.Joined.refl trivial
  have component : Component (fold A f O) D := pieces.2 e
  have closed : ClosedOn (fold A f O) (D ∩ S) := by
    intro x hx
    have same : (D ∩ S).indicator x = D.indicator (S.indicator x) := by
      funext i
      by_cases hi : i ∈ D <;> simp [Set.indicator,hi]
    rw [same]
    exact component.2.1 _ (Coupled.closed split f O (tag e) x hx)
  have all := component.2.2 _ Set.inter_subset_left ⟨e,rfl,inside⟩ closed
  exact (all.symm.subset (show e' ∈ D from eq.symm)).2

end GroupOptimization.DeltaModularIP.Shared.Clique

/-! # Distinct retained contacts of a folded component share an old cell -/

namespace GroupOptimization.DeltaModularIP.Shared.Clique

open Relations Signed

variable {M E : Type} {T : E → Set M} {B : Set (M ⊕ E)} {Y : Set M}
    {i j : E} {u v : M}

private theorem first_contact {y : M ⊕ E} {b : ZMod 2} {S : Set (M ⊕ E)}
    (path : Signed.Path (stars T) (.inr i) y b S) (ne : Sum.inr i ≠ y) :
    ∃ x, Sum.inl x ∈ S := by
  unfold Signed.Path at path
  generalize (0 : ℕ) = d at path
  cases path with
  | nil => exact (ne rfl).elim
  | @step _ z _ _ _ _ _ adj _ tail =>
    cases z with
    | inl x => exact ⟨x,.inr tail.left⟩
    | inr _ => exact False.elim adj

/-- Adjoining the two distinct contacts makes a simple path between
vertices of the closed region. Every ordinary vertex on the old path
would have to belong both to the region and to its exterior. -/
theorem Coupled.focus (path : Coupled T (publicPart B ∪ Y)ᶜ i j)
    (sub : B ⊆ retained Y) (closed : Closed (stars T) (retained Y) B)
    (hu : u ∈ T i ∩ publicPart B) (hv : v ∈ T j ∩ publicPart B) (ne : u ≠ v) :
    i = j := by
  obtain ⟨b,S,ext,p⟩ := path
  have outside (x : M) (hx : Sum.inl x ∈ S) : x ∉ publicPart B ∪ Y := ext hx
  have keep : S ⊆ retained Y := by
    rintro _ h ⟨x,hx,rfl⟩
    exact outside x h (.inr hx)
  have start : Sum.inl u ∉ S := fun h ↦ outside u h (.inl hu.2)
  have stop : Sum.inl v ∉ insert (Sum.inl u) S := by
    rintro (eq|h)
    · exact ne (Sum.inl.inj eq.symm)
    exact outside v h (.inl hv.2)
  have left := Signed.Path.step
    (show (stars T).adj (.inl u) (.inr i) 0 from ⟨hu.1,trivial⟩) start p
  have full := Signed.Path.step
    (show (stars T).adj (.inl v) (.inr j) 0 from ⟨hv.1,trivial⟩) stop left.reverse
  have all := closed (.inl v) hv.2 (.inl u) hu.2 _ _ full
    (Set.insert_subset_iff.mpr ⟨sub hv.2,Set.insert_subset_iff.mpr ⟨sub hu.2,keep⟩⟩)
  by_contra diff
  obtain ⟨x,hx⟩ := first_contact p (fun h ↦ diff (Sum.inr.inj h))
  exact outside x hx (.inl (all (.inr (.inr hx))))

theorem foldFocus :
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open Block in
    ∀ {E M : Type} [Fintype E] (A : Space E) (tag t : E → E)
      (f : Bits E →ₗ[ZMod 2] Bits M) (Y : Set M) (B : Set (M ⊕ E)),
      Independent A tag → Pieces (fold A f (publicPart B ∪ Y)ᶜ) t →
      B ⊆ retained Y → Closed (stars (boundary A tag f)) (retained Y) B →
      Focused (boundary A tag f) tag t (publicPart B) := by
  intro E M _ A tag t f Y B split pieces sub closed e e' same u hu v hv ne
  have path := foldConnections A tag t f _ split pieces e e' same
  exact path.focus sub closed hu hv ne

end GroupOptimization.DeltaModularIP.Shared.Clique

/-! # Independence of simultaneous pins after folding public contacts -/

namespace GroupOptimization.DeltaModularIP.Shared.Clique.FoldList

open Relations Block Binary Function Finset
open scoped Classical

variable {E M C : Type} {k : ℕ} {A : Space E} {tag : E → C}
    {f : Bits E →ₗ[ZMod 2] Bits M} {g : Bits E →ₗ[ZMod 2] Bits (Fin k)}
    {R O : Set M} {r : C → M} {h : C → M → Bits (Fin k)}
    {J : C → Set E} {slot : C → M → E}

theorem kernels (A : Space E) (f : Bits E →ₗ[ZMod 2] Bits M) (O : Set M) :
    fold A f O ⊓ LinearMap.ker f = A ⊓ LinearMap.ker f := by
  apply le_antisymm (inf_le_inf inf_le_left le_rfl)
  intro x hx
  refine ⟨⟨hx.1,LinearMap.mem_ker.mpr ?_⟩,hx.2⟩
  rw [LinearMap.comp_apply,LinearMap.mem_ker.mp hx.2,map_zero]

theorem independent [Fintype C] (split : Independent A tag)
    (sep : SeparateEnds (boundary A tag f) R O)
    (rel : ∀ i, Slots (privateSpace (fold A f O) tag i) (tag ⁻¹' {i}) f g
      (inners (boundary A tag f) R i) (r i) (h i) (J i) (slot i))
    (x : Bits E) (hx : x ∈ fold A f O) (sub : support x ⊆ {e | e ∈ J (tag e)}) : x = 0 := by
  let w (i : C) := (tag ⁻¹' {i}).indicator x
  have total : ∑ i, w i = x := by
    funext e
    simp only [Finset.sum_apply]
    rw [sum_eq_single_of_mem (tag e) (mem_univ _)]
    · exact Set.indicator_of_mem (show e ∈ tag ⁻¹' {tag e} from rfl) x
    intro i _ ne
    exact Set.indicator_of_notMem (show e ∉ tag ⁻¹' {i} from Ne.symm ne) x
  have localMem (i) : w i ∈ privateSpace A tag i :=
    Wing.mem_center_iff.mpr ⟨split {i} x hx.1,fun _ he ↦ Set.indicator_of_notMem he x⟩
  have pins (i) : support (w i) ⊆ J i := by
    intro e he
    have inside : e ∈ tag ⁻¹' {i} := by
      by_contra out
      exact he (Set.indicator_of_notMem out x)
    have nz : x e ≠ 0 := fun zero ↦ he ((Set.indicator_of_mem inside x).trans zero)
    rw [← (show tag e = i from inside)]
    exact sub nz
  have active (i) (v : M) (hit : f (w i) v ≠ 0) :
      (inners (boundary A tag f) R i).Nonempty ∧ v ∈ boundary A tag f i := by
    have nz : w i ≠ 0 := fun eq ↦ hit (by rw [eq,map_zero]; rfl)
    obtain ⟨e,he⟩ := Function.ne_iff.mp nz
    exact ⟨(rel i).used ⟨e,pins i he⟩,_,⟨w i,localMem i,rfl⟩,hit⟩
  -- An outside coordinate can receive a contribution from at most one cell.
  have vanish (i) (v) (hv : v ∈ O) : f (w i) v = 0 := by
    by_contra hit
    obtain ⟨ai,vi⟩ := active i v hit
    have zero : f x v = 0 := congrFun (LinearMap.mem_ker.mp hx.2) ⟨v,hv⟩
    simp only [← total,map_sum,Finset.sum_apply] at zero
    rw [sum_eq_single_of_mem i (mem_univ _)] at zero
    · exact hit zero
    intro j _ ne
    by_contra bad
    obtain ⟨aj,vj⟩ := active j v bad
    exact ne (sep j i aj ai v hv vj vi)
  rw [← total]
  apply sum_eq_zero
  intro i _
  apply (rel i).indep _ _ (pins i)
  exact ⟨⟨(localMem i).1,LinearMap.mem_ker.mpr
    (funext fun v ↦ vanish i v v.property)⟩,(localMem i).2⟩

end GroupOptimization.DeltaModularIP.Shared.Clique.FoldList

/-! # One old cell supplies all retained coordinates of a visible pair -/

namespace GroupOptimization.DeltaModularIP.Shared.Clique

open Relations Function Finset

theorem findPrimary :
    open Matrix Module Binary Cap Saturation in
    open scoped Classical in
    open Block Signed in
    ∀ {E M : Type} [Fintype E] (A X : Space E) (tag t : E → E)
      (f : Bits E →ₗ[ZMod 2] Bits M) (R : Set M),
      X ≤ A → Independent A tag → Focused (boundary A tag f) tag t R →
      ∀ i, (sees X t f R i).Nontrivial → ∃ j, ParentCell (boundary A tag f) tag t R i j ∧
        sees X t f R i ⊆ boundary A tag f j ∩ R ∧
        ∀ x ∈ privateSpace X t i, ∀ u ∈ R, f x u = f ((tag ⁻¹' {j}).indicator x) u := by
  intro E M _ A X tag t f R le split focus i pair
  have source {x : Bits E} (hx : x ∈ privateSpace X t i)
      {u : M} {j : E} (hit : f ((tag ⁻¹' {j}).indicator x) u ≠ 0) :
      ∃ e, t e = i ∧ tag e = j ∧ u ∈ boundary A tag f (tag e) := by
    let z := (tag ⁻¹' {j}).indicator x
    have hz : z ∈ privateSpace A tag j :=
      Pair.mem_onSet.mpr ⟨split {j} _ (le hx.1),Set.support_indicator_subset ..⟩
    have nz : z ≠ 0 := fun eq ↦ hit (by change f z u = 0; rw [eq,map_zero]; rfl)
    obtain ⟨e,he⟩ := Function.ne_iff.mp nz
    have tagEq : tag e = j := (Pair.mem_onSet.mp hz).2 he
    have inside : e ∈ tag ⁻¹' {j} := tagEq
    have live : e ∈ support x := fun h ↦ he ((Set.indicator_of_mem inside x).trans h)
    exact ⟨e,(Pair.mem_onSet.mp hx).2 live,tagEq,tagEq.symm ▸
      (show u ∈ boundary A tag f j from ⟨_,⟨z,hz,rfl⟩,hit⟩)⟩
  have supply (u) (hu : u ∈ sees X t f R i) :
      ∃ e, t e = i ∧ u ∈ boundary A tag f (tag e) ∩ R := by
    obtain ⟨⟨_,⟨x,hx,rfl⟩,nz⟩,mem⟩ := hu
    have hit : ∃ j, f ((tag ⁻¹' {j}).indicator x) u ≠ 0 := by
      by_contra! zero
      apply nz
      rw [← Terminal.sum_pieces tag x,map_sum,Finset.sum_apply]
      exact sum_eq_zero fun j _ ↦ zero j
    obtain ⟨j,hj⟩ := hit
    obtain ⟨e,ei,_,live⟩ := source hx hj
    exact ⟨e,ei,live,mem⟩
  obtain ⟨u,hu,v,hv,ne⟩ := pair
  obtain ⟨e,ei,eu⟩ := supply u hu
  obtain ⟨d,di,dv⟩ := supply v hv
  have same := focus e d (ei.trans di.symm) u eu v dv ne
  have unique (a) (ai : t a = i) (hit : (boundary A tag f (tag a) ∩ R).Nonempty) :
      tag a = tag e := by
    obtain ⟨b,hb⟩ := hit
    by_cases eq : b = u
    · subst b
      exact (focus a d (ai.trans di.symm) u hb v dv ne).trans same.symm
    exact focus a e (ai.trans ei.symm) b hb u eu eq
  refine ⟨tag e,⟨⟨e,ei,rfl⟩,unique⟩,?_,?_⟩
  · intro b hb
    obtain ⟨a,ai,mem⟩ := supply b hb
    rwa [unique a ai ⟨b,mem⟩] at mem
  intro x hx b hb
  conv => lhs; rw [← Terminal.sum_pieces tag x,map_sum,Finset.sum_apply]
  apply sum_eq_single_of_mem (tag e) (mem_univ _)
  intro j _ diff
  by_contra nz
  obtain ⟨a,ai,aj,live⟩ := source hx nz
  exact diff (aj.symm.trans (unique a ai ⟨b,live,hb⟩))

end GroupOptimization.DeltaModularIP.Shared.Clique

/-! # Recording the positions and pins of a coordinate minor

Projection restricts the current injection. A section also pins all
discarded coordinates at their original positions.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Clique

open Binary Block Replication Function Relations Wing

namespace Location

variable {E J : Type} {U : Space E} {V : Space J}

theorem labels (h : Minor U V) :
    ∃ (f : J → E) (P : Set E), Injective f ∧ Disjoint (Set.range f) P ∧
      copies (center U P) f = V := by
  induction h with
  | refl =>
    refine ⟨id,∅,injective_id,Set.disjoint_empty _,?_⟩
    rw [copies_id]
    ext x
    simp [mem_center_iff]
  | project _ S ih =>
    obtain ⟨f,P,inj,dis,rfl⟩ := ih
    refine ⟨f ∘ (Subtype.val : S → _),P,inj.comp Subtype.val_injective,
      dis.mono_left (Set.range_comp_subset_range ..),?_⟩
    rw [← copies_comp]
    rfl
  | @sectionSpace J V _ S ih =>
    obtain ⟨f,P,inj,dis,rfl⟩ := ih
    refine ⟨f ∘ (Subtype.val : S → _),P ∪ f '' Sᶜ,inj.comp Subtype.val_injective,
      Set.disjoint_left.mpr ?_,?_⟩
    · rintro _ ⟨i,rfl⟩ (hit|⟨j,hj,eq⟩)
      · exact Set.disjoint_left.mp dis ⟨i.val,rfl⟩ hit
      exact hj (inj eq ▸ i.property)
    have pins : center U (P ∪ f '' Sᶜ) = center (center U P) (f '' Sᶜ) := by
      ext x
      simp only [mem_center_iff,Set.forall_mem_union,and_assoc]
    rw [pins,← copies_comp,← Duplicate.center_read]
    rfl

end Location

theorem locate :
    open Finset Matrix Module Cap Saturation in
    open scoped Classical in
    ∀ {E : Type} [Fintype E] (U : Space E) (n : ℕ), HasMinor U (gradient n) →
      ∃ (q : Edge n → E) (P : Set E), Specified U q P := by
  rintro E _ U n ⟨J,V,h,e,eq⟩
  obtain ⟨f,P,inj,dis,rfl⟩ := Location.labels h
  exact ⟨f ∘ e,P,inj.comp e.injective,dis.mono_left (Set.range_comp_subset_range ..),
    (copies_comp _ f e).symm.trans eq⟩

end GroupOptimization.DeltaModularIP.Shared.Clique

/-! # Extending pins until the clique determines every word

Any nonzero word invisible on the specified clique permits an additional
pin on its support. Subtracting a multiple of that word imposes the new
pin without changing any clique reading.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Clique

open Block Replication Function Relations Wing

namespace Location

variable {E : Type} {U : Space E} {n : ℕ} {q : Edge n → E} {P : Set E}

theorem extend (spec : Specified U q P) {x : Bits E} (hx : x ∈ center U P)
    (hide : ∀ e, x (q e) = 0) {i : E} (nz : x i ≠ 0) : Specified U q (insert i P) := by
  obtain ⟨inj,dis,eq⟩ := spec
  refine ⟨inj,Set.disjoint_left.mpr ?_,?_⟩
  · rintro _ ⟨e,rfl⟩ (rfl | hit)
    · exact nz (hide e)
    exact Set.disjoint_left.mp dis ⟨e,rfl⟩ hit
  rw [← eq]
  apply le_antisymm
  · rintro _ ⟨z,hz,rfl⟩
    obtain ⟨mem,pin⟩ := mem_center_iff.mp hz
    exact mem_copies.mpr ⟨z,mem_center_iff.mpr ⟨mem,fun _ h ↦ pin _ (.inr h)⟩,rfl⟩
  rintro _ ⟨z,hz,rfl⟩
  let y := z - (z i / x i) • x
  have hy : y ∈ center U P := (center U P).sub_mem hz ((center U P).smul_mem _ hx)
  obtain ⟨mem,pin⟩ := mem_center_iff.mp hy
  refine mem_copies.mpr ⟨y,mem_center_iff.mpr ⟨mem,?_⟩,?_⟩
  · rintro j (rfl | hj)
    · simp [y,div_mul_cancel₀ _ nz]
    exact pin j hj
  funext e
  simp [y,hide]

end Location

theorem completePins :
    open Finset Matrix Module Binary Cap Saturation in
    open scoped Classical in
    ∀ {E : Type} [Fintype E] (U : Space E) (n : ℕ) (q : Edge n → E) (P : Set E),
      Specified U q P → ∃ H, P ⊆ H ∧ Specified U q H ∧ Total (center U H) q := by
  intro E _ U n q P spec
  obtain ⟨H,⟨sub,valid⟩,big⟩ := Set.exists_max_image
    {H | P ⊆ H ∧ Specified U q H} Set.ncard (Set.toFinite _) ⟨P,Set.Subset.rfl,spec⟩
  refine ⟨H,sub,valid,?_⟩
  intro x hx hide
  funext i
  by_contra nz
  have out : i ∉ H := fun h ↦ nz ((mem_center_iff.mp hx).2 i h)
  have le := big (insert i H) ⟨sub.trans (Set.subset_insert ..),Location.extend valid hx hide nz⟩
  rw [Set.ncard_insert_of_notMem out] at le
  omega

end GroupOptimization.DeltaModularIP.Shared.Clique

/-! # Releasing a spanning set of pins at a fixed display budget

Each release costs at most one unit of distance. Apply improvement
immediately, while the remaining pins still specify the same clique.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Clique

open Block Relations Wing

private theorem releaseClique {D b l N n : ℕ} {E : Type} [Fintype E]
    (size : 1 ≤ l) (start : StartAt D b) (improve : Improve D b l N)
    (q : Edge n → E) (pos : 1 ≤ n) (large : N ≤ n)
    (U : Space E) (H : Set E) (cap : WithCap D U) (spec : Specified U q H)
    (total : Total (center U H) q) : Display U (Set.range q) b l := by
  induction H, Set.toFinite H using Set.Finite.induction_on generalizing U with
  | empty =>
    have eq : center U ∅ = U := by ext; simp [mem_center_iff]
    obtain ⟨inj,_,image⟩ := spec
    rw [eq] at image total
    obtain ⟨C,M,ic,im,tag,A,W,f,le,cost,ker,cells,marks⟩ :=
      start U n q cap pos ⟨inj,image,total⟩
    exact ⟨C,M,ic,im,tag,A,W,f,le,cost,ker,cells,fun c ↦ (marks c).trans size⟩
  | @insert e H _ _ ih =>
    have eq : center (center U {e}) H = center U (insert e H) := by
      ext x
      simp only [mem_center_iff,Set.forall_mem_singleton,Set.forall_mem_insert,and_assoc]
    have next : Specified (center U {e}) q H :=
      ⟨spec.1,spec.2.1.mono_right (Set.subset_insert _ _),by rw [eq,spec.2.2]⟩
    have disp := ih _ (pinCap U D {e} cap) next (by rw [eq]; exact total)
    exact improve U n q (insert e H) large cap spec (unpinCost U _ e b l disp)

theorem undo :
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    ∀ D b l N, 1 ≤ l → StartAt D b → Improve D b l N →
      ∀ {E : Type} [Fintype E] (U : Space E) (n : ℕ) (q : Edge n → E) (P : Set E),
        1 ≤ n → N ≤ n → WithCap D U → Specified U q P → Display U (Set.range q) b l := by
  intro D b l N size start improve E _ U n q P pos large cap spec
  obtain ⟨H,_,valid,total⟩ := completePins U n q P spec
  exact releaseClique size start improve q pos large U H cap valid total

end GroupOptimization.DeltaModularIP.Shared.Clique

/-! # From independent classes of vertex potentials to a graph -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Clique

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Block

variable {E V M : Type} {U W : Space E} {B : Relations.Rel E M} {Q P : Set E}
    {n D b l : ℕ} {q : Edge n → E}

variable [Fintype E] [Fintype M]

theorem only_marks (B : Relations.Rel E M) :
    dual (B.map (marks E M)) = attainable (dual B) Set.univ := by
  have dot (x : Bits (E ⊕ M)) (z : Bits M) :
      x ⬝ᵥ Sum.elim (0 : Bits E) z = marks E M x ⬝ᵥ z := by
    simp [dotProduct,Fintype.sum_sum_type]
    rfl
  ext z
  constructor
  · intro hz
    refine ⟨Sum.elim (0 : Bits E) z,mem_pinned.mpr ⟨mem_dual.mpr ?_,fun _ _ ↦ rfl⟩,rfl⟩
    exact fun x hx ↦ (dot x z).trans (mem_dual.mp hz _ ⟨x,hx,rfl⟩)
  rintro ⟨x,hx,rfl⟩
  obtain ⟨hd,h0⟩ := mem_pinned.mp hx
  have eq : Sum.elim (0 : Bits E) (marks E M x) = x := by
    funext i
    rcases i with i|m
    · exact (h0 i (Set.mem_univ i)).symm
    rfl
  apply mem_dual.mpr
  rintro _ ⟨y,hy,rfl⟩
  rw [← dot,eq]
  exact mem_dual.mp hd _ hy

end GroupOptimization.DeltaModularIP.Shared.Clique

end

/-! # All the potentials on one representative in each class suffice -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Clique

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations

theorem toGraph_of_vertices : (
    open Block in
    ∀ {E M : Type} [Fintype E] [Fintype M] [Nonempty M] (B : Relations.Rel E M),
      Determined B → Sum.elim (0 : Bits E) (1 : Bits M) ∈ B → PairGen (dual B) →
      ∀ e, ∃ a b : M, ∀ x ∈ B, x (.inl e) = x (.inr a) + x (.inr b)) → (
    open Block in
    ∀ {M : Type} [Fintype M] (V : Space M), 1 ∈ V → Generated (dual V) →
      ∃ p : M → M, V = Replication.copies ⊤ p) → (
    open Block in
    ∀ {E M : Type} [Fintype E] [Fintype M] [Nonempty M] (B : Relations.Rel E M),
      Determined B → Sum.elim (0 : Bits E) (1 : Bits M) ∈ B → PairGen (dual B) →
      Graphical (B.map (phys E M))) := by
  intro pairs vertices E M _ _ _ B det const gen
  have light : Generated (dual (B.map (marks E M))) := by
    rw [only_marks]
    exact gen _
  obtain ⟨p,eq⟩ := vertices _ (show 1 ∈ B.map (marks E M) from ⟨_,const,rfl⟩) light
  choose a b read using pairs B det const gen
  refine ⟨M,inferInstance,p ∘ a,p ∘ b,?_⟩
  have lift (x) (hx : x ∈ B) (y) (h : Replication.read (ZMod 2) p y = marks E M x) :
      cuts (p ∘ a) (p ∘ b) y = phys E M x := by
    funext e
    change y (p (a e)) + y (p (b e)) = x (.inl e)
    rw [read e x hx]
    exact congrArg₂ (·+·) (congrFun h (a e)) (congrFun h (b e))
  ext z
  constructor
  · rintro ⟨x,hx,rfl⟩
    have mem : marks E M x ∈ B.map (marks E M) := ⟨x,hx,rfl⟩
    rw [eq] at mem
    obtain ⟨y,_,h⟩ := mem
    exact ⟨y,lift x hx y h⟩
  rintro ⟨y,rfl⟩
  have mem : Replication.read (ZMod 2) p y ∈ B.map (marks E M) := by
    rw [eq]
    exact ⟨y,trivial,rfl⟩
  obtain ⟨x,hx,h⟩ := mem
  exact ⟨x,hx,(lift x hx y h.symm).symm⟩

end GroupOptimization.DeltaModularIP.Shared.Clique

end

/-! # Joint potentials for a spanning complete list

Read the clique coordinates of a physical word as differences of
vertex potentials. Every potential occurs, and the spanning property
makes the physical word unique for each potential.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Clique

open Relations Replication

private theorem orient_arc {n : ℕ} (e : Arc (Fin n)) :
    ∃ i : Edge n, ∀ y : Bits (Fin n), difference n y i = y e.val.1 + y e.val.2 := by
  rcases lt_or_gt_of_ne e.property with lt | gt
  · exact ⟨⟨e.val,lt⟩,fun y ↦ by simp [difference,sub_eq_add_neg,CharTwo.neg_eq]⟩
  exact ⟨⟨(e.val.2,e.val.1),gt⟩,fun y ↦ by
    simp [difference,sub_eq_add_neg,CharTwo.neg_eq,add_comm]⟩

theorem completePotentials :
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open Block in
    ∀ {E : Type} [Fintype E] (U : Space E) (n : ℕ) (q : Edge n → E),
      CompleteAt U q → ∃ (B : Relations.Rel E (Fin n)) (a : Arc (Fin n) → E),
        Potentials U B a ∧ B.map (marks E (Fin n)) = ⊤ ∧ Determined B := by
  rintro E _ U n q ⟨_,image,total⟩
  let P := phys E (Fin n)
  let M := marks E (Fin n)
  let B := U.comap P ⊓ LinearMap.ker ((read (ZMod 2) q).comp P - (difference n).comp M)
  have mem (x) : x ∈ B ↔ P x ∈ U ∧ read (ZMod 2) q (P x) = difference n (M x) := by
    rw [show B = _ ⊓ _ from rfl,Submodule.mem_inf,Submodule.mem_comap,LinearMap.mem_ker,
      LinearMap.sub_apply,sub_eq_zero]
    rfl
  choose edge cast using fun e : Arc (Fin n) ↦ orient_arc e
  refine ⟨B,q ∘ edge,⟨?_,?_,?_⟩,?_,?_⟩
  · apply le_antisymm
    · rintro _ ⟨x,hx,rfl⟩
      exact ((mem x).mp hx).1
    intro x hx
    have h : read (ZMod 2) q x ∈ gradient n :=
      image ▸ (show read (ZMod 2) q x ∈ copies U q from mem_copies.mpr ⟨x,hx,rfl⟩)
    obtain ⟨y,eq⟩ := h
    exact ⟨Sum.elim x y,(mem _).mpr ⟨hx,eq.symm⟩,rfl⟩
  · refine (mem _).mpr ⟨U.zero_mem,?_⟩
    change read (ZMod 2) q 0 = difference n 1
    funext e
    simp [difference]
  · intro x hx e
    exact (congrFun ((mem x).mp hx).2 (edge e)).trans (cast e (M x))
  · apply eq_top_iff.mpr
    intro y _
    have h : difference n y ∈ copies U q := by rw [image]; exact ⟨y,rfl⟩
    obtain ⟨x,hx,eq⟩ := mem_copies.mp h
    exact ⟨Sum.elim x y,(mem _).mpr ⟨hx,eq⟩,rfl⟩
  intro x hx zero
  obtain ⟨px,eq⟩ := (mem x).mp hx
  change M x = 0 at zero
  rw [zero,map_zero] at eq
  have vanish := total (P x) px (fun e ↦ congrFun eq e)
  funext i
  cases i with
  | inl a => exact congrFun vanish a
  | inr a => exact congrFun zero a

end GroupOptimization.DeltaModularIP.Shared.Clique

/-! # Repair on the sampled terminals and pullback of the repaired relation -/

namespace GroupOptimization.DeltaModularIP.Shared.Clique

open Relations Module Binary Replication
open scoped Classical

namespace Sampling

variable {E M : Type} [Fintype E] [Fintype M] {b : ℕ}

theorem copies_rank (p : M → M) :
    finrank (ZMod 2) (copies (⊤ : Space M) p) ≤ (Set.range p).ncard := by
  let r : M → Set.range p := fun i ↦ ⟨p i,i,rfl⟩
  have sub : copies (⊤ : Space M) p ≤ LinearMap.range (read (ZMod 2) r) := by
    rintro _ ⟨x,_,rfl⟩
    exact ⟨x ∘ Subtype.val,rfl⟩
  have bound := (Submodule.finrank_mono sub).trans (LinearMap.finrank_range_le _)
  rwa [finrank_pi,← Nat.card_eq_fintype_card,Nat.card_coe_set_eq] at bound

theorem representatives {L H : Relations.Rel E M}
    (full : L.map (marks E M) = ⊤) (big : b+4 ≤ Fintype.card M)
    (sub : H ≤ L) (cost : finrank (ZMod 2) L ≤ finrank (ZMod 2) H + b)
    (const : Sum.elim (0 : Bits E) (1 : Bits M) ∈ H) (gen : PairGen (dual H)) :
    ∃ p : M → M, H.map (marks E M) = copies ⊤ p ∧ 4 ≤ (Set.range p).ncard := by
  have light : Generated (dual (H.map (marks E M))) := by
    rw [only_marks]
    exact gen _
  obtain ⟨p,eq⟩ := freeVertices _ (show 1 ∈ H.map (marks E M) from ⟨_,const,rfl⟩) light
  have loss := distance_map_le H L (marks E M)
  rw [distance_of_le (Submodule.map_mono sub),distance_of_le sub,full,eq,
    finrank_top,finrank_pi] at loss
  have rank := copies_rank p
  exact ⟨p,eq,by omega⟩

/-- Pull back the repaired space and retain the entire kernel of sampling. -/
theorem pull (B : Relations.Rel E M) (a : Set M) (K : Relations.Rel E a)
    (sub : K ≤ B.map (trim E a))
    (cost : finrank (ZMod 2) (B.map (trim E a)) ≤ finrank (ZMod 2) K + b)
    (const : Sum.elim (0 : Bits E) (1 : Bits M) ∈ B)
    (kept : Sum.elim (0 : Bits E) (1 : Bits a) ∈ K) :
    ∃ H ≤ B, finrank (ZMod 2) B ≤ finrank (ZMod 2) H + b ∧
      Sum.elim (0 : Bits E) (1 : Bits M) ∈ H ∧ H.map (trim E a) = K := by
  let t := trim E a
  let H := B ⊓ K.comap t
  have eq : H.map t = K := by
    apply le_antisymm
    · rintro _ ⟨x,hx,rfl⟩
      exact hx.2
    intro y hy
    obtain ⟨x,hx,rfl⟩ := sub hy
    exact ⟨x,⟨hx,hy⟩,rfl⟩
  have ker : H ⊓ LinearMap.ker t = B ⊓ LinearMap.ker t := by
    apply le_antisymm (inf_le_inf inf_le_left le_rfl)
    intro x hx
    refine ⟨⟨hx.1,Submodule.mem_comap.mpr ?_⟩,hx.2⟩
    rw [LinearMap.mem_ker.mp hx.2]
    exact K.zero_mem
  refine ⟨H,inf_le_left,?_,⟨const,Submodule.mem_comap.mpr ?_⟩,eq⟩
  · have rank := finrank_map_add_finrank_inf_ker H t
    rw [eq,ker] at rank
    rw [← rank,← finrank_map_add_finrank_inf_ker B t,add_right_comm _ _ b]
    exact Nat.add_le_add_right cost _
  change trim E a _ ∈ K
  rwa [trim_constant]

end Sampling

theorem repairSample :
    open Finset Matrix Function Cap Saturation in
    open Block in
    ∀ D b, RepairAt D b → ∀ {E M : Type} [Fintype E] [Fintype M]
      (U : Space E) (B : Relations.Rel E M) (q : Arc M → E),
      WithCap D U → Potentials U B q → b+4 ≤ finrank (ZMod 2) (B.map (marks E M)) →
      ∃ H : Relations.Rel E M, H ≤ B ∧ finrank (ZMod 2) B ≤ finrank (ZMod 2) H + b ∧
        Sum.elim (0 : Bits E) (1 : Bits M) ∈ H ∧
        ∃ (a : Set M) (p : a → a), Sampled H a p ∧ SamplePairs H a := by
  rintro D b repair E M _ _ U B q ⟨L,cap,rfl⟩ pot big
  obtain ⟨a,full,rank,det⟩ := Sampling.basis B
  rw [rank,← Nat.card_coe_set_eq,Nat.card_eq_fintype_card] at big
  have : Nonempty a := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨q',pot'⟩ := Sampling.potentials pot a
  rw [← Sampling.trimmed_marks] at full
  obtain ⟨K,sub,cost,const,gen⟩ := repair L _ q' cap pot' full
  obtain ⟨p,marksEq,many⟩ := Sampling.representatives full big sub cost const gen
  obtain ⟨H,le,bound,keep,eq⟩ := Sampling.pull B a K sub cost pot.constant const
  have determines : ∀ x ∈ H, sample E a x = 0 → marks E M x = 0 :=
    fun x hx ↦ det x (le hx)
  refine ⟨H,le,bound,keep,a,p,⟨?_,determines,many⟩,Sampling.pairs determines ?_⟩
  · rwa [← Sampling.trimmed_marks,eq]
  rw [eq]
  exact (readPair K const gen).1

end GroupOptimization.DeltaModularIP.Shared.Clique

/-! # Representing one exceptional contact pair

When a bit is missing at one nonzero trace, every other nonzero trace
allows both bits. The exceptional pair is read by a potential and all
remaining contacts permit an arbitrary bit.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Clique.ScalarChoices

open Matrix Function Relations
open scoped Classical

variable {E M : Type} {X : Space E} {f : Bits E →ₗ[ZMod 2] Bits M}
    {g : Bits E →ₗ[ZMod 2] ZMod 2} {i j p q : M}

theorem pair_dot [Fintype M] (i j : M) (σ : Bits M) :
    pair i j ⬝ᵥ σ = σ i + σ j := by
  rw [pair,add_dotProduct,single_dotProduct,single_dotProduct,one_mul,one_mul]

theorem nonzero (ne : i ≠ j) : pair i j ≠ 0 := by
  have live : i ∈ support (pair i j) := mem_pair.mpr (.inl ⟨rfl,ne⟩)
  exact fun zero ↦ live (congrFun zero i)

theorem outside (ne : i ≠ j) (different : pair i j ≠ pair p q) :
    i ∉ ({p,q} : Set M) ∨ j ∉ ({p,q} : Set M) := by
  by_contra! both
  rcases both with ⟨(rfl|hi),(rfl|hj)⟩
  · exact ne rfl
  · exact different (by rw [show j = q from hj])
  · exact different (by rw [show i = q from hi,pair,pair,add_comm])
  exact ne ((show i = q from hi).trans (show j = q from hj).symm)

theorem ends (ne : i ≠ j) (same : pair i j = pair p q) :
    i ∈ ({p,q} : Set M) ∧ j ∈ ({p,q} : Set M) := by
  have sub : support (pair i j) ⊆ ({p,q} : Set M) := by
    rw [same]
    intro a ha
    exact (mem_pair.mp ha).imp And.left And.left
  exact ⟨sub (mem_pair.mpr (.inl ⟨rfl,ne⟩)),sub (mem_pair.mpr (.inr ⟨rfl,ne⟩))⟩

theorem unique_bit {b c d : ZMod 2}
    (missing : ¬ Carries X f g p q b) (one : Carries X f g p q c)
    (two : Carries X f g p q d) : c = d := by
  have hc : c ≠ b := fun eq ↦ missing (eq ▸ one)
  have hd : d ≠ b := fun eq ↦ missing (eq ▸ two)
  exact (by decide : ∀ a b c : ZMod 2, a ≠ c → b ≠ c → a = b) c d b hc hd

theorem exceptional [Fintype M] {b : ZMod 2}
    (ne : p ≠ q) (missing : ¬ Carries X f g p q b)
    (witness : ∃ x, Pair.Elementary X x ∧ f x = pair p q)
    (other : ∀ i ∈ contacts X f, ∀ j ∈ contacts X f, i ≠ j → pair i j ≠ pair p q →
      ∀ c, Carries X f g i j c) :
    ∃ σ : Bits M, ∀ i ∈ contacts X f, ∀ j ∈ contacts X f, i ≠ j → ∀ c,
      Carries X f g i j c ↔ c = σ i + σ j ∨
        i ∈ contacts X f \ {p,q} ∨ j ∈ contacts X f \ {p,q} := by
  obtain ⟨x,hx,read⟩ := witness
  let σ : Bits M := Pi.single p (g x)
  have cost : σ p + σ q = g x := by simp [σ,Ne.symm ne]
  have known : Carries X f g p q (g x) := ⟨x,hx,read,rfl⟩
  refine ⟨σ,?_⟩
  intro i hi j hj diff c
  by_cases same : pair i j = pair p q
  · have val : σ i + σ j = g x := by rw [← pair_dot,same,pair_dot,cost]
    have hit := ends diff same
    rw [val]
    unfold Carries
    rw [same]
    refine ⟨fun h ↦ .inl (unique_bit missing h known),?_⟩
    rintro (rfl|left|right)
    · exact known
    · exact (left.2 hit.1).elim
    exact (right.2 hit.2).elim
  exact iff_of_true (other i hi j hj diff same c) (.inr
    ((outside diff same).imp (fun out ↦ ⟨hi,out⟩) (fun out ↦ ⟨hj,out⟩)))

end GroupOptimization.DeltaModularIP.Shared.Clique.ScalarChoices

/-! # The scalar contact graph from local trace choices -/

namespace GroupOptimization.DeltaModularIP.Shared.Clique

open Matrix Relations Block ScalarChoices
open scoped Classical

theorem scalarGraph_of_choices (pairs : (
    open Finset Module Binary Function Cap Saturation in
    ∀ {E M : Type} [Fintype E] [Fintype M] (A : Space E) (S : Set E), Component A S →
      ∀ f : Bits E →ₗ[ZMod 2] Bits M,
      let X := center A Sᶜ
      (∀ x ∈ X, ∑ i, f x i = 0) → (contacts X f).ncard ≤ 3 →
      finrank (ZMod 2) (X.map f) ≤ 2 ∧
      (∀ x ∈ X, f x ≠ 0 → ∃ i ∈ contacts X f, ∃ j ∈ contacts X f, i ≠ j ∧ f x = pair i j) ∧
      (∀ i ∈ contacts X f, ∀ j ∈ contacts X f, i ≠ j → ∃ x, Pair.Elementary X x ∧ f x = pair i j))) (scalar : (
    open Finset Module Binary Function Cap Saturation in
    ∀ {E M : Type} [Fintype E] [Fintype M] (A : Space E) (S : Set E), Component A S →
      ∀ (f : Bits E →ₗ[ZMod 2] Bits M) (g : Bits E →ₗ[ZMod 2] ZMod 2),
      let X := center A Sᶜ
      finrank (ZMod 2) (X.map f) ≤ 2 →
      (∃ σ : Bits M, ∀ x ∈ X, g x = f x ⬝ᵥ σ) ∨
      (∀ y ∈ X.map f, y ≠ 0 → ∀ b : ZMod 2,
        (¬ ∃ x, Pair.Elementary X x ∧ f x = y ∧ g x = b) →
        ∀ z ∈ X.map f, z ≠ 0 → ∀ c : ZMod 2,
        (¬ ∃ x, Pair.Elementary X x ∧ f x = z ∧ g x = c) →
          y = z ∧ b = c ∧ ∃ w ∈ X.map f, w ≠ 0 ∧ w ≠ y))) :
    open Finset Module Binary Function Cap Saturation in
    ∀ {E M : Type} [Fintype E] [Fintype M] (A : Space E) (S : Set E), Component A S →
      ∀ (f : Bits E →ₗ[ZMod 2] Bits M) (g : Bits E →ₗ[ZMod 2] ZMod 2),
      let X := center A Sᶜ
      (∀ x ∈ X, ∑ i, f x i = 0) → (contacts X f).ncard ≤ 3 →
      ∃ (σ : Bits M) (F : Set M), F ⊆ contacts X f ∧
        (∀ i ∈ contacts X f, ∀ j ∈ contacts X f, i ≠ j → ∀ b, Carries X f g i j b ↔
          b = σ i + σ j ∨ i ∈ F ∨ j ∈ F) ∧
        ((contacts X f).Nonempty → F = ∅ → ∀ x ∈ X, g x = f x ⬝ᵥ σ) := by
  intro E M _ _ A S comp f g X even small
  obtain ⟨rank,read,realize⟩ := pairs A S comp f even small
  rcases scalar A S comp f g rank with ⟨σ,potential⟩ | unique
  · refine ⟨σ,∅,Set.empty_subset _,?_,fun _ _ ↦ potential⟩
    intro i hi j hj ne b
    constructor
    · rintro ⟨x,hx,e,rfl⟩
      exact .inl (by rw [potential x hx.1,e,pair_dot])
    rintro (rfl|l|r)
    · obtain ⟨x,hx,e⟩ := realize i hi j hj ne
      exact ⟨x,hx,e,by rw [potential x hx.1,e,pair_dot]⟩
    · exact l.elim
    exact r.elim
  by_cases all : ∀ i ∈ contacts X f, ∀ j ∈ contacts X f, i ≠ j →
      ∀ b, Carries X f g i j b
  · exact ⟨0,contacts X f,Set.Subset.rfl,fun i hi j hj ne b ↦
      iff_of_true (all i hi j hj ne b) (.inr (.inl hi)),fun ne eq ↦ (ne.ne_empty eq).elim⟩
  push Not at all
  obtain ⟨p,hp,q,hq,ne,b,miss⟩ := all
  have mem (i) (hi : i ∈ contacts X f) (j) (hj : j ∈ contacts X f) (diff : i ≠ j) :
      pair i j ∈ X.map f := by
    obtain ⟨x,hx,e⟩ := realize i hi j hj diff
    exact ⟨x,hx.1,e⟩
  have only := unique _ (mem p hp q hq ne) (nonzero ne) b miss
  have other (i) (hi : i ∈ contacts X f) (j) (hj : j ∈ contacts X f)
      (diff : i ≠ j) (different : pair i j ≠ pair p q) (c : ZMod 2) : Carries X f g i j c := by
    by_contra fail
    exact different (only _ (mem i hi j hj diff) (nonzero diff) c fail).1.symm
  obtain ⟨σ,graph⟩ := exceptional ne miss (realize p hp q hq ne) other
  refine ⟨σ,contacts X f \ {p,q},Set.sdiff_subset,graph,?_⟩
  intro _ empty
  obtain ⟨_,⟨x,hx,rfl⟩,nz,different⟩ := (only _ (mem p hp q hq ne) (nonzero ne) b miss).2.2
  obtain ⟨i,hi,j,hj,diff,eq⟩ := read x hx nz
  rw [eq] at different
  rcases outside diff different with left | right
  · exact (empty.subset (show i ∈ contacts X f \ {p,q} from ⟨hi,left⟩)).elim
  exact (empty.subset (show j ∈ contacts X f \ {p,q} from ⟨hj,right⟩)).elim

end GroupOptimization.DeltaModularIP.Shared.Clique

/-! # Local contact graphs for scalar gains -/

namespace GroupOptimization.DeltaModularIP.Shared.Clique

theorem scalarGraph :
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open Relations Block in
    ∀ {E M : Type} [Fintype E] [Fintype M] (A : Space E) (S : Set E), Component A S →
      ∀ (f : Bits E →ₗ[ZMod 2] Bits M) (g : Bits E →ₗ[ZMod 2] ZMod 2),
      let X := center A Sᶜ
      (∀ x ∈ X, ∑ i, f x i = 0) → (contacts X f).ncard ≤ 3 →
      ∃ (σ : Bits M) (F : Set M), F ⊆ contacts X f ∧
        (∀ i ∈ contacts X f, ∀ j ∈ contacts X f, i ≠ j → ∀ b, Carries X f g i j b ↔
          b = σ i + σ j ∨ i ∈ F ∨ j ∈ F) ∧
        ((contacts X f).Nonempty → F = ∅ → ∀ x ∈ X, g x = f x ⬝ᵥ σ) := scalarGraph_of_choices contactPairs scalarDichotomy

end GroupOptimization.DeltaModularIP.Shared.Clique

/-! # Scalar systems on all tag fibers -/

namespace GroupOptimization.DeltaModularIP.Shared.Clique

open Relations Function

variable {E M : Type} {k l : ℕ} {U A W : Space E} {Q : Set E} {tag : E → E}
    {f : Bits E →ₗ[ZMod 2] Bits M} {g : Bits E →ₗ[ZMod 2] Bits (Fin k)}

theorem boundary_fiber {i : E} (active : (boundary A tag f i).Nonempty) :
    (tag ⁻¹' {i}).Nonempty := by
  obtain ⟨u,_,⟨x,hx,rfl⟩,nz⟩ := active
  have ne : x ≠ 0 := by
    intro eq
    rw [eq,map_zero] at nz
    exact nz rfl
  obtain ⟨j,hj⟩ := Function.ne_iff.mp ne
  exact ⟨j,(Pair.mem_onSet.mp hx).2 hj⟩

variable [Fintype E] [Fintype M]

theorem SplitDisplay.boundary_small (disp : SplitDisplay U Q l tag A W f g) (i : E) :
    (boundary A tag f i).ncard ≤ 3 := by
  rcases (boundary A tag f i).eq_empty_or_nonempty with empty | hit
  · simp [empty]
  exact (disp.local_data i (boundary_fiber hit)).2.1

theorem scalarSystems :
    open Finset Matrix Module Binary Cap Saturation in
    open scoped Classical in
    open Block Signed in
    ∀ {E M : Type} [Fintype E] [Fintype M] {k l : ℕ}
      (U A W : Space E) (Q : Set E) (tag : E → E)
      (f : Bits E →ₗ[ZMod 2] Bits M) (g : Bits E →ₗ[ZMod 2] Bits (Fin k)),
      SplitDisplay U Q l tag A W f g →
      ∀ β : Fin k, ∃ σ F, ScalarSystem A tag f g β σ F := by
  intro E M _ _ k l U A W Q tag f g disp β
  have each (i : E) : ∃ (σ : Bits M) (F : Set M), F ⊆ boundary A tag f i ∧
      (∀ u ∈ boundary A tag f i, ∀ v ∈ boundary A tag f i, u ≠ v → ∀ b,
        Carries (privateSpace A tag i) f ((LinearMap.proj β).comp g) u v b ↔
          b = σ u + σ v ∨ u ∈ F ∨ v ∈ F) ∧
      ((boundary A tag f i).Nonempty → F = ∅ →
        ∀ x ∈ privateSpace A tag i, g x β = f x ⬝ᵥ σ) := by
    rcases (boundary A tag f i).eq_empty_or_nonempty with empty | hit
    · exact ⟨0,∅,Set.empty_subset _,fun _ hu ↦ (empty.subset hu).elim,
        fun ⟨_,hu⟩ ↦ (empty.subset hu).elim⟩
    obtain ⟨comp,small,even⟩ := disp.local_data i (boundary_fiber hit)
    exact scalarGraph A _ comp f ((LinearMap.proj β).comp g) even small
  choose σ F spec using each
  exact ⟨σ,F,fun i ↦ (spec i).1,fun i ↦ (spec i).2.1,fun i ↦ (spec i).2.2⟩

end GroupOptimization.DeltaModularIP.Shared.Clique

/-! # Contact labels forced by a balanced region -/

namespace GroupOptimization.DeltaModularIP.Shared.Clique.ClearRegion

open Relations Signed Function

variable {E M : Type} {T : E → Set M} {B : Set (M ⊕ E)} {Y : Set M}
  {σ : E → Bits M} {F : E → Set M} {p : Bits (M ⊕ E)} {i : E} {u v : M}

/-- Both public ends of a two-edge path force its center into the region. -/
theorem center_mem (sub : B ⊆ retained Y) (closed : Closed (stars T) (retained Y) B)
    (hu : u ∈ publicPart B) (hv : v ∈ publicPart B)
    (tu : u ∈ T i) (tv : v ∈ T i) (ne : u ≠ v) : Sum.inr i ∈ B := by
  have left : (stars T).adj (.inl u) (.inr i) 0 := ⟨tu,trivial⟩
  have right : (stars T).adj (.inr i) (.inl v) 0 := ⟨tv,trivial⟩
  have path := Path.step left (by simp [ne]) (Path.edge right)
  have keep : (Sum.inr i : M ⊕ E) ∈ retained Y := by simp [retained]
  have small := Set.insert_subset (sub hu) (Set.insert_subset keep
    (Set.singleton_subset_iff.mpr (sub hv)))
  exact closed _ hu _ hv _ _ path small (by simp)

/-- Inside the region the scalar offer at a contact has exactly one value. -/
theorem forced (bal : Balanced (arms T (offer σ F)) B p)
    (hi : Sum.inr i ∈ B) (hu : u ∈ publicPart B) (tu : u ∈ T i) :
    σ i u = p (.inl u) + p (.inr i) ∧ u ∉ F i := by
  have eq (b : ZMod 2) (h : offer σ F i u b) := bal (.inl u) hu (.inr i) hi b ⟨tu,h⟩
  refine ⟨eq _ (.inl rfl),fun hit ↦ ?_⟩
  exact zero_ne_one ((eq 0 (.inr hit)).trans (eq 1 (.inr hit)).symm)

variable {k : ℕ} {tag : E → E} {A : Space E}
    {f : Bits E →ₗ[ZMod 2] Bits M} {g : Bits E →ₗ[ZMod 2] Bits (Fin k)}
    {β : Fin k} {x : Bits E}

/-- The scalar carried by an elementary traversal is a public potential difference. -/
theorem reading [Fintype M] (sub : B ⊆ retained Y)
    (closed : Closed (stars (boundary A tag f)) (retained Y) B)
    (sys : ScalarSystem A tag f g β σ F)
    (bal : Balanced (arms (boundary A tag f) (offer σ F)) B p)
    (hu : u ∈ publicPart B) (hv : v ∈ publicPart B) (ne : u ≠ v)
    (elem : Pair.Elementary (privateSpace A tag i) x) (eq : f x = pair u v) :
    g x β = f x ⬝ᵥ (p ∘ Sum.inl) := by
  have tu : u ∈ boundary A tag f i := ⟨_,⟨x,elem.1,eq⟩,mem_pair.mpr (.inl ⟨rfl,ne⟩)⟩
  have tv : v ∈ boundary A tag f i := ⟨_,⟨x,elem.1,eq⟩,mem_pair.mpr (.inr ⟨rfl,ne⟩)⟩
  have hi := center_mem sub closed hu hv tu tv ne
  obtain ⟨su,fu⟩ := forced bal hi hu tu
  obtain ⟨sv,fv⟩ := forced bal hi hv tv
  have read := (sys.exactBits i u tu v tv ne (g x β)).mp ⟨x,elem,eq,rfl⟩
  rw [read.resolve_right (not_or.mpr ⟨fu,fv⟩),su,sv,eq,ScalarChoices.pair_dot]
  exact (show ∀ a b c : ZMod 2, a + c + (b + c) = a + b by decide) _ _ _

end GroupOptimization.DeltaModularIP.Shared.Clique.ClearRegion

/-! # Clearing the gains of a balanced region -/

namespace GroupOptimization.DeltaModularIP.Shared.Clique

open Relations Signed Finset Function

namespace ClearRegion

variable {E M : Type} [Fintype M] {k l : ℕ} {tag : E → E} {U W A : Space E}
    {Q : Set E} {f : Bits E →ₗ[ZMod 2] Bits M} {g : Bits E →ₗ[ZMod 2] Bits (Fin k)}
    {β : Fin k} {B : Set (M ⊕ E)} {Y : Set M}
    {σ : E → Bits M} {F : E → Set M} {p : Bits (M ⊕ E)}

/-- The constant at the center cancels against the even public sum.
This works on the entire private space, including the kernel of the public map. -/
theorem full (sub : B ⊆ retained Y)
    (closed : Closed (stars (boundary A tag f)) (retained Y) B)
    (sys : ScalarSystem A tag f g β σ F)
    (bal : Balanced (arms (boundary A tag f) (offer σ F)) B p)
    (i : E) (hit : (boundary A tag f i).Nonempty)
    (inside : boundary A tag f i ⊆ publicPart B)
    (even : ∀ x ∈ privateSpace A tag i, ∑ j, f x j = 0)
    (x : Bits E) (hx : x ∈ privateSpace A tag i) :
    g x β = f x ⬝ᵥ (p ∘ Sum.inl) := by
  have hi : Sum.inr i ∈ B := by
    obtain ⟨u,_,⟨z,hz,rfl⟩,nz⟩ := hit
    have tu : u ∈ boundary A tag f i := ⟨_,⟨z,hz,rfl⟩,nz⟩
    have other : ∃ v, u ≠ v ∧ f z v ≠ 0 := by
      by_contra! all
      apply nz
      exact (sum_eq_single_of_mem u (mem_univ _) (fun j _ ne ↦ all j ne.symm)).symm.trans
        (even z hz)
    obtain ⟨v,ne,nv⟩ := other
    have tv : v ∈ boundary A tag f i := ⟨_,⟨z,hz,rfl⟩,nv⟩
    exact center_mem sub closed (inside tu) (inside tv) tu tv ne
  have forcedAt (j) (hj : j ∈ boundary A tag f i) := forced bal hi (inside hj) hj
  have empty : F i = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun j hj ↦
    (forcedAt j (sys.inside i hj)).2 hj
  rw [sys.fixed i hit empty x hx]
  calc
    _ = ∑ j, (f x j * p (.inl j) + f x j * p (.inr i)) := by
      refine sum_congr rfl fun j _ ↦ ?_
      by_cases nj : f x j = 0
      · simp [nj]
      have hj : j ∈ boundary A tag f i := ⟨_,⟨x,hx,rfl⟩,nj⟩
      rw [(forcedAt j hj).1,mul_add]
    _ = _ := by rw [sum_add_distrib,← sum_mul,even x hx,zero_mul,add_zero]; rfl

/-- Adding any public reading leaves the equations on the private kernel unchanged. -/
theorem adjust [Fintype E] (disp : SplitDisplay U Q l tag A W f g) (d : Reading M k) :
    SplitDisplay U Q l tag A W f (g + d.comp f) := by
  refine ⟨disp.le,disp.dist,disp.visible,?_,disp.cells,disp.indecomposable,disp.marked⟩
  rw [disp.extra,disp.visible]
  ext x
  simp only [Submodule.mem_inf,LinearMap.mem_ker,LinearMap.add_apply,LinearMap.comp_apply]
  exact and_congr_right fun hx ↦ by rw [hx.2,map_zero,add_zero]

end ClearRegion

theorem clearRegion :
    open Matrix Module Binary Cap Saturation in
    open scoped Classical in
    open Block in
    ∀ {E M : Type} [Fintype E] [Fintype M] {k l : ℕ}
      (U A W : Space E) (Q : Set E) (tag : E → E)
      (f : Bits E →ₗ[ZMod 2] Bits M) (g : Bits E →ₗ[ZMod 2] Bits (Fin k))
      (Y : Set M) (B : Set (M ⊕ E)) (σ : Fin k → E → Bits M) (F : Fin k → E → Set M),
      SplitDisplay U Q l tag A W f g → B ⊆ retained Y →
      Closed (stars (boundary A tag f)) (retained Y) B →
      (∀ β, ScalarSystem A tag f g β (σ β) (F β)) →
      (∀ β, ∃ p, Balanced (arms (boundary A tag f) (offer (σ β) (F β))) B p) →
      ∃ d : Reading M k, SplitDisplay U Q l tag A W f (g + d.comp f) ∧
        Cleared A tag f (g + d.comp f) (publicPart B) := by
  intro E M _ _ k l U A W Q tag f g Y B σ F disp sub closed sys balanced
  choose p bal using balanced
  let d : Reading M k :=
    LinearMap.pi fun β ↦ dotProductBilin (ZMod 2) (ZMod 2) (p β ∘ Sum.inl)
  have cancel (x : Bits E) (eq : ∀ β, g x β = f x ⬝ᵥ (p β ∘ Sum.inl)) :
      (g + d.comp f) x = 0 := by
    funext β
    change g x β + (p β ∘ Sum.inl) ⬝ᵥ f x = 0
    rw [eq β,dotProduct_comm,CharTwo.add_self_eq_zero]
  refine ⟨d,ClearRegion.adjust disp d,?_,?_⟩
  · intro i u hu v hv ne x elem read
    exact cancel x fun β ↦ ClearRegion.reading sub closed (sys β) (bal β) hu hv ne elem read
  intro i hit inside x hx
  exact cancel x fun β ↦ ClearRegion.full sub closed (sys β) (bal β) i hit inside
    (fun z hz ↦ disp.cells.2.1 z hz.1) x hx

end GroupOptimization.DeltaModularIP.Shared.Clique

/-! # Single contacts and the parity of their hub readings -/

namespace GroupOptimization.DeltaModularIP.Shared.Clique

open Relations Function Finset
open scoped Classical

variable {E M : Type} {k : ℕ} {X : Space E} {t : E → E} {R Y : Set M}
  {u v : M} {x : Bits E} {z : Bits M} {i : E}
  {f : Bits E →ₗ[ZMod 2] Bits M} {g : Bits E →ₗ[ZMod 2] Bits (Fin k)}

theorem Single.one (h : Single R v z) : z v = 1 := by
  simpa [h.1] using congrFun h.2 v

theorem Single.other (h : Single R v z) (hu : u ∈ R) (ne : u ≠ v) : z u = 0 := by
  simpa [hu,ne] using congrFun h.2 u

theorem hub_add (Y : Set M) (f : Bits E →ₗ[ZMod 2] Bits M)
    (g : Bits E →ₗ[ZMod 2] Bits (Fin k)) (x y : Bits E) :
    hub Y f g (x+y) = hub Y f g x + hub Y f g y := by
  unfold hub
  rw [map_add,map_add]
  rfl

namespace Spokes

variable [Fintype M]

/-- A traversal between two visible contacts has no remaining hub coordinates. -/
theorem vanishes (vis : Visible X t f g R Y) (e : Pair.Elementary (privateSpace X t i) x)
    (hu : u ∈ R) (hv : v ∈ R) (ne : u ≠ v) (nu : f x u ≠ 0) (nv : f x v ≠ 0) :
    hub Y f g x = 0 := by
  obtain ⟨eq,zero⟩ := vis.pair i _ e _ hu _ hv ne nu nv
  refine Prod.ext (funext fun j ↦ ?_) zero
  change f x j = 0
  rw [eq]
  by_contra nz
  have inside : j.val ∈ R :=
    (Set.insert_subset hu (Set.singleton_subset_iff.mpr hv)) ((support_pair ne).subset nz)
  exact Set.disjoint_left.mp vis.apart inside j.property

theorem single (vis : Visible X t f g R Y) (e : Pair.Elementary (privateSpace X t i) x)
    (hv : v ∈ R) (nv : f x v ≠ 0) (nz : hub Y f g x ≠ 0) :
    Single R v (f x) := by
  refine ⟨hv,funext fun j ↦ ?_⟩
  by_cases eq : j = v
  · subst j
    simp [hv,(show f x v = 1 from (by decide : ∀ a : ZMod 2, a ≠ 0 → a = 1) _ nv)]
  rw [Pi.single_eq_of_ne eq]
  by_cases hj : j ∈ R
  · rw [Set.indicator_of_mem hj]
    exact by_contra fun nj ↦ nz (vanishes vis e hj hv eq nj nv)
  exact Set.indicator_of_notMem hj _

theorem parity (vis : Visible X t f g R Y) (hx : x ∈ X) (one : Single R u (f x)) :
    ∑ y, (hub Y f g x).1 y = 1 := by
  have eq (j : M) : f x j = (Pi.single u 1 : Bits M) j + Y.indicator (f x) j := by
    by_cases hj : j ∈ R
    · rw [← one.2,Set.indicator_of_mem hj,
        Set.indicator_of_notMem (Set.disjoint_left.mp vis.apart hj),add_zero]
    rw [← one.2,Set.indicator_of_notMem hj,zero_add]
    by_cases hy : j ∈ Y
    · exact (Set.indicator_of_mem hy _).symm
    rw [Set.indicator_of_notMem hy]
    exact by_contra fun nz ↦ hy ((vis.live _ hx nz).resolve_left hj)
  have total : (∑ j, Y.indicator (f x) j) = ∑ y, (hub Y f g x).1 y := by
    rw [← sum_subset (subset_univ Y.toFinset)
      (fun j _ out ↦ Set.indicator_of_notMem (fun h ↦ out (Set.mem_toFinset.mpr h)) (f x))]
    symm
    apply sum_bij (fun y _ ↦ y.val)
    · exact fun y _ ↦ Set.mem_toFinset.mpr y.property
    · exact fun _ _ _ _ h ↦ Subtype.ext h
    · exact fun j hj ↦ ⟨⟨j,Set.mem_toFinset.mp hj⟩,mem_univ _,rfl⟩
    exact fun y _ ↦ (Set.indicator_of_mem y.property (f x)).symm
  have even := vis.even x hx
  rw [sum_congr rfl (fun j _ ↦ eq j),sum_add_distrib,total] at even
  simp only [Pi.single_apply,sum_ite_eq',mem_univ,ite_true] at even
  exact add_left_cancel (even.trans (CharTwo.add_self_eq_zero (1 : ZMod 2)).symm)

end Spokes

end GroupOptimization.DeltaModularIP.Shared.Clique

/-! # Two elementary words reading a prescribed contact -/

namespace GroupOptimization.DeltaModularIP.Shared.Clique

open Relations Function
open scoped Classical

variable {E M : Type} [Fintype E] [Fintype M] {k : ℕ} {X : Space E}
    {t : E → E} {R Y : Set M} {v : M} {x : Bits E} {i : E}
    {f : Bits E →ₗ[ZMod 2] Bits M} {g : Bits E →ₗ[ZMod 2] Bits (Fin k)}

namespace Spokes

omit [Fintype E] in
theorem component (vis : Visible X t f g R Y) (hv : v ∈ sees X t f R i) :
    Component X (t ⁻¹' {i}) := by
  obtain ⟨e,(eq : t e = i)⟩ := boundary_fiber (show (boundary X t f i).Nonempty from ⟨v,hv.1⟩)
  exact eq ▸ vis.pieces.2 e

/-- A contact missed by an elementary word supplies a second direction
in a plane where every nonzero word is elementary. -/
theorem split (vis : Visible X t f g R Y) (hv : v ∈ sees X t f R i)
    (elem : Pair.Elementary (privateSpace X t i) x) (zero : f x v = 0) :
    ∃ y z, Pair.Elementary (privateSpace X t i) y ∧ Pair.Elementary (privateSpace X t i) z ∧
      f y v ≠ 0 ∧ f z v ≠ 0 ∧ x = y+z := by
  obtain ⟨_,⟨w,hw,rfl⟩,nw⟩ := hv.1
  obtain ⟨y,cross,ny⟩ := growWord X _ (component vis hv) x elem
    ((LinearMap.proj v).comp f) zero ⟨w,hw,nw⟩
  change f y v ≠ 0 at ny
  have nz : f (x+y) v ≠ 0 := by rwa [map_add,Pi.add_apply,zero,zero_add]
  let D := support x ∪ support y
  let P := Pair.onSet (privateSpace X t i) D
  have px : x ∈ P := Pair.mem_onSet.mpr ⟨elem.1,Set.subset_union_left⟩
  have py : y ∈ P := Pair.mem_onSet.mpr ⟨cross.1,Set.subset_union_right⟩
  have all := (wordPlane _ _ _ elem cross).2
  refine ⟨y,x+y,all y py ?_,all (x+y) (P.add_mem px py) ?_,ny,nz,?_⟩
  · exact fun h ↦ ny (by rw [h,map_zero]; rfl)
  · exact fun h ↦ nz (by rw [h,map_zero]; rfl)
  funext j
  rw [Pi.add_apply,Pi.add_apply,add_left_comm,CharTwo.add_self_eq_zero,add_zero]

end Spokes

theorem allTraversals :
    open Finset Matrix Module Binary Cap Saturation in
    open Block Signed in
    ∀ {E M : Type} [Fintype E] [Fintype M] {k : ℕ}
      (X : Space E) (t : E → E) (f : Bits E →ₗ[ZMod 2] Bits M)
      (g : Bits E →ₗ[ZMod 2] Bits (Fin k)) (R Y : Set M),
      Visible X t f g R Y →
      ∀ i, ∀ u ∈ sees X t f R i, ∀ v ∈ sees X t f R i, u ≠ v →
        ∃ x, Pair.Elementary (privateSpace X t i) x ∧ f x = pair u v ∧ g x = 0 := by
  intro E M _ _ k X t f g R Y vis i u hu v hv ne
  obtain ⟨_,⟨x,hx,rfl⟩,nx⟩ := hu.1
  obtain ⟨_,⟨y,hy,rfl⟩,ny⟩ := hv.1
  obtain ⟨z,elem,zu,zv⟩ := together X _ (Spokes.component vis hu)
    ((LinearMap.proj u).comp f) ((LinearMap.proj v).comp f) ⟨x,hx,nx⟩ ⟨y,hy,ny⟩
  exact ⟨z,elem,vis.pair i z elem u hu.2 v hv.2 ne zu zv⟩

end GroupOptimization.DeltaModularIP.Shared.Clique

/-! # Moving a spoke and expressing a hub reading by two spokes -/

namespace GroupOptimization.DeltaModularIP.Shared.Clique

open Relations Function
open scoped Classical

theorem moveSpoke :
    open Finset Matrix Module Binary Cap Saturation in
    open Block Signed in
    ∀ {E M : Type} [Fintype E] [Fintype M] {k : ℕ}
      (X : Space E) (t : E → E) (f : Bits E →ₗ[ZMod 2] Bits M)
      (g : Bits E →ₗ[ZMod 2] Bits (Fin k)) (R Y : Set M),
      Visible X t f g R Y →
      ∀ i h, Spoke X t f g R Y i h →
        (sees X t f R i).ncard ≤ 2 ∧ (∑ y, h.1 y) = 1 ∧
        ∀ v ∈ sees X t f R i, ∃ x, Pair.Elementary (privateSpace X t i) x ∧
          hub Y f g x = h ∧ Single R v (f x) := by
  rintro E M _ _ k X t f g R Y vis i _ ⟨x,elem,rfl,u,one⟩
  have parity := Spokes.parity vis elem.1.1 one
  have nz : hub Y f g x ≠ 0 := by
    intro eq
    rw [eq] at parity
    simp at parity
  refine ⟨?_,parity,?_⟩
  · by_contra! many
    obtain ⟨sub,zero⟩ := vis.three i many x elem.1
    apply nz
    refine Prod.ext (funext fun j ↦ ?_) zero
    exact by_contra fun ne ↦ Set.disjoint_left.mp vis.apart (sub ne) j.property
  intro v hv
  by_cases same : v = u
  · exact ⟨x,elem,rfl,same.symm ▸ one⟩
  obtain ⟨y,z,ey,ez,ny,nz',eq⟩ := Spokes.split vis hv elem (one.other hv.2 same)
  have sum := (congrArg (hub Y f g) eq).trans (hub_add Y f g y z)
  by_cases yu : f y u = 0
  · have zu : f z u ≠ 0 := by
      have val := one.one
      rw [eq,map_add,Pi.add_apply,yu,zero_add] at val
      exact val ▸ one_ne_zero
    rw [Spokes.vanishes vis ez hv.2 one.1 same nz' zu,add_zero] at sum
    exact ⟨y,ey,sum.symm,Spokes.single vis ey hv.2 ny (sum ▸ nz)⟩
  rw [Spokes.vanishes vis ey hv.2 one.1 same ny yu,zero_add] at sum
  exact ⟨z,ez,sum.symm,Spokes.single vis ez hv.2 nz' (sum ▸ nz)⟩

theorem hubOnly :
    open Finset Matrix Module Binary Cap Saturation in
    open Block Signed in
    ∀ {E M : Type} [Fintype E] [Fintype M] {k : ℕ}
      (X : Space E) (t : E → E) (f : Bits E →ₗ[ZMod 2] Bits M)
      (g : Bits E →ₗ[ZMod 2] Bits (Fin k)) (R Y : Set M),
      Visible X t f g R Y →
      ∀ i, (sees X t f R i).Nonempty → ∀ x, Pair.Elementary (privateSpace X t i) x →
      R.indicator (f x) = 0 →
      hub Y f g x = 0 ∨ ∃ a b, Spoke X t f g R Y i a ∧
        Spoke X t f g R Y i b ∧ hub Y f g x = a+b := by
  rintro E M _ _ k X t f g R Y vis i ⟨v,hv⟩ x elem zero
  have miss (u) (hu : u ∈ R) : f x u = 0 :=
    (Set.indicator_of_mem hu (f x)).symm.trans (congrFun zero u)
  obtain ⟨y,z,ey,ez,ny,nz,eq⟩ := Spokes.split vis hv elem (miss v hv.2)
  have sum := (congrArg (hub Y f g) eq).trans (hub_add Y f g y z)
  have same : R.indicator (f y) = R.indicator (f z) := by
    apply Set.indicator_congr
    intro u hu
    have h := miss u hu
    rw [eq,map_add,Pi.add_apply] at h
    exact (show ∀ a b : ZMod 2, a + b = 0 → a = b by decide) _ _ h
  by_cases sy : Single R v (f y)
  · have sz : Single R v (f z) := ⟨hv.2,same.symm.trans sy.2⟩
    exact .inr ⟨_,_,⟨y,ey,rfl,v,sy⟩,⟨z,ez,rfl,v,sz⟩,sum⟩
  have hy : hub Y f g y = 0 := by_contra fun ne ↦ sy (Spokes.single vis ey hv.2 ny ne)
  have hz : hub Y f g z = 0 := by_contra fun ne ↦
    sy ⟨hv.2,same.trans (Spokes.single vis ez hv.2 nz ne).2⟩
  exact .inl (by rw [sum,hy,hz,add_zero])

end GroupOptimization.DeltaModularIP.Shared.Clique

/-! # Retaining precisely the centers with two public contacts -/

namespace GroupOptimization.DeltaModularIP.Shared.Clique

open Signed
open scoped Classical

namespace Interior

variable {M C : Type} {T : C → Set M} {B S : Set (M ⊕ C)} {Y R : Set M}
    {i : C} {x y : M ⊕ C} {a : ZMod 2}

theorem many (live : (inners T R i).Nonempty) : (T i ∩ R).Nontrivial := by
  by_contra none
  simp [inners,none] at live

theorem inside (sub : B ⊆ retained Y) (closed : Closed (stars T) (retained Y) B)
    (live : (inners T (publicPart B) i).Nonempty) : Sum.inr i ∈ B := by
  obtain ⟨u,⟨tu,hu⟩,v,⟨tv,hv⟩,ne⟩ := many live
  exact ClearRegion.center_mem sub closed hu hv tu tv ne

theorem contact (path : Signed.Path (stars T) (.inr i) y a S) (ne : Sum.inr i ≠ y) :
    ∃ u ∈ T i, Sum.inl u ∈ S := by
  unfold Signed.Path at path
  generalize (0 : ℕ) = d at path
  cases path with
  | nil => exact (ne rfl).elim
  | @step _ z _ _ _ _ _ adj _ tail =>
    cases z with
    | inl u => exact ⟨u,adj.1,Set.mem_insert_of_mem _ tail.left⟩
    | inr => exact False.elim adj

/-- At an internal center the two halves of the path leave through
different contacts, since they intersect only at the center. -/
theorem internal (path : Signed.Path (stars T) x y a S) (sub : S ⊆ B)
    (hit : Sum.inr i ∈ S) (left : Sum.inr i ≠ x) (right : Sum.inr i ≠ y) :
    (inners T (publicPart B) i).Nonempty := by
  obtain ⟨_,_,L,R,p,q,union,meet,_⟩ := path.split hit
  obtain ⟨u,hu,ul⟩ := contact p.reverse left
  obtain ⟨v,hv,vr⟩ := contact q right
  have ne : u ≠ v := by
    rintro rfl
    have bad : Sum.inl u ∈ L ∩ R := ⟨ul,vr⟩
    simp [meet] at bad
  rw [← union] at sub
  have pu : u ∈ publicPart B := sub (.inl ul)
  have pv : v ∈ publicPart B := sub (.inr vr)
  have two : (T i ∩ publicPart B).Nontrivial := ⟨u,⟨hu,pu⟩,v,⟨hv,pv⟩,ne⟩
  rw [inners,ite_eq_left two]
  exact ⟨u,hu,pu⟩

theorem edge (hx : x ∈ trimPart T B) (hy : y ∈ trimPart T B)
    (adj : (stars T).adj x y a) : (stars (inners T (publicPart B))).adj x y a := by
  have keep (i : C) (u : M) (hi : Sum.inr i ∈ trimPart T B)
      (hu : Sum.inl u ∈ trimPart T B) (tu : u ∈ T i) : u ∈ inners T (publicPart B) i := by
    rw [inners,ite_eq_left (many (show (inners T (publicPart B) i).Nonempty from hi.2))]
    exact ⟨tu,hu.1⟩
  cases x <;> cases y
  · exact False.elim adj
  · exact ⟨keep _ _ hy hx adj.1,trivial⟩
  · exact ⟨keep _ _ hx hy adj.1,trivial⟩
  exact False.elim adj

end Interior

theorem outsideUnique :
    open Finset Matrix Module Binary Function Cap Saturation in
    open Relations Block in
    ∀ {M C : Type} (T : C → Set M) (Y : Set M) (B : Set (M ⊕ C)),
      B ⊆ retained Y → Closed (stars T) (retained Y) B →
      SeparateEnds T (publicPart B) (publicPart B ∪ Y)ᶜ := by
  intro M C T Y B sub closed i j liveI liveJ v out vi vj
  by_contra ne
  have hi := Interior.inside sub closed liveI
  have hj := Interior.inside sub closed liveJ
  have left : (stars T).adj (.inr i) (.inl v) 0 := ⟨vi,trivial⟩
  have right : (stars T).adj (.inl v) (.inr j) 0 := ⟨vj,trivial⟩
  have path := Signed.Path.step left (by simp [ne]) (Signed.Path.edge right)
  have keep : (Sum.inl v : M ⊕ C) ∈ retained Y := by
    rintro ⟨u,hu,eq⟩
    exact out (.inr (Sum.inl.inj eq ▸ hu))
  have small := Set.insert_subset (sub hi) (Set.insert_subset keep
    (Set.singleton_subset_iff.mpr (sub hj)))
  exact out (.inl (closed _ hi _ hj _ _ path small (by simp)))

theorem innerClosure :
    open Finset Matrix Module Binary Function Cap Saturation in
    open Relations Block in
    ∀ {M C : Type} (T : C → Set M) (Y : Set M) (B : Set (M ⊕ C)),
      B ⊆ retained Y → Closed (stars T) (retained Y) B →
      Closed (stars T) (retained Y) (trimPart T B) ∧
      ∀ x ∈ trimPart T B, ∀ y ∈ trimPart T B, ∀ a, (stars T).adj x y a →
        (stars (inners T (publicPart B))).adj x y a := by
  intro M C T Y B _ closed
  refine ⟨?_,fun _ hx _ hy _ ↦ Interior.edge hx hy⟩
  intro x hx y hy a S path keep
  have sub := closed x hx.1 y hy.1 a S path keep
  rintro (u|i) hit
  · exact ⟨sub hit,trivial⟩
  by_cases left : Sum.inr i = x
  · exact left.symm ▸ hx
  by_cases right : Sum.inr i = y
  · exact right.symm ▸ hy
  exact ⟨sub hit,Interior.internal path sub hit left right⟩

end GroupOptimization.DeltaModularIP.Shared.Clique

/-! # Restricting a clique model and composing two path closures -/

namespace GroupOptimization.DeltaModularIP.Shared.Clique

open Signed

theorem innerModel :
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open Relations Block in
    ∀ {M C : Type} {n : ℕ} (T : C → Set M) (Y : Set M) (B : Set (M ⊕ C))
      (L : Fin n → Set (M ⊕ C)), B ⊆ retained Y → Closed (stars T) (retained Y) B →
      Full (stars T) L → (∀ i, L i ⊆ B) → (∀ i, ∃ x, Sum.inl x ∈ L i) →
      Full (stars (inners T (publicPart B))) (fun i ↦ L i ∩ trimPart T B) := by
  intro M C n T Y B L sub closed full inside ordinary
  obtain ⟨trim,edge⟩ := innerClosure T Y B sub closed
  have hit (i) : (L i ∩ trimPart T B).Nonempty := by
    obtain ⟨x,hx⟩ := ordinary i
    exact ⟨_,hx,inside i hx,trivial⟩
  obtain ⟨active,apart,tree,link⟩ := closedModel _ L _ _ full trim
    (fun i ↦ (inside i).trans sub) hit
  refine ⟨active,apart,?_,?_⟩
  · intro i x hx y hy
    obtain ⟨a,S,small,path⟩ := tree i x hx y hy
    exact ⟨a,S,small,path.transfer (fun u hu v hv ↦ edge u (small hu).2 v (small hv).2)⟩
  intro i j ne
  obtain ⟨a,x,hx,y,hy,adj⟩ := link i j ne
  exact ⟨a,x,hx,y,hy,edge x hx.2 y hy.2 a adj⟩

theorem nestedClosure :
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open Relations Block in
    ∀ {M C : Type} (T : C → Set M) (Y Z : Set M) (B D : Set (M ⊕ C)),
      B ⊆ retained Y → Closed (stars T) (retained Y) B →
      Closed (stars (inners T (publicPart B))) (retained Z) D →
      Closed (stars T) (retained (Y ∪ Z)) (trimPart T B ∩ D) := by
  intro M C T Y Z B D sub closed inner
  obtain ⟨trim,edge⟩ := innerClosure T Y B sub closed
  intro x hx y hy a S path keep
  have left : S ⊆ retained Y := fun _ hs ⟨v,hv,eq⟩ ↦ keep hs ⟨v,.inl hv,eq⟩
  have right : S ⊆ retained Z := fun _ hs ⟨v,hv,eq⟩ ↦ keep hs ⟨v,.inr hv,eq⟩
  have small := trim x hx.1 y hy.1 a S path left
  exact Set.subset_inter small (inner x hx.2 y hy.2 a S
    (path.transfer (fun u hu v hv ↦ edge u (small hu) v (small hv))) right)

end GroupOptimization.DeltaModularIP.Shared.Clique

/-! # Private words after imposing the outside equations -/

namespace GroupOptimization.DeltaModularIP.Shared.Clique.ThroughSlots

open Relations Function

variable {E M : Type} {k : ℕ} {A : Space E} {tag : E → E}
    {f : Bits E →ₗ[ZMod 2] Bits M} {g : Bits E →ₗ[ZMod 2] Bits (Fin k)}
    {O R T : Set M} {i : E} {r u v : M} {β : Fin k} {w : Bits M} {x : Bits E}

def Solution (X : Space E) (S : Set E) (f : Bits E →ₗ[ZMod 2] Bits M)
    (g : Bits E →ₗ[ZMod 2] Bits (Fin k)) (T : Set M) (r : M) (w : Bits M) (β : Fin k) :=
  ∃ h J slot, Slots X S f g T r h J slot ∧ ∀ v ∈ T, v ≠ r → h v β = w r + w v

theorem old (hx : x ∈ privateSpace (fold A f O) tag i) : x ∈ privateSpace A tag i :=
  ⟨hx.1.1,hx.2⟩

theorem keep (hx : x ∈ privateSpace A tag i) (eq : f x = pair u v)
    (dis : Disjoint R O) (hu : u ∈ R) (hv : v ∈ R) :
    x ∈ privateSpace (fold A f O) tag i := by
  refine ⟨⟨hx.1,LinearMap.mem_ker.mpr ?_⟩,hx.2⟩
  funext j
  change f x j = 0
  rw [eq]
  by_contra nz
  have inside : j.val ∈ R := by
    rcases mem_pair.mp (show j.val ∈ support (pair u v) from nz) with h|h
    · exact h.1.symm ▸ hu
    · exact h.1.symm ▸ hv
  exact Set.disjoint_left.mp dis inside j.property

theorem ends (hx : x ∈ privateSpace (fold A f O) tag i) (eq : f x = pair u v)
    (ne : u ≠ v) : u ∈ boundary A tag f i ∧ v ∈ boundary A tag f i :=
  ⟨⟨_,⟨x,old hx,eq⟩,mem_pair.mpr (.inl ⟨rfl,ne⟩)⟩,
    ⟨_,⟨x,old hx,eq⟩,mem_pair.mpr (.inr ⟨rfl,ne⟩)⟩⟩

/-- Leave one coordinate of an elementary word available. The other
coordinates support no nonzero word of the folded private space. -/
theorem single (elem : Pair.Elementary (privateSpace (fold A f O) tag i) x)
    (eq : f x = pair r v) (hit : v ∈ T) (only : ∀ u ∈ T, u ≠ r → u = v)
    (val : g x β = w r + w v) :
    Solution (privateSpace (fold A f O) tag i) (tag ⁻¹' {i}) f g T r w β := by
  obtain ⟨e,he⟩ := Function.ne_iff.mp elem.2.1
  have live : e ∈ support x := he
  let J := support x \ {e}
  have sub : support x ⊆ tag ⁻¹' {i} := (Pair.mem_onSet.mp elem.1).2
  refine ⟨fun _ ↦ g x,J,fun _ ↦ e,⟨Set.sdiff_subset.trans sub,fun _ ↦ ⟨v,hit⟩,?_,?_⟩,?_⟩
  · intro y hy small
    by_contra nz
    have back := elem.2.2 _ hy nz (small.trans Set.sdiff_subset)
    exact (small (back live)).2 rfl
  · intro u hu ne
    rw [only u hu ne]
    refine ⟨sub live,fun h ↦ h.2 rfl,x,elem.1,?_,?_,eq,rfl⟩
    · intro j hj
      by_cases je : j = e
      · exact .inl je
      exact .inr ⟨hj,je⟩
    exact (by decide : ∀ a : ZMod 2, a ≠ 0 → a = 1) _ he
  intro u hu ne
  rw [only u hu ne]
  exact val

end GroupOptimization.DeltaModularIP.Shared.Clique.ThroughSlots

/-! # Fully retained cells and cells with just two retained contacts -/

namespace GroupOptimization.DeltaModularIP.Shared.Clique.ThroughSlots

open Relations Function

variable {E M : Type} [Fintype E] [Fintype M] {k l : ℕ} {A W U : Space E}
    {Q : Set E} {tag : E → E} {f : Bits E →ₗ[ZMod 2] Bits M}
    {g : Bits E →ₗ[ZMod 2] Bits (Fin k)} {O R : Set M} {i : E}
    {r v : M} {β : Fin k} {w : Bits M}

/-- All gains in a fully retained cell vanish, so any release of the
original cell works. Its witnesses survive the outside equations. -/
theorem full [Nonempty E] (disp : SplitDisplay U Q l tag A W f g)
    (clear : Cleared A tag f g R) (dis : Disjoint R O)
    (sub : boundary A tag f i ⊆ R) (hr : r ∈ boundary A tag f i)
    (allow : ∀ u ∈ boundary A tag f i, ThroughBit A tag f g R O β i u (w u)) :
    Solution (privateSpace (fold A f O) tag i) (tag ⁻¹' {i}) f g (boundary A tag f i) r w β := by
  have hit : (boundary A tag f i).Nonempty := ⟨r,hr⟩
  have zero := clear.whole i hit sub
  have bits (u) (hu : u ∈ boundary A tag f i) : w u = 0 := by
    rcases allow u hu with h|⟨_,_,_,_,_,x,elem,_,one⟩
    · exact h
    rw [zero x (old elem.1)] at one
    exact (zero_ne_one one).elim
  obtain ⟨comp,small,even⟩ := disp.local_data i (boundary_fiber hit)
  obtain ⟨_,form,pairs⟩ := contactPairs A _ comp f even small
  have lift : LiftsBit (privateSpace A tag i) f g β 0 := by
    rintro _ ⟨x,hx,rfl⟩ nz
    obtain ⟨a,ha,b,hb,ne,eq⟩ := form _ hx nz
    obtain ⟨y,elem,fy⟩ := pairs a ha b hb ne
    exact ⟨y,elem,fy.trans eq.symm,congrFun (zero _ elem.1) β⟩
  obtain ⟨_,rel,_⟩ := WireTriple.local_release disp i r (fun _ ↦ hr) β 0 lift
  obtain ⟨J,slot,ok⟩ := rel 0
  refine ⟨fun _ ↦ 0,J,slot,⟨ok.inside,fun _ ↦ hit,
    fun x hx ↦ ok.indep x (old hx),?_⟩,?_⟩
  · intro v hv ne
    obtain ⟨inside,off,x,hx,supp,one,eq,_⟩ := ok.link v hv ne
    exact ⟨inside,off,x,keep hx eq dis (sub hr) (sub hv),supp,one,eq,zero _ hx⟩
  intro v hv _
  simp [bits r hr,bits v hv]

/-- With only two retained contacts, a nonzero choice must be witnessed
by their pair. For zero, use a cleared elementary word of the old cell. -/
theorem two (disp : SplitDisplay U Q l tag A W f g) (clear : Cleared A tag f g R)
    (dis : Disjoint R O) (hr : r ∈ boundary A tag f i ∩ R)
    (hv : v ∈ boundary A tag f i ∩ R) (ne : r ≠ v)
    (small : boundary A tag f i ∩ R ⊆ {r,v})
    (allow : ∀ u ∈ boundary A tag f i ∩ R, ThroughBit A tag f g R O β i u (w u)) :
    Solution (privateSpace (fold A f O) tag i) (tag ⁻¹' {i}) f g
      (boundary A tag f i ∩ R) r w β := by
  have only (u) (hu : u ∈ boundary A tag f i ∩ R) (nr : u ≠ r) : u = v :=
    (small hu).resolve_left nr
  by_cases z : w r + w v = 0
  · obtain ⟨comp,size,even⟩ := disp.local_data i (boundary_fiber ⟨r,hr.1⟩)
    obtain ⟨x,elem,eq⟩ := (contactPairs A _ comp f even size).2.2 r hr.1 v hv.1 ne
    have lift : Pair.Elementary (privateSpace (fold A f O) tag i) x :=
      ⟨keep elem.1 eq dis hr.2 hv.2,elem.2.1,fun y hy ↦ elem.2.2 y (old hy)⟩
    exact single lift eq hv only (by rw [clear.through i _ hr.2 _ hv.2 ne x elem eq,z]; rfl)
  have witness : ∃ u ∈ R, ∃ j ∈ R, u ≠ j ∧ ∃ x,
      Pair.Elementary (privateSpace (fold A f O) tag i) x ∧ f x = pair u j ∧ g x β = 1 := by
    rcases allow r hr with zr|h
    · rcases allow v hv with zv|h
      · exact (z (by rw [zr,zv,zero_add])).elim
      exact h
    exact h
  obtain ⟨u,hu,j,hj,nj,x,elem,eq,bit⟩ := witness
  obtain ⟨cu,cj⟩ := ends elem.1 eq nj
  have same : pair u j = pair r v := by
    have su : u = r ∨ u = v := small ⟨cu,hu⟩
    have sj : j = r ∨ j = v := small ⟨cj,hj⟩
    rcases su with rfl|rfl <;> rcases sj with rfl|rfl
    · exact (nj rfl).elim
    · rfl
    · rw [pair,pair,add_comm]
    · exact (nj rfl).elim
  exact single elem (eq.trans same) hv only
    (bit.trans ((by decide : ∀ a : ZMod 2, a ≠ 0 → a = 1) _ z).symm)

end GroupOptimization.DeltaModularIP.Shared.Clique.ThroughSlots

/-! # Realizing the through bit on retained contacts -/

namespace GroupOptimization.DeltaModularIP.Shared.Clique

open Relations Function ThroughSlots

theorem throughSlots :
    open Finset Matrix Module Binary Cap Saturation in
    open scoped Classical in
    open Block Signed in
    ∀ {E M : Type} [Fintype E] [Nonempty E] [Fintype M] {k l : ℕ}
      (U A W : Space E) (Q : Set E) (tag : E → E)
      (f : Bits E →ₗ[ZMod 2] Bits M) (g : Bits E →ₗ[ZMod 2] Bits (Fin k))
      (R O : Set M) (β : Fin k) (r : E → M) (w : E → Bits M),
      let T := inners (boundary A tag f) R
      SplitDisplay U Q l tag A W f g → Cleared A tag f g R → Disjoint R O →
      RootChoice T r → Allowed T (ThroughBit A tag f g R O β) w →
      ∀ i, ∃ (h : M → Bits (Fin k)), ∃ J slot,
        Slots (privateSpace (fold A f O) tag i) (tag ⁻¹' {i}) f g (T i) (r i) h J slot ∧
        ∀ v ∈ T i, v ≠ r i → h v β = w i (r i) + w i v := by
  intro E M _ _ _ k l U A W Q tag f g R O β r w T disp clear dis roots allow i
  change Solution (privateSpace (fold A f O) tag i) (tag ⁻¹' {i}) f g (T i) (r i) (w i) β
  by_cases active : (boundary A tag f i ∩ R).Nontrivial
  · have eq : T i = boundary A tag f i ∩ R := ite_eq_left active
    have hit : (T i).Nonempty := eq.symm ▸ active.nonempty
    have hr := roots i hit
    have allowed := allow i
    rw [eq] at hr allowed ⊢
    by_cases sub : boundary A tag f i ⊆ R
    · rw [Set.inter_eq_self_of_subset_left sub] at allowed ⊢
      exact full disp clear dis sub hr.1 allowed
    have lt := Set.ncard_lt_ncard (show boundary A tag f i ∩ R ⊂ boundary A tag f i from
      ⟨Set.inter_subset_left,fun h ↦ sub (fun _ hx ↦ (h hx).2)⟩)
    have small := disp.boundary_small i
    obtain ⟨v,hv,ne⟩ := active.exists_ne (r i)
    have pair : ({r i,v} : Set M) ⊆ boundary A tag f i ∩ R :=
      Set.insert_subset hr (Set.singleton_subset_iff.mpr hv)
    have same := Set.eq_of_subset_of_ncard_le pair (by rw [Set.ncard_pair ne.symm]; omega)
    exact two disp clear dis hr hv ne.symm same.symm.subset allowed
  have eq : T i = ∅ := ite_eq_right active
  rw [eq]
  refine ⟨0,∅,fun _ ↦ i,⟨Set.empty_subset _,fun ⟨_,h⟩ ↦ h.elim,?_,
    fun _ hv ↦ hv.elim⟩,fun _ hv ↦ hv.elim⟩
  intro x _ sub
  exact funext fun j ↦ by_contra fun ne ↦ sub (show j ∈ support x from ne)

end GroupOptimization.DeltaModularIP.Shared.Clique

/-! # Consequences of balance in the graph of retained contacts -/

namespace GroupOptimization.DeltaModularIP.Shared.Clique.Elimination

open Relations Block Signed
open scoped Classical

variable {E M I : Type} {k : ℕ} {A : Space E} {tag : E → E}
    {f : Bits E →ₗ[ZMod 2] Bits M} {g : Bits E →ₗ[ZMod 2] Bits (Fin k)}
    {T : E → Set M} {R O Z : Set M} {D : Set (M ⊕ E)}

theorem inner_sub (T : E → Set M) (R : Set M) (i : E) :
    inners T R i ⊆ T i ∩ R := by
  unfold inners
  split
  · exact Set.Subset.rfl
  · exact Set.empty_subset _

theorem old_full {L : I → Set (M ⊕ E)} (full : Full (stars (inners T R)) L) :
    Full (stars T) L := by
  have sub : (stars (inners T R)).Sub (stars T) := by
    rintro (x|i) (y|j) a edge
    · exact False.elim edge
    · exact ⟨(inner_sub T R j edge.1).1,trivial⟩
    · exact ⟨(inner_sub T R i edge.1).1,trivial⟩
    exact False.elim edge
  refine ⟨full.1,full.2.1,?_,?_⟩
  · intro i x hx y hy
    obtain ⟨a,S,inside,path⟩ := full.2.2.1 i x hx y hy
    exact ⟨a,S,inside,path.sub sub⟩
  intro i j ne
  obtain ⟨a,x,hx,y,hy,adj⟩ := full.2.2.2 i j ne
  exact ⟨a,x,hx,y,hy,sub adj⟩

/-- A nonzero through gain makes both labels available at the same
contact. Balance precludes this once both ends lie in the new region. -/
theorem vanish
    (inside : D ⊆ retained Z)
    (closed : Closed (stars (inners (boundary A tag f) R)) (retained Z) D)
    (bal : ∀ β, ∃ p, Balanced (arms (inners (boundary A tag f) R)
      (ThroughBit A tag f g R O β)) D p)
    {i : E} {u v : M} {x : Bits E} (hu : u ∈ R) (hv : v ∈ R)
    (du : u ∈ publicPart D) (dv : v ∈ publicPart D) (ne : u ≠ v)
    (elem : Pair.Elementary (privateSpace (fold A f O) tag i) x)
    (eq : f x = pair u v) : g x = 0 := by
  let T := boundary A tag f
  obtain ⟨tu,tv⟩ := ThroughSlots.ends elem.1 eq ne
  have two : (T i ∩ R).Nontrivial := ⟨u,⟨tu,hu⟩,v,⟨tv,hv⟩,ne⟩
  have iu : u ∈ inners T R i := by rw [inners,ite_eq_left two]; exact ⟨tu,hu⟩
  have iv : v ∈ inners T R i := by rw [inners,ite_eq_left two]; exact ⟨tv,hv⟩
  have di := ClearRegion.center_mem inside closed du dv iu iv ne
  funext β
  obtain ⟨p,agree⟩ := bal β
  by_contra nz
  have bit : g x β = 1 := (by decide : ∀ a : ZMod 2, a ≠ 0 → a = 1) _ nz
  have zero := agree (.inl u) du (.inr i) di 0 ⟨iu,.inl rfl⟩
  have one := agree (.inl u) du (.inr i) di 1
    ⟨iu,.inr ⟨u,hu,v,hv,ne,x,elem,eq,bit⟩⟩
  exact zero_ne_one (zero.trans one.symm)

end GroupOptimization.DeltaModularIP.Shared.Clique.Elimination
