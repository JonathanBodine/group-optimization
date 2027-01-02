module

public import Challenges.DeltaModularIP.Shared.Readouts

/-!
# Appendix B.4. Coordinate bases, parceled sections, openings and predictions
-/

@[expose] public section

noncomputable section

namespace GroupOptimization.DeltaModularIP.GraphicReadouts

open Function Module
open scoped Classical

variable {I E O R D : Type}

/-- Appendix B.4. The support of a space is the union of the supports of its vectors. -/
def spaceSupport (X : BinarySpace I) : Set I := {i | ∃ x ∈ X, x i ≠ 0}

/-- Appendix B.4. The outputs active on X. -/
def active (X : Relation E O) : Set O := {o | ∃ w ∈ X, w (.inr o) ≠ 0}

/-- Appendix B.4. A clean section has at least four outputs on each nonzero vector. -/
def Clean (X : Relation E O) : Prop :=
  ∀ w ∈ X, w ≠ 0 → 4 ≤ weight (outputs E O w)

/-- Property (F4). One exchange replaces b by a new position b' reading one on x_b. -/
def BasisExchange (X : BinarySpace I) (B B' : Set I) : Prop :=
  CoordinateBasis X B ∧ ∃ b ∈ B, ∃ b' ∉ B, ∃ x,
    UnitPreimage X B b x ∧ x b' = 1 ∧ B' = insert b' (B \ {b})

section Forms

variable {V₀ B L : Type} [AddCommGroup V₀] [Module (ZMod 2) V₀]

/-- Lemma B.2 (Minimum-cut exposure). The forms indexed by D together with the list τ span this
subspace of the dual. Its dimension is r(D,τ). -/
def formSpan (f : B → Dual (ZMod 2) V₀) (D : Set B) (τ : L → Dual (ZMod 2) V₀) :=
  Submodule.span (ZMod 2) (f '' D ∪ Set.range τ)

/-- Lemma B.2 (Minimum-cut exposure). Evaluate the forms indexed by D. The kernel pins
precisely D to zero. -/
def evaluate (f : B → Dual (ZMod 2) V₀) (D : Set B) :=
  LinearMap.pi fun i : D ↦ f i.val

end Forms

/-- Lemma B.3 (Parceled sections) and Lemma B.4 (Enlargement). First maximize the dimension n of a
clean section, then maximize the number r of active outputs among the maximizers. -/
def CleanMaximum (S : Relation E O) (n r : ℕ) : Prop :=
  (∃ X, IsSection S X ∧ Clean X ∧ finrank (ZMod 2) X = n ∧ (active X).ncard = r) ∧
  ∀ X, IsSection S X → Clean X → finrank (ZMod 2) X ≤ n ∧
    (finrank (ZMod 2) X = n → (active X).ncard ≤ r)

/-- Appendix B.4.1. The parity z(F) of the outputs in F. -/
def parity [Fintype O] (F : Set O) : (O → ZMod 2) →ₗ[ZMod 2] ZMod 2 where
  toFun z := ∑ a ∈ F.toFinset, z a
  map_add' _ _ := by simp [Finset.sum_add_distrib]
  map_smul' _ _ := by simp [Finset.mul_sum]

variable {r n : ℕ}

/-- Lemma B.3 (Parceled sections). The label g assigns each output in O₀ to one of r parcels.
Outside O₀ its value is arbitrary, as the relevant outputs there vanish. -/
def parcel (g : O → Fin r) (i : Fin r) : Set O := g ⁻¹' {i}

/-- Appendix B.4.1. The i-th entry of ψ(z) sums z over the full fibre g⁻¹(i). In Lemma B.3
(Parceled sections), z vanishes outside O₀, so this is the sum over the parcel O₀ ∩ g⁻¹(i). -/
def ψ [Fintype O] (g : O → Fin r) := LinearMap.pi fun i ↦ parity (parcel g i)

/-- Appendix B.4.1. Projection to K extended by zeros, for vectors on the original labels. -/
def projectOn (S : BinarySpace I) (K : Set I) : BinarySpace I :=
  cutSum K (proj S K) ⊥

/-- Lemma B.3 (Parceled sections). A splitting partitions the support into nonempty parts. The sum
of the spaces supported on the parts is direct because the parts are disjoint. -/
def Splitting (X : BinarySpace I) (Ps : Set (Set I)) : Prop :=
  (∀ P ∈ Ps, P.Nonempty) ∧ Ps.PairwiseDisjoint id ∧ ⋃₀ Ps = spaceSupport X ∧
    X = ⨆ P ∈ Ps, pin X Pᶜ

/-- Lemma B.3 (Parceled sections). The finest splitting refines every splitting. -/
def FinestSplitting (X : BinarySpace I) (Ps : Set (Set I)) : Prop :=
  Splitting X Ps ∧ ∀ Ps', Splitting X Ps' → ∀ P ∈ Ps, ∃ P' ∈ Ps', P ⊆ P'

/-- Lemma B.3 (Parceled sections). The parts Π₁,…,Π_q of the splitting that contain an output. -/
def outputParts (Ps : Set (Set (E ⊕ O))) : Set (Set (E ⊕ O)) :=
  {P ∈ Ps | ∃ o, Sum.inr o ∈ P}

/-- Lemma B.3 (Parceled sections). A parceled section has nonempty parcels O₀ ∩ g⁻¹(i), code C of
dimension n, full support and minimum weight at least four. Its output projection is injective and
has exactly the prescribed image. -/
structure Parceled [Fintype O] (S Γ : Relation E O) (n : ℕ) (O₀ : Set O)
    (g : O → Fin r) (C : BinarySpace (Fin r)) : Prop where
  sectioned : IsSection S Γ
  cover : ∀ i, ∃ o ∈ O₀, g o = i
  rank : finrank (ZMod 2) C = n
  full : ∀ i, ∃ c ∈ C, c i ≠ 0
  minimumWeight : ∀ c ∈ C, c ≠ 0 → 4 ≤ weight c
  injective : Set.InjOn (outputs E O) (Γ : Set ((E ⊕ O) → ZMod 2))
  image : ∀ z, (∃ w ∈ Γ, outputs E O w = z) ↔ support z ⊆ O₀ ∧ ψ g z ∈ C

/-- Lemma B.3(1) (Parceled sections). The physical position x reads z(F) on Γ. -/
def Reads [Fintype O] (Γ : Relation E O) (x : E) (F : Set O) : Prop :=
  ∀ w ∈ Γ, w (.inl x) = parity F (outputs E O w)

/-- Lemma B.4 (Enlargement), Steps 1 and 2. The reductions give an even relation with injective
physical projection, n positive, and a parceled section using all outputs. -/
structure Reduced [Fintype O] (S Γ : Relation E O) (n : ℕ) (g : O → Fin r)
    (C : BinarySpace (Fin r)) : Prop where
  even : EvenRelation S
  maximum : CleanMaximum S n r
  positive : 0 < n
  physical : Set.InjOn (read (ZMod 2) (Sum.inl : E → E ⊕ O)) (S : Set _)
  parceled : Parceled S Γ n Set.univ g C

/-- Lemma B.4 (Enlargement), Step 2. The exterior X consists of physical positions zero on Γ. -/
def exterior (Γ : Relation E O) : Set E := {x | ∀ w ∈ Γ, w (.inl x) = 0}

/-- Lemma B.4 (Enlargement), Step 2. A parity position reads a nonzero linear form of ψ(z).
Factoring through ψ is expressed by vanishing on its kernel in Γ. -/
def parityPositions [Fintype O] (Γ : Relation E O) (g : O → Fin r) : Set E :=
  {x | (∀ w ∈ Γ, ψ g (outputs E O w) = 0 → w (.inl x) = 0) ∧ x ∉ exterior Γ}

/-- Lemma B.4 (Enlargement), Step 2. At a typed position x the type F is nonempty
and proper in Oᵢ. -/
def HasType [Fintype O] (Γ : Relation E O) (g : O → Fin r) (x : E) (i : Fin r)
    (F : Set O) : Prop :=
  (F.Nonempty ∧ F ⊂ parcel g i) ∧ Reads Γ x F

/-- Claim B.D (Moving a type). The coset ω(u) consists of the parity vectors of all lifts of u.
The exterior projection is zero-extended off X, the complement of supp Γ here. -/
def parityCoset [Fintype O] (S Γ : Relation E O) (g : O → Fin r) (u : E ⊕ O → ZMod 2) :
    Set (Fin r → ZMod 2) :=
  {c | ∃ w ∈ S, (spaceSupport Γ)ᶜ.indicator w = u ∧ ψ g (outputs E O w) = c}

/-- Lemma B.4 (Enlargement), Step 2. Compute ηₓ(u) at a lift w of u by adding z(Fₓ) to its
physical reading. The sum vanishes on Γ, so it is independent of the lift. -/
def η [Fintype O] (x : E) (F : Set O) (w : E ⊕ O → ZMod 2) :=
  w (.inl x) + parity F (outputs E O w)

/-- Claim B.D (Moving a type). Move F to parcel j, leaving the other outputs where they are. -/
def move (g : O → Fin r) (F : Set O) (j : Fin r) (o : O) := if o ∈ F then j else g o

/-- Claim B.D (Moving a type) and equation (B.1). A typed position reads its type, and a zero
position is represented by the empty set. -/
def TypeOrZero [Fintype O] (Γ : Relation E O) (g : O → Fin r) (x : E) (F : Set O) : Prop :=
  Reads Γ x F ∧ (F = ∅ ∨ ∃ i, F.Nonempty ∧ F ⊂ parcel g i)

/-- Equation (B.1). The sets Fₓ specify all readings away from Q, including the empty sets on X.
Their values on Q are unused. -/
def Readings [Fintype O] (Γ : Relation E O) (g : O → Fin r) (F : E → Set O) : Prop :=
  ∀ x ∉ parityPositions Γ g, TypeOrZero Γ g x (F x)

/-- Equation (B.1). The vector φ_z has outputs z and reads z(Fₓ) away from Q. -/
def φ [Fintype O] (F : E → Set O) : (O → ZMod 2) →ₗ[ZMod 2] (E ⊕ O → ZMod 2) :=
  LinearMap.pi (Sum.elim (fun x ↦ parity (F x)) (fun o ↦ LinearMap.proj o))

/-- Equation (B.1) and Claim B.G (Openings). Add all φ_z and project to B₀ ⊔ O. Here B₀ is the
complement of Q. Linearity lets us project after taking the sum. -/
def opening [Fintype O] (S : Relation E O) (Q : Set E) (F : E → Set O) :
    Relation ↥(Qᶜ) O :=
  (S ⊔ LinearMap.range (φ F)).map (read (ZMod 2) (Sum.map Subtype.val id))

/-- Lemma B.7 (Exchanging pins). The pin d is irregular when v_d cannot be matched by Y on outputs
outside the union of the three bases. -/
def Irregular (Y : Relation E O) (B : Fin 3 → Set (E ⊕ O)) (v : E ⊕ O → ZMod 2) : Prop :=
  let D := Set.range (Sum.inr : O → E ⊕ O) \ ⋃ i, B i
  read (ZMod 2) (Subtype.val : D → E ⊕ O) v ∉ proj Y D

/-- Claim B.H (Predictions). The span of the chosen rows I in a binary matrix. -/
def rowSpan (A : Matrix R D (ZMod 2)) (I : Set R) :=
  Submodule.span (ZMod 2) (A.row '' I)

/-- Claim B.H (Predictions). Invertibility on I × C means the rows are independent and C is a
coordinate basis of their span. This allows distinct row and column labels. -/
def InvertibleOn (A : Matrix R D (ZMod 2)) (I : Set R) (C : Set D) : Prop :=
  CoordinateBasis (rowSpan A I) C ∧ finrank (ZMod 2) (rowSpan A I) = I.ncard

/-- Claim B.H (Predictions). A prediction is the row combination agreeing with ρ on C. -/
def Prediction (A : Matrix R D (ZMod 2)) (I : Set R) (C : Set D) (ρ : R) (π : D → ZMod 2) :
    Prop :=
  π ∈ rowSpan A I ∧ ∀ c ∈ C, A ρ c = π c

end GroupOptimization.DeltaModularIP.GraphicReadouts
