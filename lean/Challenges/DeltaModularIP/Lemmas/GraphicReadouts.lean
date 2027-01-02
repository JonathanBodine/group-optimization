module

public import Challenges.DeltaModularIP.BinaryStructure
public import Challenges.DeltaModularIP.Shared.ReadoutBounds
public import Challenges.DeltaModularIP.Shared.ReadoutSections

/-!
# Appendix B.4. Graphic readouts

A position is either a physical element of E or an output in O. Pins preserve the
ambient coordinates. Where a projection is used as a summand on the original labels,
we extend by zero. All weights count nonzero coordinates over the binary field.

Section 6.4 uses the same readouts, pair generation, evenness and witness dimension t.
For each physical basis, the rank of an array change is the dimension of the span of its
row corrections. Taking this span as R in `ArrayBound` gives the same bound as
`BinaryReduction.arrayRank D ≤ k`.
-/

@[expose] public section

noncomputable section

namespace GroupOptimization.DeltaModularIP

open Function Module
open scoped Classical

variable {I E O R D : Type}

open GraphicReadouts

/-! ## Elementary properties -/

/-- Property (F1), elementary decomposition. Elementary vectors of a section of X are elementary
in X. Every vector in X is a sum of elementary vectors with pairwise disjoint supports. A relation
is pair-generating if each of its elementary vectors has output weight at most two. -/
theorem elementaryDecomposition :
    (∀ {I : Type} [Fintype I] (X : BinarySpace I),
      (∀ Y x, Elementary (pin X Y) x → Elementary X x) ∧
      ∀ x ∈ X, ∃ A : Finset (I → ZMod 2), (∀ y ∈ A, Elementary X y) ∧
        (A : Set (I → ZMod 2)).PairwiseDisjoint support ∧ ∑ y ∈ A, y = x) ∧
    (∀ {E O : Type} [Fintype E] [Fintype O] (S : Relation E O),
      (∀ w, Elementary S w → weight (outputs E O w) ≤ 2) → PairGenerating S) := by
  sorry

/-- Property (F2), the line of an elementary vector. The vectors of X supported
in supp y are exactly zero and y. -/
theorem elementaryLine [Fintype I] (X : BinarySpace I) (y : I → ZMod 2) (hy : Elementary X y) :
    ∀ x ∈ X, support x ⊆ support y → x = 0 ∨ x = y := by
  sorry

/-- Property (F3), unit preimages. Every unit preimage is elementary. Conversely
each elementary y is a unit preimage at any prescribed b in its support for a
suitable coordinate basis. -/
theorem unitPreimages [Fintype I] (X : BinarySpace I) :
    (∀ B, CoordinateBasis X B → ∀ b ∈ B, ∀ x, UnitPreimage X B b x → Elementary X x) ∧
    ∀ y, Elementary X y → ∀ b ∈ support y, ∃ B, CoordinateBasis X B ∧ b ∈ B ∧
      UnitPreimage X B b y := by
  sorry

/-- Property (F4). If b' ∉ B and `x_b(b') = 1`, the basis B − b + b' has unit preimages `x_b` at b'
and `x_c + x_c(b') • x_b` at each retained c. Such exchanges connect any two coordinate bases. -/
theorem exchangingBasisPositions [Fintype I] (X : BinarySpace I) :
    (∀ B, CoordinateBasis X B → ∀ b ∈ B, ∀ x, UnitPreimage X B b x →
      ∀ b' ∉ B, x b' = 1 →
        let B' := insert b' (B \ {b})
        CoordinateBasis X B' ∧ UnitPreimage X B' b' x ∧
        ∀ c ∈ B \ {b}, ∀ y, UnitPreimage X B c y → UnitPreimage X B' c (y + y b' • x)) ∧
    ∀ B B'', CoordinateBasis X B → CoordinateBasis X B'' →
      Relation.ReflTransGen (BasisExchange X) B B'' := by
  sorry

/-- Property (F5), extending a coordinate basis. Extend B₀ by positions in I₁,
preserving every unit preimage at a position of B₀. -/
theorem extendingCoordinateBasis [Fintype I] (X : BinarySpace I) (I₁ B₀ : Set I)
    (hB : CoordinateBasis (pin X I₁) B₀) :
    ∃ B, B₀ ⊆ B ∧ B ⊆ B₀ ∪ I₁ ∧ CoordinateBasis X B ∧
      ∀ b ∈ B₀, ∀ x, UnitPreimage (pin X I₁) B₀ b x → UnitPreimage X B b x := by
  sorry

/-! ## Minimum cuts, parceled sections and enlargement -/

/-- Lemma B.2 (Minimum-cut exposure). For the fixed minimizing partition,
coordinate bases on opposite kernels leave an m-dimensional common complement
on which each list is injective. With pair generation on all kernels, every
such injective kernel has a basis of disjoint physical supports reading distinct
units on each list. The cut rank sum is written as n + m to avoid subtraction. -/
theorem minimumCutExposure {V₀ B L₁ L₂ : Type} [AddCommGroup V₀] [Module (ZMod 2) V₀]
    [FiniteDimensional (ZMod 2) V₀] [Fintype B] [Fintype L₁] [Fintype L₂]
    (f : B → Dual (ZMod 2) V₀) (τ₁ : L₁ → Dual (ZMod 2) V₀) (τ₂ : L₂ → Dual (ZMod 2) V₀)
    (h₁ : formSpan f Set.univ τ₁ = ⊤) (h₂ : formSpan f Set.univ τ₂ = ⊤)
    (B₁ B₂ : Set B) (hpart : IsCompl B₁ B₂) (n m : ℕ) (hn : finrank (ZMod 2) V₀ = n)
    (hm : finrank (ZMod 2) (formSpan f B₁ τ₁) + finrank (ZMod 2) (formSpan f B₂ τ₂) = n + m)
    (hmin : ∀ D, n + m ≤
      finrank (ZMod 2) (formSpan f D τ₁) + finrank (ZMod 2) (formSpan f Dᶜ τ₂)) :
    let T₁ := LinearMap.pi τ₁
    let T₂ := LinearMap.pi τ₂
    let Y₁ := LinearMap.ker (evaluate f B₂) ⊓ LinearMap.ker T₂
    let Y₂ := LinearMap.ker (evaluate f B₁) ⊓ LinearMap.ker T₁
    (∃ J₁ ⊆ B₁, ∃ J₂ ⊆ B₂,
      let F₀ := LinearMap.ker (evaluate f (J₁ ∪ J₂))
      Bijective ((evaluate f J₁).domRestrict Y₁) ∧ Bijective ((evaluate f J₂).domRestrict Y₂) ∧
      finrank (ZMod 2) F₀ = m ∧ Injective (T₁.domRestrict F₀) ∧ Injective (T₂.domRestrict F₀) ∧
      Disjoint Y₁ Y₂ ∧ IsCompl (Y₁ ⊔ Y₂) F₀) ∧
    ((∀ Y, PairSpanned ((LinearMap.ker (evaluate f Y)).map (LinearMap.pi (Sum.elim τ₁ τ₂)))) →
      ∀ J₀, let F' := LinearMap.ker (evaluate f J₀)
      Injective (T₁.domRestrict F') → Injective (T₂.domRestrict F') →
      let d := finrank (ZMod 2) F'
      ∃ (x : Basis (Fin d) (ZMod 2) F') (a : Fin d ↪ L₁) (b : Fin d ↪ L₂),
        (∀ i, T₁ (x i) = Pi.single (a i) 1 ∧ T₂ (x i) = Pi.single (b i) 1) ∧
        Pairwise (fun i j ↦ Disjoint (support (LinearMap.pi f (x i)))
          (support (LinearMap.pi f (x j))))) := by
  sorry

/-- Lemma B.3 (Parceled sections). For a largest O₀, the active outputs on Γ are exactly O₀.
Physical positions on Γ read parity forms or sums over subsets nested or disjoint within a parcel.
Each elementary vector of the projection off J has zero or two outputs. In the latter case
it extends by zero on J to a vector of S. The output parts of the finest splitting split off
as direct summands of S. All active outputs of the remaining summand lie in O₀. -/
theorem parceledSections [Fintype E] [Fintype O] (S Γ : Relation E O)
    (n r : ℕ) (O₀ : Set O) (g : O → Fin r) (C : BinarySpace (Fin r))
    (heven : EvenRelation S) (hmax : CleanMaximum S n r) (hn : 0 < n)
    (hΓ : Parceled S Γ n O₀ g C)
    (hlargest : ∀ Γ' O₀' (g' : O → Fin r) C', Parceled S Γ' n O₀' g' C' → O₀'.ncard ≤ O₀.ncard) :
    let J := spaceSupport Γ
    let Sbar := projectOn S Jᶜ
    let Oᵢ := fun i ↦ O₀ ∩ parcel g i
    O₀ = Sum.inr ⁻¹' J ∧
    ((∀ x : E, (∃ χ : Dual (ZMod 2) (Fin r → ZMod 2),
        ∀ w ∈ Γ, w (.inl x) = χ (ψ g (outputs E O w))) ∨
      ∃ i, ∃ F : Set O, F.Nonempty ∧ F ⊂ Oᵢ i ∧ Reads Γ x F) ∧
      ∀ x x' i (F F' : Set O), F.Nonempty → F ⊂ Oᵢ i → Reads Γ x F →
        F'.Nonempty → F' ⊂ Oᵢ i → Reads Γ x' F' → F ⊆ F' ∨ F' ⊆ F ∨ Disjoint F F') ∧
    (∀ u, Elementary Sbar u →
      weight (outputs E O u) = 0 ∨ (weight (outputs E O u) = 2 ∧ u ∈ S)) ∧
    ∃ Ps, FinestSplitting Sbar Ps ∧
      let parts := outputParts Ps
      let S₀ := pin S (⋃₀ parts)
      (∀ P ∈ parts, pin Sbar Pᶜ ≤ S) ∧
      S = S₀ ⊔ (⨆ P ∈ parts, pin Sbar Pᶜ) ∧ active S₀ ⊆ O₀ := by
  sorry

/-- Lemma B.4 (Enlargement). With n and r the successive clean-section maxima,
an even relation has a pair-generating enlargement on the same positions of
excess dimension at most 3r. -/
theorem enlargement [Fintype E] [Fintype O] (S : Relation E O) (n r : ℕ)
    (heven : EvenRelation S) (hmax : CleanMaximum S n r) :
    ∃ Splus, S ≤ Splus ∧ finrank (ZMod 2) Splus ≤ finrank (ZMod 2) S + 3 * r ∧
      PairGenerating Splus := by
  sorry

/-- Claim B.D (Moving a type). Under the reductions of Lemma B.4, let elementary u detect
type F in parcel i at d. Then ω(u) = eᵢ + eⱼ + 𝒞 for some j. Pin d and all positions of
the exterior X outside supp u in S. The resulting section Γ' has the same code 𝒞 and
parcels obtained by moving F to j (unchanged if j = i). The pins read zero on Γ', and
positions in X ∩ supp u read z(F). Each old type Fₓ ≠ Oᵢ ∖ F becomes Fₓ △ (ηₓ(u) F),
where ∅ means a zero reading and any lift w of u gives ηₓ(u). Every parity position
on Γ' was a parity position or had type Oᵢ ∖ F on Γ. -/
theorem movingAType [Fintype E] [Fintype O] (S Γ : Relation E O) (n r : ℕ)
    (g : O → Fin r) (C : BinarySpace (Fin r)) (h : Reduced S Γ n g C)
    (u w : E ⊕ O → ZMod 2) (hu : Elementary (projectOn S (spaceSupport Γ)ᶜ) u)
    (hw : w ∈ S) (hlift : (spaceSupport Γ)ᶜ.indicator w = u)
    (d : E) (i : Fin r) (F : Set O) (hd : HasType Γ g d i F) (hhit : η d F w = 1) :
    let X := (spaceSupport Γ)ᶜ
    let pins := insert (Sum.inl d) (X \ support u)
    let Γ' := pin S pins
    ∃ j, let g' := move g F j
      parityCoset S Γ g u =
        {c | ∃ c₀ ∈ C, c = Pi.single i 1 + Pi.single j 1 + c₀} ∧
      Parceled S Γ' n Set.univ g' C ∧
      (∀ v ∈ Γ', ∀ x ∈ pins, v x = 0) ∧
      (∀ v ∈ Γ', ∀ x ∈ X ∩ support u, v x = parity F (outputs E O v)) ∧
      (∀ x k G, HasType Γ g x k G → G ≠ parcel g i \ F →
        TypeOrZero Γ' g' x (if η x G w = 0 then G else symmDiff G F)) ∧
      ∀ x ∈ parityPositions Γ' g', x ∈ parityPositions Γ g ∨ HasType Γ g x i (parcel g i \ F) := by
  sorry

/-- Claim B.E (No three detected types), under the reduced hypotheses of Lemma B.4.
An elementary exterior vector cannot detect complementary types and a type in
another parcel. The vector w is a lift used to evaluate all three η's. -/
theorem noThreeDetectedTypes [Fintype E] [Fintype O] (S Γ : Relation E O) (n r : ℕ)
    (g : O → Fin r) (C : BinarySpace (Fin r)) (h : Reduced S Γ n g C)
    (u w : E ⊕ O → ZMod 2) (hu : Elementary (projectOn S (spaceSupport Γ)ᶜ) u)
    (hw : w ∈ S) (hlift : (spaceSupport Γ)ᶜ.indicator w = u)
    (d e x : E) (i k : Fin r) (F F' : Set O) (hne : k ≠ i)
    (hd : HasType Γ g d i F) (he : HasType Γ g e i (parcel g i \ F))
    (hx : HasType Γ g x k F') :
    ¬ (η d F w = 1 ∧ η e (parcel g i \ F) w = 1 ∧ η x F' w = 1) := by
  sorry

/-- Claim B.F (A cheap cut), under the reduced hypotheses of Lemma B.4.
Minimize the number of parity positions Q. A and its complement are the two
shores I₁ ∪ O and I₂ ∪ Q, so their remaining physical positions partition E ∖ Q.
The sum of projection dimensions less dim S is at most 2r. -/
theorem cheapCut [Fintype E] [Fintype O] (S Γ : Relation E O) (n r : ℕ)
    (g : O → Fin r) (C : BinarySpace (Fin r)) (h : Reduced S Γ n g C)
    (hleast : ∀ Γ' (g' : O → Fin r) C', Parceled S Γ' n Set.univ g' C' →
      (parityPositions Γ g).ncard ≤ (parityPositions Γ' g').ncard) :
    ∃ A : Set (E ⊕ O), Set.range Sum.inr ⊆ A ∧ Disjoint A (Sum.inl '' parityPositions Γ g) ∧
      finrank (ZMod 2) (proj S A) + finrank (ZMod 2) (proj S Aᶜ) - finrank (ZMod 2) S ≤ 2 * r := by
  sorry

/-- Equation (B.1). For arbitrary outputs y, the physical readings p in the opening
are u on the exterior and y(Fₓ) + ηₓ(u) at each typed position. The vector u is
extended by zero off the exterior, and w is a lift used to evaluate ηₓ(u). -/
theorem memOpening [Fintype E] [Fintype O] (S Γ : Relation E O) (n r : ℕ)
    (g : O → Fin r) (C : BinarySpace (Fin r)) (h : Reduced S Γ n g C)
    (F : E → Set O) (hF : Readings Γ g F)
    (p : ↥((parityPositions Γ g)ᶜ) → ZMod 2) (y : O → ZMod 2) :
    let X := (spaceSupport Γ)ᶜ
    Sum.elim p y ∈ opening S (parityPositions Γ g) F ↔
      ∃ u ∈ projectOn S X, ∃ w ∈ S, X.indicator w = u ∧
        ∀ x, p x = if x.val ∈ exterior Γ then u (.inl x.val)
          else parity (F x.val) y + η x.val (F x.val) w := by
  sorry

/-- Claim B.G (Openings), under the reduced hypotheses of Lemma B.4.
The opening of every parceled section is pair-generating. -/
theorem openings [Fintype E] [Fintype O] (S Γ : Relation E O) (n r : ℕ)
    (g : O → Fin r) (C : BinarySpace (Fin r)) (h : Reduced S Γ n g C)
    (F : E → Set O) (hF : Readings Γ g F) :
    PairGenerating (opening S (parityPositions Γ g) F) := by
  sorry

/-! ## Repairing relations -/

/-- Lemma B.5 (Witness bound). If every attainable space is within k of one
generated in weight at most two, every witness has dimension at most 3k. -/
theorem witnessBound [Fintype E] [Fintype O] (S : Relation E O) (k : ℕ)
    (hpins : PinnedDistances S k) : t S ≤ 3 * k := by
  sorry

/-- Lemma B.6 (Arrays give pinned distances). If k(T,P) ≤ k then the readout
of the display satisfies the pinned distance hypothesis of Lemma B.5. -/
theorem arraysGivePinnedDistances [Fintype E] [Fintype O] (T : BinarySpace E)
    (P : T →ₗ[ZMod 2] (O → ZMod 2)) (k : ℕ) (h : ArrayBound T P k) :
    PinnedDistances (readout T P) k := by
  sorry

/-- Lemma B.7 (Exchanging pins). For a k-dimensional witness with as few pins in J as possible,
the released forms are independent and their unit lifts span a complement of Y. On K every
unit lift of an irregular pin reads the majority of its three matches. One space of dimension
at most k(k+1)/2 contains all these restrictions and the projection of Y. -/
theorem exchangingPins [Fintype E] [Fintype O] (S : Relation E O) (J K : Set (E ⊕ O))
    (hpart : IsCompl J K) (k : ℕ) (I : Set (E ⊕ O)) (B : Fin 3 → Set (E ⊕ O))
    (hdim : finrank (ZMod 2) (pin S I) = k) (hbases : OutputBases (pin S I) B)
    (hmin : ∀ I', finrank (ZMod 2) (pin S I') = k → Witness S (pin S I') →
      (I ∩ J).ncard ≤ (I' ∩ J).ncard) :
    let Y := pin S I
    let Iⱼ := I ∩ J
    let Yplus := pin S (I \ Iⱼ)
    let restrictK := read (ZMod 2) (Subtype.val : K → E ⊕ O)
    LinearIndependent (ZMod 2) (fun d : Iⱼ ↦ (LinearMap.proj d.val).comp Yplus.subtype) ∧
    (∃ v : Iⱼ → (E ⊕ O → ZMod 2), (∀ d, UnitPreimage Yplus Iⱼ d.val (v d)) ∧
      let V := Submodule.span (ZMod 2) (Set.range v)
      Yplus = Y ⊔ V ∧ Disjoint Y V) ∧
    (∀ d ∈ Iⱼ, ∀ v, UnitPreimage Yplus Iⱼ d v → Irregular Y B v →
      ∀ y : Fin 3 → (E ⊕ O → ZMod 2), (∀ i, y i ∈ Y ∧ ∀ e ∈ B i, y i e = v e) →
        -- Indices 0, 1, 2 pair the paper's bases B₁, B₂, B₃ with their matches y₁, y₂, y₃.
        restrictK v = restrictK (y 0 * y 1 + y 1 * y 2 + y 2 * y 0)) ∧
    ∃ W : BinarySpace K, proj Y K ≤ W ∧ finrank (ZMod 2) W ≤ k * (k + 1) / 2 ∧
      ∀ d ∈ Iⱼ, ∀ v, UnitPreimage Yplus Iⱼ d v → Irregular Y B v → restrictK v ∈ W := by
  sorry

/-- Lemma B.8 (Long vectors). In an even relation with n = t(S) positive,
an elementary vector above F(n) gives a subspace of positive codimension a
with t(S₁) ≤ n − a. Both differences are written additively. -/
theorem longVectors [Fintype E] [Fintype O] (S : Relation E O) (n : ℕ)
    (heven : EvenRelation S) (ht : t S = n) (hn : 1 ≤ n)
    (hlong : ∃ w, Elementary S w ∧ longThreshold n < weight (outputs E O w)) :
    ∃ a : ℕ, 1 ≤ a ∧ ∃ S₁ : Relation E O, S₁ ≤ S ∧
      finrank (ZMod 2) S₁ + a = finrank (ZMod 2) S ∧ t S₁ + a ≤ n := by
  sorry

/-- Lemma B.9 (Large clean sections). In an even relation with n = t(S) positive,
a clean section of dimension above s_n gives an even enlargement by one dimension
with witness bound n − 1. -/
theorem largeCleanSections [Fintype E] [Fintype O] (S : Relation E O) (n : ℕ)
    (heven : EvenRelation S) (ht : t S = n) (hn : 1 ≤ n)
    (hlarge : ∃ X, IsSection S X ∧ Clean X ∧ cleanThreshold n < finrank (ZMod 2) X) :
    ∃ S₂ : Relation E O, S ≤ S₂ ∧ EvenRelation S₂ ∧
      finrank (ZMod 2) S₂ = finrank (ZMod 2) S + 1 ∧ t S₂ ≤ n - 1 := by
  sorry

/-- Claim B.H (Predictions). For any largest set of rows of a binary matrix with
two disjoint invertible column sets, one prediction for each other row has at
most one error outside their union. -/
theorem predictions [Fintype R] [Fintype D] (A : Matrix R D (ZMod 2))
    (I : Set R) (C₁ C₂ : Set D)
    (hdis : Disjoint C₁ C₂) (h₁ : InvertibleOn A I C₁) (h₂ : InvertibleOn A I C₂)
    (hmax : ∀ I' C₁' C₂', Disjoint C₁' C₂' → InvertibleOn A I' C₁' →
      InvertibleOn A I' C₂' → I'.ncard ≤ I.ncard)
    (ρ : R) (hρ : ρ ∉ I) (π₁ π₂ : D → ZMod 2)
    (hp₁ : Prediction A I C₁ ρ π₁) (hp₂ : Prediction A I C₂ ρ π₂) :
    (support (A.row ρ - π₁) \ (C₁ ∪ C₂)).ncard ≤ 1 ∨
    (support (A.row ρ - π₂) \ (C₁ ∪ C₂)).ncard ≤ 1 := by
  sorry

end GroupOptimization.DeltaModularIP
