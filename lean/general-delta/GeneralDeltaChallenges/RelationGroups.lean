import GeneralDeltaChallenges.Relations

/-! # Grouped sections and codes with minimum weight four -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Relations

open Finset Matrix Module Binary Function Block
open scoped Classical

variable {E M I : Type}

def pair (a b : M) : Bits M := Pi.single a 1 + Pi.single b 1

variable [Fintype M]

def parity (S : Set M) : Bits M →ₗ[ZMod 2] ZMod 2 where
  toFun z := ∑ a ∈ S.toFinset, z a
  map_add' x y := by simp [sum_add_distrib]
  map_smul' a x := by simp [mul_sum]

def collapse (g : M → I) : Bits M →ₗ[ZMod 2] Bits I :=
  LinearMap.pi fun i ↦ parity (fiber g i)

def codeMap (E : Type) (g : M → I) := (collapse g).comp (marks E M)

structure Grouped [Fintype I] (T L : Rel E M) (s r : ℕ) (g : M → I) (C : Space I) : Prop where
  sectioned : Section T L
  count : Fintype.card I = r
  cover : ∀ i, ∃ a ∈ active L, g a = i
  rank : finrank (ZMod 2) C = s
  full : ∀ i, ∃ c ∈ C, c i ≠ 0
  weight : ∀ c ∈ C, c ≠ 0 → 4 ≤ wt c
  inj : Set.InjOn (marks E M) (L : Set (Bits (E ⊕ M)))
  range : ∀ z : Bits M, (∃ x ∈ L, marks E M x = z) ↔ support z ⊆ active L ∧ collapse g z ∈ C

def Reps (L : Rel E M) (g : M → I) (f : I → M) :=
  (∀ i, f i ∈ active L) ∧ LeftInverse g f

def restricted (L : Rel E M) (D : Set M) : Rel E M := center L (Sum.inr '' Dᶜ)

def MaxGroup (T L : Rel E M) (s r : ℕ) :=
  ∀ {K : Type} [Fintype K] (L' : Rel E M) (g' : M → K) (C' : Space K),
    Grouped T L' s r g' C' → (active L').ncard ≤ (active L).ncard

def ChooseGroups : Prop :=
  ∀ {E M : Type} [Fintype E] [Fintype M] (T : Rel E M) (s r : ℕ), Maximum T s r →
    0 < s → ∃ (I : Type) (_ : Fintype I) (L : Rel E M) (g : M → I) (C : Space I),
      Grouped T L s r g C ∧ MaxGroup T L s r

def Representatives : Prop :=
  ∀ {E M I : Type} [Fintype E] [Fintype M] [Fintype I] (T L : Rel E M)
    (s r : ℕ) (g : M → I) (C : Space I), Grouped T L s r g C →
    ∀ f : I → M, Reps L g f →
      let H := restricted L (Set.range f)
      Section T H ∧ Clean H ∧ finrank (ZMod 2) H = s ∧ active H = Set.range f ∧
      (∀ x ∈ H, ∀ i, x (.inr (f i)) = codeMap E g x i) ∧ H.map (codeMap E g) = C

def CoverSupport : Prop :=
  ∀ {E M I : Type} [Fintype E] [Fintype M] [Fintype I] (T L : Rel E M)
    (s r : ℕ) (g : M → I) (C : Space I), Grouped T L s r g C →
    ∀ j ∈ live L, ∃ f : I → M, Reps L g f ∧ j ∈ live (restricted L (Set.range f))

end GroupOptimization.GeneralDeltaIP.Relations
