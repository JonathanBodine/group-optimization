module

public import Challenges.DeltaModularIP.Defs
public import Challenges.CongruencySubmodular.Families

/-!
# Supermodular rewards, polynomial tests and transversals
-/

@[expose] public section

noncomputable section

namespace GroupOptimization.DeltaModularIP.Transversal

open GroupOptimization.Positive Finset
open scoped Classical

variable {E : Type} [DecidableEq E] {d m : ℕ}

/-- Section P.1. The family contains the empty set and is closed under union and intersection.
The reward is supermodular on this family and is zero on the empty set. -/
structure Reward (L : Finset (Finset E)) (𝔉 : Finset E → ℝ) : Prop where
  ring : RingFamily L
  empty : ∅ ∈ L
  supermodular : Supermodular L 𝔉
  zero : 𝔉 ∅ = 0

/-- Section P.1. A multilinear polynomial is given by its squarefree coefficients c_I.
On membership bits the monomial indexed by I contributes precisely when I ⊆ S. -/
def value {K : Type} [AddCommMonoid K] (a : Finset E → K) (S : Finset E) : K :=
  ∑ I ∈ S.powerset, a I

/-- Section P.1. Degree at most d in the multilinear representative. -/
def DegreeAtMost {K : Type} [Zero K] (d : ℕ) (a : Finset E → K) : Prop :=
  ∀ I, d < I.card → a I = 0

/-- Lemmas P.1 and P.2. The indicator vector of Z over 𝕂. -/
def bits (𝕂 : Type*) [Field 𝕂] (Z : Finset E) : E → 𝕂 :=
  fun x ↦ if x ∈ Z then 1 else 0

/-- Lemma 14.4 (Common values on the cube). Start at s₀ = 1 and apply the recurrence once per
prime in order. -/
def commonCubeLength (primes : List ℕ) (d₀ k : ℕ) : ℕ :=
  primes.foldl (fun s p ↦ s * (1 + (p - 1) * k * d₀ * (1 + s) ^ d₀)) 1

end GroupOptimization.DeltaModularIP.Transversal

namespace GroupOptimization.DeltaModularIP.SignedCycles

open scoped Classical

variable {V E I G : Type} {n m r v : ℕ}

/-! ## Section 14. Transversals for polynomial tests in several characteristics -/

/-- Section 14. Ring families contain the empty set and the real-valued
supermodular function is normalized there. -/
abbrev PositiveSets [DecidableEq E] (L : Finset (Finset E)) (𝔉 : Finset E → ℝ) :=
  Transversal.Reward L 𝔉

/-- Section 14. The minimum cardinality of a set meeting every positive member. -/
def τ [DecidableEq E] (L : Finset (Finset E)) (𝔉 : Finset E → ℝ) : ℕ :=
  sInf {k | ∃ T : Finset E, T.card = k ∧ Positive.Meets L 𝔉 T}

/-- Section 14. Evaluate on the membership bits of X. -/
def test [DecidableEq E] {K : Type} [CommSemiring K] (P : MvPolynomial E K) (X : Finset E) :=
  MvPolynomial.eval (fun i ↦ if i ∈ X then 1 else 0) P

/-- Lemma 14.3 (Group equations as polynomial tests). For each prime p dividing the group order,
the proof tests equality in the p-primary component. The group equation holds exactly when all
tests pass. -/
def GroupTests [DecidableEq E] [AddCommGroup G] [Fintype G] (L : Finset (Finset E))
    (γ : Finset E → G) (ρ : G) (t : ℕ) : Prop :=
  let m := Fintype.card G
  let primes := {p : ℕ // p.Prime ∧ p ∣ m}
  ∃ I : ∀ p : primes, MvPolynomial E (ZMod p.val),
    (∀ p, (I p).totalDegree ≤ t * m * (p.val ^ m.factorization p.val - 1) ∧
      ∀ S ∈ L, test (I p) S = 0 ∨ test (I p) S = 1) ∧
    ∀ S ∈ L, γ S = ρ ↔ ∀ p, test (I p) S = 1

/-- Lemma 14.4 (Common values on the cube). Starting at s₀ = 1, process the primes in order,
including repeats. -/
def cubeBound (p : Fin r → ℕ) (d₀ k : ℕ) : ℕ :=
  Transversal.commonCubeLength (List.ofFn p) d₀ k

/-- Lemma 14.5 (Multilinear forms against a test in another characteristic). A Boolean input is a
set of positions (slot, coordinate). Evaluate the form over the first field on the corresponding d
vectors. -/
def formValue {p d s : ℕ}
    (A : MultilinearMap (RingHom.id (ZMod p)) (fun _ : Fin d ↦ Fin s → ZMod p) (ZMod p))
    (X : Finset (Fin d × Fin s)) :=
  A fun j i ↦ if (j, i) ∈ X then 1 else 0

/-- Lemma 14.5(ii) (Multilinear forms against a test in another characteristic). Start at Ŝ₂ and
process p₃ through pᵣ, skipping the first prime of the list of tests, which is p₂. -/
def tensorBound (p : Fin (r + 1) → ℕ) (d dP : ℕ) : ℕ :=
  (List.ofFn p).tail.foldl (fun S q ↦
    let d' := (q - 1) * dP * (1 + d * S) ^ dP
    S * (8 * (d' + 1)) ^ d) ((8 * (dP + 1)) ^ d)

end GroupOptimization.DeltaModularIP.SignedCycles

namespace GroupOptimization.DeltaModularIP.StableBox

open scoped Classical

variable {E G : Type} [Fintype E]

/-- Section 15.1. Enumerate the ring family on the finite ground set for Section 14.
Only the reward is normalized at the empty set. -/
def SupermodularOn (L : Set (Finset E)) (𝔉 : Finset E → ℝ) : Prop :=
  Transversal.Reward L.toFinset 𝔉

/-- Lemma 15.1 and Appendix Q.1. A set of at most c elements meets all positive
members of any such ring family if each of them changes the label. -/
def BlocksPositiveSets (ψ : Finset E → G) (c : ℕ) : Prop :=
  ∀ (L : Set (Finset E)) (𝔉 : Finset E → ℝ), SupermodularOn L 𝔉 →
    (∀ X ∈ L, 0 < 𝔉 X → ψ X ≠ ψ ∅) →
    ∃ J : Finset E, J.card ≤ c ∧ Positive.Meets L.toFinset 𝔉 J

end GroupOptimization.DeltaModularIP.StableBox
