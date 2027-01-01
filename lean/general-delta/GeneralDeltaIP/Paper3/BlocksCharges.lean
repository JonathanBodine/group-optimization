import GeneralDeltaChallenges.Paper3BlocksAlgorithm

/-!
# Polynomial charges of the finite-table algorithm
-/

noncomputable section

set_option autoImplicit false

namespace GroupOptimization.GeneralDeltaIP.Paper.S3

open Function TableCluster
open Module (finrank)
open scoped Classical

namespace Test


namespace Code

variable {I E K W J : Type}

def pathVisits (e : ℕ) := 16*(e+1)^2 + e*(32*(e+1)^3) + 32*(e+1)^2
def basisVisits (i e : ℕ) := (i+1)*(32*(1+i+e)^2)

def roundVisits (i e w : ℕ) := basisVisits i e + basisVisits i e +
  w*(e*pathVisits e) + scanCharge e w

def editVisits (i e j : ℕ) := 8*(1+j) + (i+1)*pivotCharge i e

theorem sum_bound {A : Type} (X : Finset A) (f : A → ℕ) {c : ℕ}
    (charges : ∀ x, f x ≤ c) : ∑ x ∈ X, f x ≤ X.card * c := by
  simpa using Finset.sum_le_sum (s := X) (f := f) (g := fun _ ↦ c) (fun x _ ↦ charges x)

theorem all_bound {A : Type} [Fintype A] {f : A → ℕ} {c : ℕ} (charges : ∀ x, f x ≤ c) :
    ∑ x, f x ≤ Fintype.card A * c := by simpa using sum_bound Finset.univ f charges

variable [Field K] [Fintype E]

theorem levels_charge (P H X : Set E) (a b : E → E → K) (n : ℕ) :
    (levels P H X a b n).visits =
      16*(Fintype.card E+1)^2 + n*(32*(Fintype.card E+1)^3) := by
  induction n with
  | zero => simp [levels]
  | succ n ih =>
    simp only [levels,ih,Nat.succ_mul]
    omega

theorem path_charge (P H X : Set E) (a b : E → E → K) (y : E) :
    (findPath P H X a b y).visits ≤ pathVisits (Fintype.card E) := by
  exact le_of_eq (by simp only [findPath,levels_charge,pathVisits])

variable [Fintype I]

theorem gauss_charge (M : Matrix I E K) (X : Set E) (r : ℕ) :
    (gauss M X r).visits ≤ (r+1)*(32*(1+Fintype.card I+Fintype.card E)^2) := by
  induction r generalizing M X with
  | zero =>
    simp only [gauss,Nat.zero_add,one_mul]
    exact (Nat.pow_le_pow_left (by omega : Fintype.card E+1 ≤
      1+Fintype.card I+Fintype.card E) 2).trans (Nat.le_mul_of_pos_left _ (by decide))
  | succ r ih =>
    rw [Nat.succ_mul (r+1),gauss]
    split
    · exact Nat.le_add_left _ _
    next i x _ =>
      conv_rhs => rw [Nat.add_comm]
      exact Nat.add_le_add_left (ih _ _) _

theorem eliminate_charge (a : I → W) (b : E → W) (M : Matrix I E K)
    (U V : Finset W) (r : ℕ) :
    (eliminate a b M U V r).visits ≤ r * pivotCharge (Fintype.card I) (Fintype.card E) := by
  induction r generalizing M U V with
  | zero => simp [eliminate]
  | succ r ih =>
    rw [eliminate,Nat.succ_mul]
    split
    · exact Nat.le_add_left _ _
    next i e _ =>
      conv_rhs => rw [Nat.add_comm]
      exact Nat.add_le_add_left (ih _ _ _) _

variable [Fintype W]

theorem attempt_charge (M : Matrix I E K) (P : Set E)
    (s : W → Set E) (L : Set W) (u : State E) :
    (attempt M P s L u).visits ≤ roundVisits (Fintype.card I) (Fintype.card E) (Fintype.card W) := by
  exact Nat.add_le_add_right (Nat.add_le_add
    (Nat.add_le_add (gauss_charge _ _ _) (gauss_charge _ _ _))
    (all_bound fun i ↦ all_bound fun e ↦ path_charge _ _ _ _ _ _)) _

theorem iterate_charge (M : Matrix I E K) (P : Set E) (s : W → Set E)
    (L : Set W) (u : State E) (r : ℕ) :
    (iterate M P s L u r).visits ≤
      r * roundVisits (Fintype.card I) (Fintype.card E) (Fintype.card W) := by
  induction r generalizing u with
  | zero => simp [iterate]
  | succ r ih =>
    rw [iterate,Nat.succ_mul]
    split
    · exact (attempt_charge M P s L u).trans (Nat.le_add_left _ _)
    next u' _ =>
      conv_rhs => rw [Nat.add_comm]
      exact Nat.add_le_add (attempt_charge M P s L u) (ih u')

variable [Fintype J]

omit [Fintype W] in
theorem apply_charge (M : Matrix I E K) (p : I → E) (t : J → E → W)
    (X : Finset J) (r : ℕ) :
    (applyTests M p t X r).visits ≤
      r * editVisits (Fintype.card I) (Fintype.card E) (Fintype.card J) := by
  induction r generalizing X with
  | zero => simp [applyTests]
  | succ r ih =>
    rw [Nat.succ_mul r,applyTests]
    split
    · exact (Nat.le_add_right _ ((Fintype.card I+1) * pivotCharge (Fintype.card I)
        (Fintype.card E))).trans (Nat.le_add_left _ _)
    next j _ =>
      conv_rhs => rw [Nat.add_comm]
      exact Nat.add_le_add (Nat.add_le_add_left (eliminate_charge _ _ _ _ _ _) _) (ih _)

theorem combine_charge (M : Matrix I E K) (p : I → E) (P : Set E)
    (s : J → W → Set E) (D : J → Set W) (t : J → E → Option W) :
    (combine M p P s D t).visits ≤
      Fintype.card E * (Fintype.card J *
        editVisits (Fintype.card I) (Fintype.card E) (Fintype.card J)) +
      assemblyCharge (Fintype.card I) (Fintype.card E) (Fintype.card W) (Fintype.card J) := by
  unfold combine
  dsimp only
  apply Nat.add_le_add_right
  refine (sum_bound _ _ (fun _ ↦ apply_charge _ _ _ _ _)).trans ?_
  exact Nat.mul_le_mul_right _ (Finset.card_image_le.trans (by rw [Finset.card_univ]))

theorem solve_charge (M : Matrix I E K) (p : I → E) (P : Set E)
    (s : J → W → Set E) (L : J → Set W) :
    (solve M p P s L).visits ≤
      visitBound (Fintype.card I) (Fintype.card E) (Fintype.card W) (Fintype.card J) := by
  unfold solve visitBound
  dsimp only
  exact Nat.add_le_add (all_bound fun j ↦ iterate_charge M P (s j) (L j)
    ⟨∅,∅,Set.range p⟩ (Fintype.card I + 1)) (combine_charge _ _ _ _ _ _)

end Code

end Test

end GroupOptimization.GeneralDeltaIP.Paper.S3
