import TrimodularIP.RepresentativeCode.Certificate
import TrimodularIP.Toolkit.Decomposition

/-! # The two lists of trial circuits for Proposition 4.7(b) -/

set_option autoImplicit false
noncomputable section

namespace GroupOptimization.TrimodularIP.RepresentativeCode

open Matrix Finset Circuits Representatives Polyhedra IP GroupConstrainedIP GroupSFM GroupSFM.Machine
open scoped Classical

variable {m n p : ℕ} {M : Mat ℤ m n}

open Sites Toolkit GroupConstrainedIP.Certificates

variable {T : Mat ℤ m n} {x g z q : Fin n → ℤ} {S : Set (Fin n)}
    {b : (Fin n → ℝ) →ₗ[ℝ] ℝ} {δ : ℝ}

theorem plusNull (hx : T *ᵥ x = 0) (hz : BestBox T 0 0 (-x) x g z) :
    T *ᵥ (x+z) = 0 := by
  rw [mulVec_add,hx,le_antisymm hz.1.2.2.2 hz.1.2.2.1,zero_add]

theorem minusNull (hx : T *ᵥ x = 0) (hz : BestBox T 0 0 (-x) x g z) :
    T *ᵥ (x-z) = 0 := by
  rw [mulVec_sub,hx,le_antisymm hz.1.2.2.2 hz.1.2.2.1,sub_zero]

def trials (ht : T.IsTotallyUnimodular) (hx : T *ᵥ x = 0) (hz : BestBox T 0 0 (-x) x g z) :=
  stack (directions ht (plusNull hx hz)) (directions ht (minusNull hx hz))

theorem trial_spec (ht : T.IsTotallyUnimodular) (hx : T *ᵥ x = 0)
    (hz : BestBox T 0 0 (-x) x g z) (i : Fin (n+n)) :
    trials ht hx hz i = 0 ∨
      (Circuits.Circuit (null T) (trials ht hx hz i) ∧ 0 ≤ trials ht hx hz i) := by
  revert i
  rw [Fin.forall_fin_add]
  constructor
  · intro i
    rw [show trials ht hx hz (i.castAdd n) = directions ht (plusNull hx hz) i by ext; exact stack_left _ _ _ _]
    exact positive_direction ht _ (by rw [add_comm]; exact neg_le_iff_add_nonneg.mp hz.1.1) i
  intro i
  rw [show trials ht hx hz (Fin.natAdd n i) = directions ht (minusNull hx hz) i by ext; exact stack_right _ _ _ _]
  exact positive_direction ht _ (sub_nonneg.mpr hz.1.2.1) i

def findTrial (Q : Mat ℤ m n) (S : Set (Fin n)) (b : (Fin n → ℝ) →ₗ[ℝ] ℝ)
    (δ : ℝ) (g : Fin n → ℤ) :=
  if h : ∃ i, Offends S b δ g (Q i) then Q (Machine.pick h) else 0

def Bound (V : Submodule ℝ (Fin n → ℝ)) (x g : Fin n → ℤ) (S : Set (Fin n))
    (b : (Fin n → ℝ) →ₗ[ℝ] ℝ) (δ : ℝ) :=
  ∀ y ∈ V, -realVec x ≤ y → y ≤ realVec x → realVec g ⬝ᵥ y ≤ majorant S b δ (realVec x)

theorem findTrial_spec (ht : T.IsTotallyUnimodular) (hx : T *ᵥ x = 0)
    (hp : 0 < δ) (hb : ∀ x ∈ null T, 0 ≤ x → 0 ≤ b x)
    (hg : ∀ q, Circuits.Circuit (null T) q → |g ⬝ᵥ q| ≤ 3)
    (hz : BestBox T 0 0 (-x) x g z) (S : Set (Fin n)) :
    let q := findTrial (trials ht hx hz) S b δ g
    (q = 0 ∧ Bound (null T) x g S b δ) ∨
      (Cheap (inside (null T) S) b δ q ∧ g ⬝ᵥ q ≠ 0) := by
  unfold findTrial
  split
  next he =>
    obtain ⟨hs,hlo,hne⟩ := Machine.pick_spec he
    rcases trial_spec ht hx hz (Machine.pick he) with h|⟨hq,hn⟩
    · exact (hne (by rw [h,dotProduct_zero])).elim
    exact .inr ⟨⟨circuit_restrict hq hs,hn,hlo⟩,hne⟩
  next he =>
    refine .inl ⟨rfl,no_offense ht hx hp hb hg hz ?_⟩
    rintro v (rfl|rfl) hv i hi
    · apply he
      refine ⟨i.castAdd n,?_⟩
      rwa [show trials ht hx hz (i.castAdd n) = directions ht hv i by ext; exact stack_left _ _ _ _]
    apply he
    refine ⟨Fin.natAdd n i,?_⟩
    rwa [show trials ht hx hz (Fin.natAdd n i) = directions ht hv i by ext; exact stack_right _ _ _ _]

end GroupOptimization.TrimodularIP.RepresentativeCode
