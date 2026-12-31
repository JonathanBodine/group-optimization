import GeneralDeltaChallenges.Interpolation

/-! # Integer prices on all gain sites

Extending the objective beyond a pinned binary box makes every gain site
available. The extension separates the box from all other integer points.
-/

namespace GroupOptimization.GeneralDeltaIP.Gain

open Matrix

variable {N h r : ℕ} {G : Type} [AddCommGroup G]

def norm (c : Fin N → ℤ) : ℤ := ∑ i, |c i|

def violation (I : Box N) (x : Fin N → ℤ) : ℤ :=
  ∑ i, (max (I.lower i - x i) 0 + max (x i - I.upper i) 0)

def price (I : Box N) (c x : Fin N → ℤ) : ℤ :=
  c ⬝ᵥ x + (1 + 3 * norm c) * violation I x

def Penalty : Prop :=
  ∀ {N : ℕ} (I : Box N) (c x : Fin N → ℤ),
    -norm c + (1 + 2 * norm c) * violation I x ≤ price I c x ∧
    (I.Contains x → price I c x = c ⬝ᵥ x ∧ price I c x ≤ norm c) ∧
    (¬ I.Contains x → norm c < price I c x) ∧
    ∀ y z w, z + w = x + y →
      (∀ i, min (x i) (y i) ≤ z i ∧ z i ≤ max (x i) (y i)) →
      price I c z + price I c w ≤ price I c x + price I c y

/-- Words of a single gain site need not satisfy the box. -/
def Site (T : Matrix (Fin h) (Fin N) ℤ) (W : Matrix (Fin r) (Fin N) ℤ)
    (γ : Fin N → G) (m : ℕ) (f : Fin h → ℤ) (t : Fin r → ℤ) (g : G)
    (z : Fin r → ℤ) (x : Fin N → ℤ) : Prop :=
  T *ᵥ x = f ∧ label γ x = g ∧ W *ᵥ x = t + (m : ℤ) • z

def Minima : Prop :=
  ∀ {N h r : ℕ} {G : Type} [AddCommGroup G] [Fintype G]
    (T : Matrix (Fin h) (Fin N) ℤ) (W : Matrix (Fin r) (Fin N) ℤ)
    (γ : Fin N → G) (d m : ℕ) (f : Fin h → ℤ) (t : Fin r → ℤ) (g : G)
    (I : Box N) (c : Fin N → ℤ),
    FullGains T W d → d.factorial * (Fintype.card G).factorial ∣ m →
    Halves T W γ m → (∃ z x, Site T W γ m f t g z x) →
    ∃ F : (Fin r → ℤ) → ℤ,
      (∀ z, (∃ x, Site T W γ m f t g z x ∧ F z = price I c x) ∧
        ∀ x, Site T W γ m f t g z x → F z ≤ price I c x) ∧
      ∀ x y z, x + y = (2 : ℤ) • z → 2 * F z ≤ F x + F y

end GroupOptimization.GeneralDeltaIP.Gain
