import GeneralDeltaChallenges.SiteMotion
import GeneralDeltaChallenges.MidpointBox

/-! # Localizing a doubled-grid optimum by pinning outward directions -/

namespace GroupOptimization.GeneralDeltaIP.Terrain.Sorted

open Finset

variable {n s : ℕ} {H : Type} [AddCommGroup H] (A : Fin s → Placement n)

def legal (D : Fin s → (Fin 3 → ℤ) → Prop) (y : Fin n → ℤ) : Prop :=
  ∀ j, D j (lower (A j) y) ∧ D j (upper (A j) y)

def val (w : Fin s → (Fin 3 → ℤ) → ℤ) (c y : Fin n → ℤ) : ℤ :=
  (∑ j, (w j (lower (A j) y) + w j (upper (A j) y))) + ∑ i, c i * y i

def mark (l : Fin s → (Fin 3 → ℤ) → H) (y : Fin n → ℤ) : H :=
  ∑ j, l j (lower (A j) y)

/-- All sites may use different domains, rewards and arbitrary group-valued
tables. The only bound on the number of pins comes from degree three. -/
def MotionBox : Prop :=
  ∀ {H : Type} [AddCommGroup H] [Fintype H] {t : ℕ}, PolyHit.HitAt H 3 t →
    ∀ {n s : ℕ} (A : Fin s → Placement n) (D : Fin s → (Fin 3 → ℤ) → Prop)
      (w : Fin s → (Fin 3 → ℤ) → ℤ) (l : Fin s → (Fin 3 → ℤ) → H)
      (c : Fin n → ℤ) {x z : Fin n → ℤ},
      (∀ j, ∀ {h r}, D j h → D j r → D j (h ⊓ r) ∧ D j (h ⊔ r) ∧
        w j h + w j r ≤ w j (h ⊓ r) + w j (h ⊔ r)) →
      Midpoint (legal A D) (val A w c) →
      (∀ i, x i % 2 = 0) → legal A D x →
      (∀ u, (∀ i, u i % 2 = 0) → legal A D u → mark A l u = mark A l x →
        val A w c u ≤ val A w c x) →
      legal A D z → (∀ i, |z i - x i| ≤ 1) →
      (∀ u, legal A D u → (∀ i, |u i - x i| ≤ 1) → val A w c u ≤ val A w c z) →
      ∃ T : Finset (Fin n), T.card ≤ t ∧ ∀ y, legal A D y →
        (∀ i ∈ T, (z i - x i) * (y i - z i) ≤ 0) → val A w c y ≤ val A w c z

end GroupOptimization.GeneralDeltaIP.Terrain.Sorted
