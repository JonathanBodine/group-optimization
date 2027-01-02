module

public import Challenges.DeltaModularIP.Shared.Frames
public import Challenges.DeltaModularIP.Shared.ReadoutBounds

/-!
# Explicit bounds for graphic frames, grids and walls
-/

@[expose] public section

namespace GroupOptimization.DeltaModularIP.Cliques

/-- Theorem 7.10. The distance bound adds the costs of gain balancing, hub localization,
readout repair by Theorem 6.8(3) (Graphic readout) and linearization of the exterior readings. -/
def frameDistanceBound (k : ℕ) : ℕ :=
  let k₁ := k + 2 * f k
  let c₁ := f k₁ + f (k₁ + 2 * f k₁)
  let k₂ := k + 2 * (f k + c₁)
  f k + c₁ + GraphicReadouts.h₁ (f k₂) + 7 * f k₂

/-- Appendix C.9. The side length Fᵢ(x) needed to retain a grid or cone of side x
after removing at most i nonregular layers. -/
def gridExpansion : ℕ → ℕ → ℕ
  | 0, x => x
  | i + 1, x =>
    let a := 2 ^ 12
    let x' := gridExpansion i x
    2 * x' * a ^ (a * x')

/-- Theorem 7.15. The threshold m₀(k,r) from the cone and grid cases of Appendix C.9. -/
def gridWallThreshold (k r : ℕ) : ℕ :=
  let b := 2 * r + 6
  let s₀ := gridExpansion k (200 + b)
  let cR := 2 * s₀ * b
  let q := 2 * s₀ * (3 * cR + 6) + 6
  gridExpansion k (q + 10)

/-- Theorem 7.16. The wall order m(ℓ) sufficient to remove binary error at most h. -/
def binaryWallOrder (h ℓ : ℕ) : ℕ :=
  let ν := 2 ^ h
  let u := (h + 1) * ℓ
  2 + ν * u + 2 * u * ν ^ (ν * u)

/-- Theorem 7.16. The order nᵢ with i descent rounds left, keeping h fixed throughout. -/
def wallDescentOrder (h t : ℕ) : ℕ → ℕ
  | 0 => binaryWallOrder h t
  | i + 1 => binaryWallOrder h (2 * wallDescentOrder h t i)

end GroupOptimization.DeltaModularIP.Cliques
