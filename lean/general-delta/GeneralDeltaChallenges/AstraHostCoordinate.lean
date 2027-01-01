import GeneralDeltaChallenges.AstraHostBoard

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Astra.Host

open Matrix Module GroupSFM GroupSFM.Machine GroupConstrainedIP
open scoped Classical

/-! # Lemma F.5. Coordinates for the two shores

Y is the specified shore and X its complement. The basis and inverse
are in blocks [K L] and [Q;R]. K uses the private X indices, L uses
the private Y indices outside the shared slots s. On the shared slots
L gives the common vectors w, in correspondence with J. -/

variable {m k : ℕ}

def width (k : ℕ) := 2 ^ k - 1

def tri (t : Bool) : (k : ℕ) → Matrix (Fin k) (Fin (width k)) ℤ
  | 0 => 0
  | 1 => (1 : Matrix (Fin 1) (Fin 1) ℤ)
  | 2 => !![1, 0, 1; 0, 1, if t then -1 else 1]
  | _ + 3 => 0

structure Data (S : Shore m) where
  a : ℕ
  b : ℕ
  ix : Fin a → Fin S.n
  iy : Fin b → Fin S.n
  J : Fin S.k → Fin S.n
  s : Fin S.k → Fin b
  K : Matrix (Fin S.d) (Fin a) ℤ
  L : Matrix (Fin S.d) (Fin b) ℤ
  Q : Matrix (Fin a) (Fin S.d) ℤ
  R : Matrix (Fin b) (Fin S.d) ℤ
  t : Bool

namespace Data

variable {S : Shore m} (D : Data S)

def w := D.L.submatrix id D.s

def T := D.w * tri D.t S.k

def proj := D.R.submatrix D.s id

def mapX := fromRows D.proj D.Q

def xPlus := D.mapX * ((S.part S.Yᶜ).fromCols D.T)

def yPlus := D.R * ((S.part S.Y).fromCols D.T)

def basis := D.K.fromCols D.L

def code : Value :=
  .pair (numbers D.ix) (.pair (numbers D.iy) (.pair (numbers D.J) (.pair (numbers D.s)
    (.pair (tab D.K) (.pair (tab D.L) (.pair (tab D.Q) (.pair (tab D.R) (.bit D.t))))))))

structure Valid : Prop where
  dim : D.a + D.b = S.d
  xsize : D.a + S.k = rk (overQ S.H) S.Yᶜ
  ysize : D.b = rk (overQ S.H) S.Y
  xsel : ∀ i, D.ix i ∈ S.Yᶜ
  ysel : ∀ i, D.iy i ∈ S.Y
  jsel : ∀ i, D.J i ∈ S.Yᶜ
  jin : Function.Injective D.J
  sin : Function.Injective D.s
  keptX : D.K = S.H.submatrix id D.ix
  keptY : ∀ i ∉ Set.range D.s, D.L.col i = S.H.col (D.iy i)
  invert : D.Q * D.K = 1 ∧ D.Q * D.L = 0 ∧ D.R * D.K = 0 ∧ D.R * D.L = 1
  total : D.K * D.Q + D.L * D.R = 1
  det : ∃ e : (Fin D.a ⊕ Fin D.b) ≃ Fin S.d, IsUnit (D.basis.submatrix id e.symm).det
  privateX : ∀ i, ∃ z, D.K *ᵥ z = S.H.col (D.J i) - D.w.col i
  common : LinearMap.range (overQ D.w).mulVecLin = S.joint S.Y
  sideX : LinearMap.range (overQ D.K).mulVecLin ⊔ S.joint S.Y = spanAt (overQ S.H) S.Yᶜ
  sideY : LinearMap.range (overQ D.L).mulVecLin = spanAt (overQ S.H) S.Y
  xtu : D.xPlus.IsTotallyUnimodular
  ytu : D.yPlus.IsTotallyUnimodular
  xunits : ∃ I : (Fin S.k ⊕ Fin D.a) → (Fin S.Yᶜ.card ⊕ Fin (width S.k)), D.xPlus.submatrix id I = 1
  yunits : ∃ I : Fin D.b → (Fin S.Y.card ⊕ Fin (width S.k)), D.yPlus.submatrix id I = 1
  directions : ∀ j, (overQ S.H).col j ∈ S.joint S.Y → ∃ l, Dir (S.H.col j) (D.T.col l)

end Data

def Shore.src (S : Shore m) := Value.pair (.pair (.idx 1) (.rat 1))
  (.pair S.code (.pair (.idx S.k) (.mask S.Y)))

def Coordinates : Prop :=
  (∀ {m : ℕ} (S : Shore m), finrank ℚ (S.joint S.Y) = S.k ∧ S.toBoard.anchors S.Y) ∧
  BitRun (fun S : Σ m, Shore m ↦ S.2.src)
    (fun S y ↦ ∃ (D : Data S.2) (b : Bool), D.Valid ∧ (b = true ↔ S.2.holds S.2.Y) ∧
      y = .pair (.bit b) D.code)

end GroupOptimization.GeneralDeltaIP.Astra.Host
