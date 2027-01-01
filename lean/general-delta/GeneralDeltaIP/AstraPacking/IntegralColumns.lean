import GeneralDeltaChallenges.AstraPackingUniform
import GeneralDeltaIP.ThinPacking.Lattice
import GeneralDeltaIP.Paper7.ResidueWidth

/-! # Independent integer levels in a small dilation -/
noncomputable section
namespace GroupOptimization.GeneralDeltaIP.AstraPacking
open Matrix Finset Gain Paper.S7
open scoped Classical

variable {N h r m : ℕ} {G : Type} [AddCommGroup G]
  {T : Matrix (Fin h) (Fin N) ℤ} {W : Matrix (Fin r) (Fin N) ℤ}
  {γ : Fin N → G}

namespace Grid

variable {d k L Q : ℕ} {ε : ℝ}
  {A : Matrix (Fin r) (Fin r) ℤ}

open private binary_width from GeneralDeltaIP.Paper7.ResidueWidth
open private wide_image image_hull from GeneralDeltaIP.FlatHits.Results

theorem determinant (h : ∀ i, ∃ z : Fin r → ℤ, A.col i + (3 : ℤ) • z = Pi.single i 1) :
    A.det ≠ 0 := by
  let φ := Int.castRingHom (ZMod 3)
  have eq : φ.mapMatrix A = 1 := by
    ext i j
    obtain ⟨z,e⟩ := h j
    have c := congrArg φ (congrFun e i)
    change φ (A i j) = _
    simpa [φ,Matrix.one_apply,Pi.single_apply,show (3 : ZMod 3) = 0 by decide] using c
  intro a
  have := φ.map_det A
  rw [a,map_zero,eq,det_one] at this
  exact zero_ne_one this

theorem basis (r : ℕ) (hε : 0 < ε) :
    ∃ H : ℝ, 0 < H ∧ ∀ {m N h d : ℕ} (T : Matrix (Fin h) (Fin N) ℤ)
      (W : Matrix (Fin r) (Fin N) ℤ), 0 < m → BoundedStack T W d →
      Wide (continuousGains T W) (H*m) →
      ∃ (A : Matrix (Fin r) (Fin r) ℤ) (x : Fin r → Fin N → ℝ), A.det ≠ 0 ∧
        ∀ i, (∀ j, 0 ≤ x i j ∧ x i j ≤ 1) ∧ realMatrix T *ᵥ x i = 0 ∧
          realGain (A.col i) = (ε/m) • (realMatrix W *ᵥ x i) := by
  obtain ⟨H,hH,hit⟩ := flatHits flatness r 1 zero_lt_one ε hε
  refine ⟨H,hH,?_⟩
  intro m N h d T W hm st wide
  let S := sites T W univ 1
  let S' := (fun y ↦ (0 : Fin r → ℝ) + (m : ℝ)⁻¹ • y) '' S
  have ws : Wide S' H := wide_image (by positivity)
    (by rw [div_inv_eq_mul];exact binary_width st wide) 0
  have h0 : (0 : Fin r → ℝ) ∈ S' := ⟨0,zero_site ..,by simp⟩
  have all (i : Fin r) :
      ∃ (p z : Fin r → ℤ) (x : Fin N → ℝ), p + (3 : ℤ) • z = Pi.single i 1 ∧
        (∀ j, 0 ≤ x j ∧ x j ≤ 1) ∧ realMatrix T *ᵥ x = 0 ∧
        realGain p = (ε/m) • (realMatrix W *ᵥ x) := by
    obtain ⟨p,z,y,e,a,b⟩ := hit _ ((sites_finite ..).image _) ws 0 h0 (Pi.single i 1)
    obtain ⟨v,u,rfl⟩ := image_hull S 0 _ a
    obtain ⟨x,_,box,ker,rfl⟩ := convex_lift u
    exact ⟨p,z,x,by norm_num at e;exact e,box,ker,by simpa [div_eq_mul_inv,mul_smul] using b⟩
  choose p z x eq a using all
  exact ⟨Matrix.of fun i j ↦ p j i,x,determinant (fun i ↦ ⟨z i,eq i⟩),a⟩

end Grid
end GroupOptimization.GeneralDeltaIP.AstraPacking