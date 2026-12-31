import GeneralDeltaIP.HeightLayers.Results
import GeneralDeltaIP.HeightIntervals.Results
import GeneralDeltaIP.HeightCopies.View

/-! # A symmetric height bound from the packing of binary words -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Terrain

open Finset Matrix Module Function
open Gain
open GroupOptimization.GeneralDeltaIP.Flow
open scoped Classical

variable {n N h k r a d : ℕ}

private theorem castKernel (U : Matrix (Fin k) (Fin n) ℤ) (x : Fin n → ℤ) :
    realMatrix U *ᵥ realGain x = 0 ↔ U *ᵥ x = 0 := by
  have eq : realMatrix U *ᵥ realGain x = realGain (U *ᵥ x) :=
    funext fun i ↦ ((Int.castRingHom ℝ).map_mulVec U x i).symm
  rw [eq]
  simp [realGain,funext_iff]

private theorem truncError (x : ℝ) : |x| ≤ |(truncate x : ℝ)| + 1 := by
  unfold truncate
  split
  · rename_i h
    rw [abs_of_nonneg h]
    linarith [Int.lt_floor_add_one x,le_abs_self (⌊x⌋ : ℝ)]
  rename_i h
  rw [abs_of_neg (lt_of_not_ge h),Int.cast_neg,abs_neg]
  linarith [Int.lt_floor_add_one (-x),le_abs_self (⌊-x⌋ : ℝ)]

private theorem positive (tr : Truncate) {c : ℕ} (U : Matrix (Fin k) (Fin n) ℤ)
    (D : Atlas n) (ok : D.Valid) (rep : D.Presents U univ)
    (lim : PackLimit U univ c) {x : Fin n → ℝ} {p : D.V → ℝ}
    (box : Inside 0 1 x) (hx : D.Realizes x p) (v : D.V) :
    |p v| ≤ (c : ℝ) + 1 := by
  obtain ⟨y,bits,hy⟩ := tr D ok x p box hx
  let q := fun v ↦ (truncate (p v) : ℝ)
  obtain ⟨f,words,load⟩ := layers D ok y q bits hy (fun j ↦ ⟨_,rfl⟩)
    v (truncate (p v)).natAbs (by simp [q])
  have size : (truncate (p v)).natAbs ≤ c := by
    apply lim _ f
    · intro j
      obtain ⟨bin,nz,reads⟩ := words j
      have supp : On univ (realGain (f j)) := fun i hi ↦ (hi (mem_univ _)).elim
      exact ⟨fun i hi ↦ (hi (mem_univ _)).elim,bin,
        (castKernel U _).mp ((rep _ supp).mpr reads),nz⟩
    intro i
    apply (load i).trans
    rcases bits i with e|e <;> simp [e]
  have le : |(truncate (p v) : ℝ)| ≤ (c : ℝ) := by
    simpa using (show ((truncate (p v)).natAbs : ℝ) ≤ (c : ℝ) from Nat.cast_le.mpr size)
  exact (truncError _).trans (add_le_add_left le _)

theorem heightBound : HeightBound := by
  intro n k c U D ok rep one lim x p _ box hx v
  have u : realMatrix U *ᵥ (1 : Fin n → ℝ) = 0 := by
    rw [show (1 : Fin n → ℝ) = realGain 1 by ext; simp [realGain]]
    exact (castKernel U _).mpr one
  obtain ⟨q,hq⟩ := (rep _ (fun i hi ↦ (hi (mem_univ _)).elim)).mp u
  have bq := positive truncateHeights U D ok rep lim (fun i ↦ ⟨by simp,le_rfl⟩) hq v
  let y := (1/2 : ℝ) • (1+x)
  let s := (1/2 : ℝ) • (q+p)
  have bs : Inside 0 1 y := by
    intro i
    obtain ⟨lo,up⟩ := abs_le.mp (box i)
    simp only [y,Pi.smul_apply,Pi.zero_apply,Pi.add_apply,Pi.one_apply,smul_eq_mul]
    constructor <;> linarith
  have hs : D.Realizes y s := by
    constructor
    · intro w
      simp only [s,Pi.smul_apply,Pi.add_apply,hq.1 w,hx.1 w,smul_eq_mul]
      ring
    intro j
    unfold y
    rw [Atlas.reads,dotProduct_smul,dotProduct_add,← Atlas.reads,← Atlas.reads,hq.2 j,hx.2 j]
    simp only [s,Atlas.value,Pi.smul_apply,Pi.add_apply,smul_eq_mul]
    ring
  have bd := positive truncateHeights U D ok rep lim bs hs v
  simp only [s,Pi.smul_apply,Pi.add_apply,smul_eq_mul] at bd
  rw [abs_le] at bd bq ⊢
  push_cast
  constructor <;> linarith

end GroupOptimization.GeneralDeltaIP.Terrain
