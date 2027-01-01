import GeneralDeltaIP.Paper2.FlagChart

/-! # The order and the coordinate bounds of an identity chart -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Paper.S2.ShortFlag

open Matrix Module Saturation Cap GroupConstrainedIP Finset Polyhedra
open scoped Classical

variable {h k r n D : ℕ} {X Y : Submodule ℚ (Fin n → ℚ)}

open Intersection

def Whole (x : Fin n → ℚ) := ∃ z : Fin n → ℤ, intVec ℚ z = x

theorem whole_iff {x : Fin n → ℚ} : Whole x ↔ ∀ j, ∃ z : ℤ, (z : ℚ) = x j := by
  constructor
  · rintro ⟨z,rfl⟩ j
    exact ⟨z j,rfl⟩
  · intro h
    choose z hz using h
    exact ⟨z,funext hz⟩

theorem Whole.add {x y : Fin n → ℚ} (a : Whole x) (b : Whole y) : Whole (x+y) := by
  obtain ⟨z,rfl⟩ := a
  obtain ⟨w,rfl⟩ := b
  exact ⟨z+w,by ext; simp [intVec]⟩

theorem Whole.sub {x y : Fin n → ℚ} (a : Whole x) (b : Whole y) : Whole (x-y) := by
  obtain ⟨z,rfl⟩ := a
  obtain ⟨w,rfl⟩ := b
  exact ⟨z-w,by ext; simp [intVec]⟩

namespace Chart
variable (C : Chart X h)

def basis := finBasisOfFinrankEq ℤ (integralPoints X)
  ((finrank_integralPoints X).trans C.dim)

def M : Matrix (Fin h) (Fin h) ℤ := (rows C.basis).submatrix id C.I

def s := C.M.det.natAbs

theorem pos : 0 < C.s :=
  Nat.pos_of_ne_zero (PrimeChart.raw_ne_zero.mp (C.valid (presents_rows C.basis)))

theorem le : C.s ≤ rho X := maximal_bound C.basis C.I

theorem scaled (i j) : (C.s : ℚ) * |C.A i j| ≤ (rho X : ℚ) := by
  let Z := rows C.basis
  let J := Function.update C.I i j
  have e : C.s * (C.A i j).num.natAbs = magnitude Z J * (C.A i j).den := by
    have r := PrimeChart.raw_ratio (C.valid (presents_rows C.basis)) i j
    rw [C.asChart (presents_rows C.basis)] at r
    exact r
  let q := C.A i j
  have he : (C.s : ℚ) * |(q.num : ℚ)| = (magnitude Z J : ℚ) * q.den := by
    rw [← Int.cast_abs,← Int.natCast_natAbs, Int.cast_natCast]
    exact_mod_cast e
  have hd : 0 < (q.den : ℚ) := by exact_mod_cast q.den_pos
  have bound : magnitude Z J ≤ rho X := maximal_bound C.basis J
  calc
    _ = (C.s : ℚ) * |(q.num : ℚ) / q.den| := by rw [Rat.num_div_den q]
    _ = (magnitude Z J : ℚ) := by
      rw [abs_div,abs_of_pos hd,← mul_div_assoc,he,mul_div_cancel_right₀ _ hd.ne']
    _ ≤ _ := by exact_mod_cast bound

theorem entry (i j) : |C.A i j| ≤ (rho X : ℚ) :=
  (le_mul_of_one_le_left (abs_nonneg _) (show (1 : ℚ) ≤ C.s by exact_mod_cast C.pos)).trans
    (C.scaled i j)

abbrev Group := IP.Lattice.Label C.Mᵀ (0 : Fin h → ZMod 1)
def label : (Fin h → ℤ) →+ C.Group := IP.Lattice.read _ _

theorem card : Nat.card C.Group = C.s := by
  have hz : C.Mᵀ.det ≠ 0 := by rw [det_transpose]; exact Int.natAbs_pos.mp C.pos
  rw [Group, IP.Lattice.card _ _ hz, det_transpose,Nat.card_unique,mul_one]
  rfl

instance finite : Finite C.Group := Nat.finite_of_card_ne_zero (C.card.symm ▸ C.pos.ne')

def lift (z : Fin h → ℤ) : Fin n → ℚ := intVec ℚ z ᵥ* C.A

theorem lift_mem (z : Fin h → ℤ) : C.lift z ∈ X := C.mem _

theorem lift_sub (z w : Fin h → ℤ) : C.lift (z-w) = C.lift z - C.lift w := by
  have : intVec ℚ (z-w) = intVec ℚ z - intVec ℚ w := by ext; simp [intVec]
  rw [lift,this,sub_vecMul]; rfl

theorem lift_zero : C.lift 0 = 0 := by simp [lift,intVec, show (fun _ : Fin h ↦ (0:ℚ)) = 0 by rfl]

theorem integral {z : Fin h → ℤ} (hz : C.label z = 0) : Whole (C.lift z) := by
  obtain ⟨v,_,hv⟩ := (IP.Lattice.read_zero_iff _ _ _).mp hz
  change C.Mᵀ *ᵥ v = z at hv
  rw [mulVec_transpose] at hv
  subst z
  have add (i) : Whole (C.lift (C.M i)) := by
    refine ⟨(C.basis i).val,?_⟩
    exact (C.expand (mem_integralPoints.mp (C.basis i).property)).symm
  refine ⟨v ᵥ* rows C.basis,?_⟩
  have he : intVec ℚ (v ᵥ* C.M) = intVec ℚ v ᵥ* (overQ (rows C.basis)).submatrix id C.I := by
    ext; simp [intVec,vecMul,dotProduct,overQ,M]
  rw [lift,he,vecMul_vecMul,C.factor (presents_rows C.basis)]
  ext; simp [intVec,vecMul,dotProduct,overQ]

end Chart
end GroupOptimization.GeneralDeltaIP.Paper.S2.ShortFlag
