import GeneralDeltaChallenges.AstraPackingCopies
import GeneralDeltaIP.SignedCopies.Results

/-! # Disjoint binary representatives of arbitrary conformal parts -/
noncomputable section
namespace GroupOptimization.GeneralDeltaIP.AstraPacking
open Matrix Finset Gain Paper.S7
open scoped Classical

variable {N h r m : ℕ} {G : Type} [AddCommGroup G]
  {T : Matrix (Fin h) (Fin N) ℤ} {W : Matrix (Fin r) (Fin N) ℤ}
  {γ : Fin N → G}

namespace Expansion
open Gain.SignedCopies

variable {x : Fin N → ℤ} {f : Fin m → Fin N → ℤ}

abbrev Rows (f : Fin m → Fin N → ℤ) (j : Fin N) :=
  Option (Σ i : Fin m, Fin (f i j).natAbs)

abbrev Slots (f : Fin m → Fin N → ℤ) := Σ j : Fin N, Rows f j
abbrev count (f : Fin m → Fin N → ℤ) := Fintype.card (Slots f)
abbrev idx (f : Fin m → Fin N → ℤ) := Fintype.equivFin (Slots f)

def parent (f : Fin m → Fin N → ℤ) (v : Fin (count f)) := ((idx f).symm v).1

theorem surj (f : Fin m → Fin N → ℤ) : Function.Surjective (parent f) :=
  fun j ↦ ⟨idx f ⟨j,none⟩,by simp [parent]⟩

def sign (x : Fin N → ℤ) (f : Fin m → Fin N → ℤ) (v : Fin (count f)) :=
  direction (x (parent f v))

def project (x : Fin N → ℤ) (f : Fin m → Fin N → ℤ) :
    (Fin (count f) → ℤ) →ₗ[ℤ] (Fin N → ℤ) where
  toFun y j := direction (x j) * ∑ i : Rows f j, y (idx f ⟨j,i⟩)
  map_add' u v := by ext; simp [sum_add_distrib,mul_add]
  map_smul' a u := by ext; simp [← Finset.mul_sum,mul_left_comm]

theorem map_eq (y : Fin (count f) → ℤ) (j : Fin N) :
    project x f y j = direction (x j) * ∑ i : Rows f j, y (idx f ⟨j,i⟩) := rfl

def atSlot (f : Fin m → Fin N → ℤ) (i : Fin m) (v : Slots f) : ℤ :=
  match v.2 with
  | none => 0
  | some t => if i = t.1 then 1 else 0

def part (f : Fin m → Fin N → ℤ) (i : Fin m) (v : Fin (count f)) :=
  atSlot f i ((idx f).symm v)

@[simp] theorem part_none (f : Fin m → Fin N → ℤ) (i : Fin m) (j : Fin N) :
    part f i (idx f ⟨j,none⟩) = 0 := by rw [part,Equiv.symm_apply_apply];rfl

@[simp] theorem part_some (f : Fin m → Fin N → ℤ) (i : Fin m) (j : Fin N)
    (t : Fin m) (k : Fin (f t j).natAbs) :
    part f i (idx f ⟨j,some ⟨t,k⟩⟩) = if i = t then 1 else 0 := by rw [part,Equiv.symm_apply_apply];rfl

theorem binary (f : Fin m → Fin N → ℤ) (i : Fin m) (v : Fin (count f)) :
    part f i v = 0 ∨ part f i v = 1 := by
  obtain ⟨⟨j,_|⟨t,k⟩⟩,rfl⟩ := (idx f).surjective v
  · simp
  simp;tauto

theorem word (f : Fin m → Fin N → ℤ) (v : Fin (count f)) :
    (∑ i, part f i) v = 0 ∨ (∑ i, part f i) v = 1 := by
  obtain ⟨⟨j,_|⟨t,k⟩⟩,rfl⟩ := (idx f).surjective v <;> simp

theorem abs_part {i : Fin m} (h : Agrees x (f i)) (j : Fin N) :
    direction (x j) * ((f i j).natAbs : ℤ) = f i j := by
  have := h j
  unfold direction
  rw [Int.natCast_natAbs]
  split
  next h1 => rw [neg_one_mul,abs_of_nonpos (this.2 h1.le),neg_neg]
  next h1 => rw [one_mul,abs_of_nonneg (this.1 (not_lt.mp h1))]

theorem recover (hf : Parts (lattice T) x f) (i : Fin m) :
    project x f (part f i) = f i := by
  funext j
  rw [map_eq,Fintype.sum_option,Fintype.sum_sigma]
  simpa [← ite_mul,apply_ite] using abs_part (hf.signs i) j

theorem kernel (T : Matrix (Fin h) (Fin N) ℤ) (x : Fin N → ℤ)
    (f : Fin m → Fin N → ℤ) (y : Fin (count f) → ℤ) :
    copied T (parent f) (sign x f) *ᵥ y = T *ᵥ project x f y := by
  funext i
  simp only [mulVec,dotProduct,copied,signedCols,of_apply,submatrix_apply,id]
  rw [← Equiv.sum_comp (idx f),Fintype.sum_sigma]
  simp [sign,parent,map_eq,mul_assoc,mul_add,Finset.mul_sum]

end Expansion
end GroupOptimization.GeneralDeltaIP.AstraPacking