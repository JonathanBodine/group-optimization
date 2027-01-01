import GeneralDeltaIP.Paper2.FlagClasses

/-! # Coordinates on the quotient of the flag -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Paper.S2.ShortFlag

open Matrix Module Saturation Cap GroupConstrainedIP Finset Polyhedra
open scoped Classical

variable {h k r n D : ℕ} {X Y : Submodule ℚ (Fin n → ℚ)}

/-- The coordinates of A occur in B. The remaining positions of B are J. -/
structure Frame (X Y : Submodule ℚ (Fin n → ℚ)) (h k r : ℕ) where
  A : Chart X h
  B : Chart Y k
  J : Fin r → Fin k
  inj : Function.Injective J
  sub : X ≤ Y
  nested : ∀ i, ∃ t, B.I t = A.I i
  apart : ∀ i j, A.I i ≠ B.I (J j)
  cover : ∀ t, (∃ i, A.I i = B.I t) ∨ ∃ j, J j = t
  dim : h + r = k

namespace Frame

variable (F : Frame X Y h k r)

def col (j) := F.B.I (F.J j)
def T : Matrix (Fin r) (Fin n) ℚ := F.B.A.submatrix F.J id

def base (x : Fin n → ℚ) := (x ∘ F.A.I) ᵥ* F.A.A
def coord (x : Fin n → ℚ) (i) := x (F.col i) - F.base x (F.col i)

theorem base_mem (x) : F.base x ∈ X := F.A.mem _
theorem base_fixed {x} (hx : x ∈ X) : F.base x = x := F.A.expand hx

theorem base_read (x : Fin n → ℚ) (i) : F.base x (F.A.I i) = x (F.A.I i) :=
  congrFun (F.A.read _) i

theorem tail_mem (v : Fin r → ℚ) : v ᵥ* F.T ∈ Y := by
  rw [vecMul_eq_sum]
  exact Submodule.sum_mem Y fun i _ ↦ Y.smul_mem _ (F.B.row (F.J i))

theorem tail_at (v : Fin r → ℚ) (t : Fin k) :
    (v ᵥ* F.T) (F.B.I t) = ∑ j, if F.J j = t then v j else 0 := by
  rw [vecMul_eq_sum, Finset.sum_apply]
  refine sum_congr rfl fun j _ ↦ ?_
  change v j * F.B.A.submatrix id F.B.I (F.J j) t = _
  rw [F.B.pivot,Matrix.one_apply]
  split <;> simp

theorem tail_zero (v : Fin r → ℚ) (i) : (v ᵥ* F.T) (F.A.I i) = 0 := by
  obtain ⟨t,ht⟩ := F.nested i
  rw [← ht, F.tail_at]
  refine sum_eq_zero fun j _ ↦ ite_eq_right ?_
  exact fun h ↦ F.apart i j (ht.symm.trans (congrArg F.B.I h.symm))

theorem tail_read (v : Fin r → ℚ) (i) : (v ᵥ* F.T) (F.col i) = v i := by
  simp [col,F.tail_at,F.inj.eq_iff]

theorem decompose {y : Fin n → ℚ} (hy : y ∈ Y) :
    F.base y + F.coord y ᵥ* F.T = y := by
  apply F.B.recover (Y.add_mem (F.sub (F.base_mem _)) (F.tail_mem _)) hy
  intro t
  rcases F.cover t with ⟨i,e⟩|⟨j,rfl⟩
  · rw [← e,Pi.add_apply,F.tail_zero,F.base_read,add_zero]
  · change F.base y (F.col j) + (F.coord y ᵥ* F.T) (F.col j) = y (F.col j)
    rw [F.tail_read,coord,add_sub_cancel]

theorem coord_sub (x y) : F.coord (x-y) = F.coord x - F.coord y := by
  have he : F.base (x-y) = F.base x - F.base y :=
    sub_vecMul F.A.A (x ∘ F.A.I) (y ∘ F.A.I)
  ext i
  simp only [coord,he,Pi.sub_apply]
  ring

theorem coord_smul (a : ℚ) (x) : F.coord (a • x) = a • F.coord x := by
  have he : F.base (a • x) = a • F.base x := smul_vecMul a (x ∘ F.A.I) F.A.A
  ext i
  simp [coord,he,mul_sub]

theorem zero_iff {y} (hy : y ∈ Y) : F.coord y = 0 ↔ y ∈ X := by
  constructor
  · intro hz
    have he := F.decompose hy
    rw [hz,zero_vecMul,add_zero] at he
    exact he ▸ F.base_mem _
  · intro hx
    ext i
    simp [coord,F.base_fixed hx]

end Frame
end GroupOptimization.GeneralDeltaIP.Paper.S2.ShortFlag
