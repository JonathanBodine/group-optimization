import TrimodularChallenges.Weight
import TrimodularIP.Structural
import TrimodularIP.Structure.Extreme

/-! # The original-coordinate statement of Theorem 1.3

Use one loose row to lift the common residue to an integer row.
Repeated selectors in a minor force its determinant to vanish.
The position circuit test is equivalent to primitive extremality.
-/

set_option autoImplicit false

namespace GroupOptimization.TrimodularIP

open Circuits Matrix

theorem chargedRayWeight : ChargedRayWeight := by
  obtain ⟨R,hR,hr⟩ := chargedWeight
  refine ⟨R,by exact_mod_cast hR,?_⟩
  intro ι κ _ _ n D F γ hid hκ hminor hn hF Q L z hp hz hl hex τ _ r w hw hq he
  obtain ⟨k⟩ := hκ
  choose g _ hg using hF k
  have mod3 (a : ℤ) : (a : ZMod 3) = 0 ↔ (3:ℤ) ∣ a :=
    ZMod.intCast_zmod_eq_zero_iff_dvd a 3
  have eval (y : Fin n → ℤ) : ((g ⬝ᵥ y : ℤ) : ZMod 3) =
      γ ⬝ᵥ (fun j ↦ (y j : ZMod 3)) := by
    simp [dotProduct,hg]
  have hm : MassRows D F g := by
    refine ⟨⟨k⟩,?_,?_,?_,?_⟩
    · intro j
      obtain ⟨i,hi⟩ := hid j
      exact ⟨i,fun y ↦ by simp [mulVec,realMat,dotProduct,hi]⟩
    · intro s I J
      by_cases hi : Function.Injective I
      · by_cases hj : Function.Injective J
        · exact hminor s ⟨I,hi⟩ ⟨J,hj⟩
        obtain ⟨u,v,huv,hne⟩ := Function.not_injective_iff.mp hj
        rw [det_zero_of_column_eq hne (fun t ↦ by simp [huv]),abs_zero]
        exact zero_le_one
      obtain ⟨u,v,huv,hne⟩ := Function.not_injective_iff.mp hi
      rw [det_zero_of_row_eq hne (by ext t; simp [huv]),abs_zero]
      exact zero_le_one
    · intro i j
      obtain ⟨a,ha,ha'⟩ := hF i j
      obtain ⟨t,ht⟩ := (mod3 (a - g j)).mp (by rw [Int.cast_sub,ha',hg,sub_self])
      refine ⟨t,?_⟩
      rw [ha]
      exact_mod_cast (show a = g j + 3*t by omega)
    · by_contra! h
      exact hn (funext fun j ↦ (hg j).symm.trans ((mod3 _).mpr (h j)))
  have hd : MassData D F g (Representatives.row L) z := by
    refine ⟨hm,hp,hz,hl,?_⟩
    intro y hy ht
    apply lt_of_not_ge
    intro hle
    have hzero := (mod3 _).mpr ht
    rw [Int.cast_sub,eval,Int.cast_ofNat,sub_eq_zero] at hzero
    exact hex ⟨y,hy,hzero,hle⟩
  have bound := hr D F g (Representatives.row L) z hd r w hw
    (fun i hi ↦ (positionRay_iff hm.rounding).mpr (hq i hi)) he
  rw [Int.cast_natCast]
  refine le_trans (le_of_eq (Finset.sum_congr rfl fun i _ ↦ ?_)) bound
  have hiff : Charged g (r i) ↔ γ ⬝ᵥ (fun j ↦ (r i j : ZMod 3)) ≠ 0 := by
    rw [Charged,← mod3,eval]
  simp only [hiff]

end GroupOptimization.TrimodularIP
