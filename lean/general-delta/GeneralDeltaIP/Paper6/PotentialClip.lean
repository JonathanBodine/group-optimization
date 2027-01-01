import GeneralDeltaIP.Paper6.PotentialShift
import GeneralDeltaIP.Paper6.PotentialViews
import GeneralDeltaIP.Batching.Blocks

/-! # Localizing around a half-integral optimizer independent of the query -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Paper.S6.Potential

open Finset Matrix Stable Stable.Box
open Stable.Clause (Literal)
open GroupSFM GroupSFM.Machine GroupConstrainedIP
open scoped Classical

variable {n g B : ℕ} {C : Stable.Box.System (Fin n)} {w t x : Fin n → ℤ}
  {I H : Type} [Fintype I] [AddCommGroup H] [Fintype H]

def Compatible (R : I → Reading n) (f : (Fin n → ℤ) → H) :=
  ∃ a : (Fin n → ℤ) →+ H, ∀ y z, (∀ i, diff (R i) y = diff (R i) z) →
    f y - f z = a (y-z)

theorem takeSize (S : Finset ℕ) (a : ℤ) : |take S a| ≤ S.card := by
  unfold take
  refine (abs_sum_le_sum_abs ..).trans ?_
  calc
    _ ≤ ∑ _ ∈ S, (1:ℤ) := by
      refine sum_le_sum fun i _ ↦ ?_
      unfold hop
      split_ifs <;> norm_num
    _ = _ := by simp

theorem closePoint {T : Finset ℕ} (hx : holds C x) (ht : Center C w t)
    (sub : T ⊆ range (4*C.k+1)) (few : (range (4*C.k+1) \ T).card ≤ B+g)
    (i : Fin n) : |(x-moves x t T) i - Stable.Box.floor t i| ≤ (B:ℤ)+g+1 := by
  let S := range (4*C.k+1)
  let a := 2*x i-t i
  have eq : take (S \ T) a = take S a - take T a := sum_sdiff_eq_sub sub
  have full : |a - 2*take S a| ≤ 1 := by
    unfold S
    rw [takeRange]
    have bound : |a| ≤ 4*C.k := by
      have := bounds hx i
      have := abs_le.mp (bounded ht.1 i)
      rw [abs_le]
      unfold a
      omega
    have := abs_le.mp bound
    rw [abs_le]
    omega
  have almost : |take (S \ T) a| ≤ (B:ℤ)+g := by
    refine (takeSize _ _).trans ?_
    exact_mod_cast few
  have := abs_le.mp almost
  have := abs_le.mp full
  change |x i - take T a - t i/2| ≤ _
  have defa : a = 2*x i - t i := rfl
  rw [abs_le]
  omega

theorem clip {f : (Fin n → ℤ) → H} {R : I → Reading n}
    (size : Fintype.card H ≤ g) (h : Short C R B) (hf : Compatible R f)
    (hx : holds C x) (ht : Center C w t) :
    ∃ y, holds C y ∧ f y = f x ∧ w ⬝ᵥ x ≤ w ⬝ᵥ y ∧
      ∀ i, |y i - Stable.Box.floor t i| ≤ (B:ℤ)+g+1 := by
  let S := range (4*C.k+1)
  obtain ⟨a,valid⟩ := hf
  obtain ⟨A,sub,small,still⟩ := changed h x t S hx (shift hx ht S).1
  obtain ⟨W,inc,same,few⟩ := Decomposition.short_subsum (fun r ↦ a (layer x t r)) A
  let T := A \ W
  have inside : T ⊆ S := sdiff_subset.trans sub
  have bound : (S \ T).card ≤ B+g := by
    have eq : S \ T = (S \ A) ∪ W := by
      ext r
      simp only [T,mem_sdiff,mem_union]
      have : r ∈ W → r ∈ A := @inc r
      have : r ∈ A → r ∈ S := @sub r
      tauto
    rw [eq]
    exact (card_union_le ..).trans (Nat.add_le_add small (few.le.trans size))
  have chosen := shift hx ht T
  refine ⟨_,chosen.1,?_,chosen.2,closePoint hx ht inside bound⟩
  apply sub_eq_zero.mp
  rw [valid _ _ (still T sdiff_subset),sub_right_comm,sub_self,zero_sub,map_neg,
    ← sum_moves,map_sum,show T = A \ W by rfl,sum_sdiff_eq_sub inc,same,sub_self,neg_zero]

end GroupOptimization.GeneralDeltaIP.Paper.S6.Potential
