import GroupOptimization.Minimization.LayerLabels
import GroupOptimization.Minimization.HeightOutput

/-!
# Charged multiplication in a finite abelian group

Given the integer remainder modulo the group order as an exact
rational register, compare the unary indices with that register.
Add the given group element once for each index below the remainder.
No conversion of a scalar register to an address is needed.
-/

namespace GroupOptimization.GroupSFM.Machine.Run

open Finset

private theorem repeat_mod {G : Type*} [AddCommGroup G] {m : ℕ}
    (e : Fin m ≃ G) (a : G) (z : ℤ) :
    ∑ _i ∈ (Finset.univ.filter fun i : Fin m ↦ (i.val : ℤ) < z % (m : ℤ)), a = z • a := by
  have hm : (0 : ℤ) < m := by exact_mod_cast (e.symm 0).pos
  have hz := Int.emod_nonneg z hm.ne'
  have hl := Int.emod_lt_of_pos z hm
  let i : Fin m := ⟨(z % (m : ℤ)).toNat,by omega⟩
  have hi : (Finset.univ.filter fun j : Fin m ↦ (j.val : ℤ) < z % (m : ℤ)) = Iio i := by
    ext j
    simp only [mem_filter,mem_univ,true_and,mem_Iio,Fin.lt_def,i]
    omega
  have hzero : m • a = 0 := by
    let _ := Fintype.ofEquiv _ e
    rw [← Fintype.card_fin m, Fintype.card_congr e]
    exact card_nsmul_eq_zero
  have he : (i.val : ℤ) + (z / m) * m = z := by
    rw [mul_comm]
    dsimp only [i]
    rw [Int.toNat_of_nonneg hz,Int.emod_add_mul_ediv]
  rw [hi,sum_const,Fin.card_Iio,← he,add_smul,mul_smul,natCast_zsmul,natCast_zsmul,
    hzero,smul_zero,add_zero]

variable {Ω : Type*} {E : Env Ω} {n m : Ω → ℕ}
  {G : Ω → Type*} [∀ u, AddCommGroup (G u)]
  {g : ∀ u, Fin (m u) ≃ G u} {a : ∀ u, G u} {z : Ω → ℤ}

theorem zsmulMod (ht : SP E (fun u ↦ .group (g u)))
    (ha : SP E (fun u ↦ .element (g u) (a u)))
    (hz : SP E (fun u ↦ .rat (z u % (m u : ℤ) : ℤ))) :
    SP E (fun u ↦ .element (g u) (z u • a u)) := by
  let R := fun u ↦ Finset.univ.filter fun i : Fin (m u) ↦ (i.val : ℤ) < z u % (m u : ℤ)
  have hm : SP E (fun u ↦ .mask (R u)) := by
    refine ht.snd.len.mask fun _ l hi ↦ ?_
    refine (hi.castQ.ltQ (hz.pull l)).iff fun i ↦ ?_
    simp only [R,mem_filter,mem_univ,true_and]
    norm_cast
  have hh : SP E (fun u ↦ .labels (g u) fun _ : Fin (m u) ↦ a u) :=
    ht.snd.len.vec fun _ l _ ↦ ha.pull l
  exact (ht.labelSum hh hm).congr fun u ↦ by unfold R; rw [repeat_mod (g u)]

theorem evaluateMod {label : ∀ u, Fin (n u) → G u} {x : ∀ u, Fin (n u) → ℤ}
    (ht : SP E (fun u ↦ .group (g u))) (hl : SP E (fun u ↦ .labels (g u) (label u)))
    (hx : SP E (fun u ↦ .heights fun i ↦ x u i % (m u : ℤ))) :
    SP E (fun u ↦ .element (g u) (∑ i, x u i • label u i)) := by
  have hv : SP E (fun u ↦ .labels (g u) fun i ↦ x u i • label u i) := by
    refine hl.len.vec fun _ l hi ↦ ?_
    exact (ht.pull l).zsmulMod ((hl.pull l).get hi) ((hx.pull l).entry hi)
  exact ht.labelSum hv hl.len.univ

end GroupOptimization.GroupSFM.Machine.Run
