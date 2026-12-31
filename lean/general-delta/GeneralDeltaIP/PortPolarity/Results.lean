import GeneralDeltaChallenges.PortLinks
import GroupOptimization.TU.Basic

/-! # A common signing for the three exported rows -/

namespace GroupOptimization.GeneralDeltaIP.PortLinks

open Finset Matrix
open GroupOptimization.GeneralDeltaIP.Flow Gain.Reading

variable {t : ℕ}

private theorem activeSites (x y : Fin t → ℤ)
    (hx : mass x ≤ 2) (hy : mass y ≤ 2) (hz : mass (x+y) ≤ 2) :
    ∃ S : Finset (Fin t), S.card ≤ 3 ∧ OnSites S x ∧ OnSites S y := by
  let S := univ.filter fun i ↦ x i ≠ 0 ∨ y i ≠ 0
  have bound : (S.card : ℤ) * 2 ≤ mass x + mass y + mass (x+y) := by
    calc
      _ = ∑ _i ∈ S, (2 : ℤ) := by simp
      _ ≤ _ := by
        unfold mass S
        rw [sum_filter,← sum_add_distrib,← sum_add_distrib]
        refine sum_le_sum fun i _ ↦ ?_
        rw [Pi.add_apply]
        split <;> simp only [abs_eq_max_neg] <;> omega
  refine ⟨S,by omega,fun i hi ↦ ?_,fun i hi ↦ ?_⟩
  · exact by_contra fun ne ↦ hi (mem_filter.mpr ⟨mem_univ _,.inl ne⟩)
  exact by_contra fun ne ↦ hi (mem_filter.mpr ⟨mem_univ _,.inr ne⟩)

private theorem balanced (x y : Fin t → ℤ) (hx : ∀ i, |x i| ≤ 1)
    (hy : ∀ i, |y i| ≤ 1) (hz : ∀ i, |(x+y) i| ≤ 1) :
    ∃ η : Fin t → ℤ, Signs η ∧ Polyhedra.Ternary (η ⬝ᵥ x) ∧
      Polyhedra.Ternary (η ⬝ᵥ y) ∧ Polyhedra.Ternary (η ⬝ᵥ (x+y)) := by
  let A : Matrix (Fin 3) (Fin t) ℤ := Matrix.of ![x,y,-(x+y)]
  obtain ⟨cols,rows⟩ := Polyhedra.ghouilaHouri _ _ A
  have tu : A.IsTotallyUnimodular := by
    apply rows.mpr
    intro s
    refine ⟨s,Subset.rfl,fun i ↦ ?_⟩
    rw [sdiff_self,show (⊥ : Finset (Fin 3)) = ∅ from rfl,sum_empty,sub_zero,
      ← univ_inter s,← sum_ite_mem,Fin.sum_univ_three]
    have a := abs_le.mp (hx i)
    have b := abs_le.mp (hy i)
    have c := abs_le.mp (hz i)
    rw [Pi.add_apply] at c
    simp [A,Polyhedra.Ternary]
    split_ifs <;> omega
  obtain ⟨P,_,ok⟩ := cols.mp tu univ
  let η := fun i ↦ if i ∈ P then (1 : ℤ) else -1
  have dot (z : Fin t → ℤ) : η ⬝ᵥ z = (∑ i ∈ P, z i) - ∑ i ∈ univ \ P, z i := by
    rw [sum_sdiff_eq_sub (subset_univ P),dotProduct]
    calc
      _ = ∑ i, ((if i ∈ P then z i else 0) - (z i - if i ∈ P then z i else 0)) := by
        apply sum_congr rfl
        intro i _
        by_cases hi : i ∈ P <;> simp [η,hi]
      _ = _ := by rw [sum_sub_distrib,sum_sub_distrib,sum_ite_mem,univ_inter]
  have bound (j) : Polyhedra.Ternary (η ⬝ᵥ A j) := by rw [dot]; exact ok j
  refine ⟨η,fun i ↦ ?_,bound 0,bound 1,?_⟩
  · by_cases hi : i ∈ P <;> simp [η,hi]
  have h : Polyhedra.Ternary (η ⬝ᵥ -(x+y)) := bound 2
  rw [dotProduct_neg] at h
  unfold Polyhedra.Ternary at *
  omega

private theorem cancel {z η : Fin t → ℤ} (sign : Signs η)
    (small : Polyhedra.Ternary (η ⬝ᵥ z)) (two : mass z = 2) : η ⬝ᵥ z = 0 := by
  have even : 2 ∣ mass z - η ⬝ᵥ z := by
    rw [mass,dotProduct,← sum_sub_distrib]
    refine dvd_sum fun i _ ↦ ?_
    have h : η i = 1 ∨ η i = -1 := abs_eq_abs.mp (by simpa using sign i)
    rcases h with h|h <;> rw [h,abs_eq_max_neg] <;> simp <;> omega
  unfold Polyhedra.Ternary at small
  omega

theorem polarizeOf (tern : Ternary) : Polarize := by
  intro t x y sx sy sz
  obtain ⟨S,card,ox,oy⟩ := activeSites x y (tern sx).1 (tern sy).1 (tern sz).1
  obtain ⟨η,sign,u,v,w⟩ := balanced x y (tern sx).2 (tern sy).2 (tern sz).2
  exact ⟨S,η,card,sign,⟨ox,cancel sign u⟩,⟨oy,cancel sign v⟩,
    ⟨fun i hi ↦ by simp [ox i hi,oy i hi],cancel sign w⟩⟩

end GroupOptimization.GeneralDeltaIP.PortLinks
