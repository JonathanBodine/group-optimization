import TrimodularIP.Rounding.FourMarks
import TrimodularIP.Sites.Shade

/-! # Splitting the three pair witnesses in Appendix A.4 -/

namespace GroupOptimization.TrimodularIP.Neighbors

open Circuits Sites Sites.Clique Finset
open scoped Classical

variable {ι : Type} [Fintype ι] {V : Submodule ℝ (ι → ℝ)}
  {m : Fin 4 → ι} {S : Finset ι} {a : ι → ℤ}

/-- Only the three specified sites need to be present in the shade.
Other nonnegative coefficients cannot reduce either half's weight. -/
theorem markedPairs (hv : UnitSpace V) (he : Excludes V m) (hs : Shade V m 0 a)
    (hc : S.card = 3) (hh : ∀ i ∈ S, a i = 1)
    (hpair : ∀ k ∈ S, ∃ w, ConePoint V w ∧ w (m 0) = 0 ∧
      (∀ i ∈ S, w i = if i = k then 0 else 1) ∧ a ⬝ᵥ w = 2)
    (hadj : ∀ j, j ≠ 0 → ∃ q, PairRay V m 0 j q) : AllPairs V m := by
  have lower (w) (hw : ConePoint V w) (ho : ∀ i ∈ S, w i = 1) : 3 ≤ weight m w := by
    have hle : (∑ i ∈ S, a i * w i) ≤ a ⬝ᵥ w :=
      sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun i _ _ ↦ mul_nonneg (hs.pos i) (hw.2 i))
    have eq : ∑ i ∈ S, a i * w i = 3 := by
      rw [sum_congr rfl (g := fun _ ↦ (1:ℤ)) (fun i hi ↦ by rw [hh i hi,ho i hi,mul_one])]
      simp [hc]
    rw [eq,hs.eval hw.1] at hle
    have : 0 ≤ w (m 0) := hw.2 _
    omega
  obtain ⟨i,j,k,hij,hik,hjk,rfl⟩ := card_eq_three.mp hc
  obtain ⟨p,hp,cp,ep,ap⟩ := hpair i (by simp)
  obtain ⟨q,hq,cq,eq,aq⟩ := hpair j (by simp)
  obtain ⟨r,hr,cr,er,ar⟩ := hpair k (by simp)
  have wp : weight m p = 2 := by rwa [hs.eval hp.1,cp,mul_zero,sub_zero] at ap
  have wq : weight m q = 2 := by rwa [hs.eval hq.1,cq,mul_zero,sub_zero] at aq
  have wr : weight m r = 2 := by rwa [hs.eval hr.1,cr,mul_zero,sub_zero] at ar
  obtain ⟨y,z,hy,hz,hadd,half⟩ := ((hp.add hq).add hr).split_two hv
  have ones (t) (ht : t ∈ ({i,j,k} : Finset ι)) : y t = 1 ∧ z t = 1 := by
    apply half
    simp only [Pi.add_apply,ep t ht,eq t ht,er t ht]
    simp only [mem_insert,mem_singleton] at ht
    rcases ht with rfl|rfl|rfl <;> simp [hij,hik,hjk,hij.symm,hik.symm,hjk.symm]
  have ly := lower y hy fun t ht ↦ (ones t ht).1
  have lz := lower z hz fun t ht ↦ (ones t ht).2
  have total : weight m y + weight m z = 6 := by
    rw [← weight_add,← hadd,weight_add,weight_add,wp,wq,wr]
    decide
  intro u v huv
  by_cases hu : u = 0
  · subst u
    exact hadj v huv.symm
  by_cases hv' : v = 0
  · subst v
    obtain ⟨x,hx⟩ := hadj u huv
    exact ⟨x,hx.1,hx.2.1,fun t ↦ by simp [hx.2.2,or_comm]⟩
  obtain ⟨d,hd⟩ := (by decide : ∀ u v : Fin 4, u ≠ v → u ≠ 0 → v ≠ 0 →
    ∃ d, ∀ t, t ≠ u → t ≠ v → t = 0 ∨ t = d) u v huv hu hv'
  have bound : (p + q + r) (m d) ≤ 2 := by
    rw [hadd,Pi.add_apply]
    have := binary_three hv he hy (by omega : weight m y = 3) d
    have := binary_three hv he hz (by omega : weight m z = 3) d
    omega
  have miss : p (m d) = 0 ∨ q (m d) = 0 ∨ r (m d) = 0 := by
    simp only [Pi.add_apply] at bound
    have hp' : 0 ≤ p (m d) := hp.2 _
    have hq' : 0 ≤ q (m d) := hq.2 _
    have hr' : 0 ≤ r (m d) := hr.2 _
    omega
  rcases miss with h|h|h
  · exact pair_of_weight_two hv he huv hd hp wp cp h
  · exact pair_of_weight_two hv he huv hd hq wq cq h
  exact pair_of_weight_two hv he huv hd hr wr cr h

end GroupOptimization.TrimodularIP.Neighbors
