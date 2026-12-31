import GeneralDeltaChallenges.CyclicRead
import GeneralDeltaIP.InterpolationTranspose.Results

/-! # Cyclic differences and increasing selections of columns -/

namespace GroupOptimization.GeneralDeltaIP.CyclicTest

open Relations PairRepair Interpolation Function Matrix
open scoped Classical

private theorem successor_cases {n : ℕ} (i : Fin (n+1)) :
    (i = Fin.last n ∧ after n i = 0) ∨ (after n i).val = i.val + 1 := by
  cases i using Fin.lastCases with
  | last => exact .inl ⟨rfl,by simp [after]⟩
  | cast i => right; simp [after]

private theorem after_injective (n : ℕ) : Injective (after n) := by
  intro i j eq
  cases i using Fin.lastCases <;> cases j using Fin.lastCases <;>
    simp [after] at eq ⊢ <;> first | exact eq | exact (Fin.succ_ne_zero _ eq.symm).elim

private theorem read_single (n : ℕ) (i : Fin (n+1)) :
    cyclic n (Pi.single (after n i) 1) =
      Pi.single (after n i) 1 + Pi.single i 1 := by
  funext j
  let e (k : Fin (n+1)) : Bits (Fin (n+1)) := Pi.single k 1
  change e (after n i) j + e (after n i) (after n j) = e (after n i) j + e i j
  simp only [e,Pi.single_apply,(after_injective n).eq_iff]

private theorem transpose_entry {n : ℕ} {d : Bits (Fin (n+1)) →ₗ[ZMod 2] Bits (Fin (n+1))}
    (tr : transposes (cyclic n) d) (x : Bits (Fin (n+1))) (i : Fin (n+1)) :
    d x (after n i) = x (after n i) + x i := by
  -- Test the transpose against a single potential at the next vertex.
  have test := tr x (Pi.single (after n i) 1)
  rw [read_single,dotProduct_add,dotProduct_single,dotProduct_single,dotProduct_single,
    mul_one,mul_one,mul_one] at test
  exact test

theorem cyclicReading : CyclicReading := by
  intro n
  have tr : transposes (cyclic n) (derivative n) := by
    intro x y
    change x ᵥ* LinearMap.toMatrix' (cyclic n) ⬝ᵥ y = _
    rw [← dotProduct_mulVec,LinearMap.toMatrix'_mulVec]
  exact ⟨Finite.injective_iff_bijective.mp (after_injective n),tr,transpose_entry tr⟩

theorem keepAdjacent : KeepAdjacent := by
  intro m n p i j eq
  rcases successor_cases (p i) with ⟨last,first⟩|step
  · have top : i = Fin.last m := p.injective (le_antisymm (p.monotone (Fin.le_last _))
      (last.symm ▸ Fin.le_last (p (Fin.last m))))
    have low : j = 0 := p.injective (le_antisymm
      (by rw [← eq,first]; exact Fin.zero_le _) (p.monotone (Fin.zero_le _)))
    rw [top,low,after,Fin.lastCases_last]
  rw [eq] at step
  have lt : i < j := p.lt_iff_lt.mp (by omega)
  have next : j.val = i.val + 1 := by
    by_contra ne
    let l : Fin (m+1) := ⟨i.val+1,by omega⟩
    have left := p.strictMono (show i < l by change i.val < i.val+1; omega)
    have right := p.strictMono (show l < j by change i.val+1 < j.val; omega)
    omega
  rcases successor_cases i with ⟨last,_⟩|succ
  · exact (lt.not_ge (last.symm ▸ Fin.le_last j)).elim
  exact Fin.ext (succ.trans next.symm)

theorem pad : Pad := by
  intro m n C small room
  have extra : m+1 - C.ncard ≤ Cᶜ.ncard := by
    rw [Set.ncard_compl,Nat.card_fin]
    omega
  obtain ⟨D,sub,count⟩ := Set.exists_subset_card_eq extra
  have dis : Disjoint C D := Set.disjoint_left.mpr fun _ hc hd ↦ sub hd hc
  have card : (C ∪ D).toFinset.card = m+1 := by
    rw [← Set.ncard_coe_finset,Set.coe_toFinset,Set.ncard_union_eq dis,count]
    omega
  refine ⟨(C ∪ D).toFinset.orderEmbOfFin card,?_⟩
  rw [Finset.range_orderEmbOfFin,Set.coe_toFinset]
  exact Set.subset_union_left

end GroupOptimization.GeneralDeltaIP.CyclicTest
