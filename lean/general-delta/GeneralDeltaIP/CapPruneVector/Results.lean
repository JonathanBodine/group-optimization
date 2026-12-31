import GeneralDeltaIP.CapPruneVector.Chart
import GeneralDeltaIP.OddChart.Basic

/-! # Isolating a deviating row by pinning the remaining pivots -/

namespace GroupOptimization.GeneralDeltaIP.CapPrune

open Module Matrix Cap Detour Replication

private theorem isolate {E : Type} [Fintype E] {r : ℕ} {L : Submodule ℚ (E → ℚ)}
    (dim : finrank ℚ L = r) (I : Fin r → E) (T : Matrix (Fin r) E ℚ)
    (mem : ∀ i, T.row i ∈ L) (unit : ∀ i j, T.row i (I j) = if i = j then 1 else 0)
    (i : Fin r) :
    pinned L (I '' {j | j ≠ i}) = Submodule.span ℚ {T.row i} := by
  have inj := OddChart.read_injOn L dim I (OddChart.read_onto_of_rows L I
    (fun k ↦ ⟨T.row k,mem k,unit k⟩))
  apply le_antisymm
  · rintro x ⟨hx,hzero⟩
    refine Submodule.mem_span_singleton.mpr ⟨x (I i),?_⟩
    apply inj (L.smul_mem _ (mem i)) hx
    funext j
    change x (I i) * T.row i (I j) = x (I j)
    by_cases eq : i = j
    · subst j
      rw [unit,ite_eq_left (rfl : i = i),mul_one]
    rw [unit,ite_eq_right eq,mul_zero]
    exact (congrFun (LinearMap.mem_ker.mp hzero) ⟨_,j,Ne.symm eq,rfl⟩).symm
  apply Submodule.span_le.mpr
  apply Set.singleton_subset_iff.mpr
  refine ⟨mem i,LinearMap.mem_ker.mpr ?_⟩
  funext j
  obtain ⟨_,k,ne,rfl⟩ := j
  exact (unit i k).trans (ite_eq_right (Ne.symm ne))

theorem badVector : BadVector := by
  intro E _ L large
  obtain ⟨A,hA⟩ := exists_presentation L
  have bad := large.not_ge
  rw [rho_le_iff,hA.atMost_iff] at bad
  obtain ⟨I,hI⟩ := not_forall.mp bad
  obtain ⟨T,mem,unit,i,dev⟩ := deviating_chart hA (lt_of_not_ge hI)
  have nz : T.row i ≠ 0 := fun h ↦ by
    have eq := unit i i
    rw [h,ite_eq_left (rfl : i = i)] at eq
    exact zero_ne_one eq
  refine ⟨I '' {j | j ≠ i},?_⟩
  rw [isolate hA.dim I T mem unit i,finrank_span_singleton nz]
  exact ⟨rfl,T.row i,Submodule.subset_span rfl,dev⟩

end GroupOptimization.GeneralDeltaIP.CapPrune
