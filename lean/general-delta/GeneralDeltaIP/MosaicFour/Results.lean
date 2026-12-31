import GeneralDeltaChallenges.MosaicCone
import GeneralDeltaIP.Binary.Duality

/-! # A nonempty even edge set of the three-by-three bipartite graph -/

namespace GroupOptimization.GeneralDeltaIP.Mosaic

open Binary Relations Function Matrix Finset

/-- Shifting potentials at the fixed vertex allows arbitrary row and
column contributions. -/
private theorem lines (p q : Bits (Fin 3)) :
    (fun e : Nine ↦ p e.1 + q e.2) ∈ nine := by
  let z : Bits (Fin 2 ⊕ Fin 3) :=
    Sum.elim (fun i ↦ p 0 - p i.succ) (fun j ↦ p 0 + q j)
  refine ⟨z,?_⟩
  funext ⟨i,j⟩
  cases i using Fin.cases with
  | zero => exact sub_zero _
  | succ k =>
    change p 0 + q j - (p 0 - p k.succ) = p k.succ + q j
    abel

private theorem other {x : Bits Nine} (hx : x ∈ dual nine) {e : Nine}
    (nz : x e ≠ 0) (f : Nine → Fin 3)
    (line : (fun j ↦ if f j = f e then (1 : ZMod 2) else 0) ∈ nine) :
    ∃ j, f j = f e ∧ j ≠ e ∧ x j ≠ 0 := by
  by_contra! alone
  have h := mem_dual.mp hx _ line
  rw [dotProduct,sum_eq_single_of_mem e (mem_univ _)] at h
  · exact nz (by simpa using h)
  intro j _ ne
  by_cases eq : f j = f e
  · rw [alone j eq ne,mul_zero]
  simp [eq]

theorem fourWeight : FourWeight := by
  intro x hx nz
  obtain ⟨⟨a,b⟩,hab⟩ := Function.ne_iff.mp nz
  obtain ⟨⟨a',c⟩,eq,ne,hac⟩ := other hx hab Prod.fst (by
    simpa using lines (fun i ↦ if i = a then 1 else 0) 0)
  change a' = a at eq
  subst a'
  have cb : c ≠ b := fun h ↦ ne (Prod.ext rfl h)
  have column (j : Fin 3) (hit : x (a,j) ≠ 0) : ∃ i, i ≠ a ∧ x (i,j) ≠ 0 := by
    obtain ⟨⟨i,k⟩,same,diff,live⟩ := other hx hit Prod.snd (by
      simpa using lines 0 (fun l ↦ if l = j then 1 else 0))
    change k = j at same
    subst k
    exact ⟨i,fun h ↦ diff (Prod.ext h rfl),live⟩
  obtain ⟨d,da,hdb⟩ := column b hab
  obtain ⟨e,ea,hec⟩ := column c hac
  have sub : {(a,b),(a,c),(d,b),(e,c)} ⊆ support x := by
    rintro _ (rfl|rfl|rfl|rfl)
    · exact hab
    · exact hac
    · exact hdb
    exact hec
  apply le_trans _ (Set.ncard_le_ncard sub)
  rw [Set.ncard_insert_of_notMem (by simp [cb.symm,da.symm]),
    Set.ncard_insert_of_notMem (by simp [cb,ea.symm]),Set.ncard_pair (by simp [cb.symm])]

end GroupOptimization.GeneralDeltaIP.Mosaic
