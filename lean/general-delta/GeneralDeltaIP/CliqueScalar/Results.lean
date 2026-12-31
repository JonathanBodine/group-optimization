import GeneralDeltaIP.CliqueScalar.Basic
import GeneralDeltaIP.CliqueSix.Results

/-! # A potential or at most one missing elementary trace with gain -/

namespace GroupOptimization.GeneralDeltaIP.Clique

open Relations Module Block

theorem scalarDichotomy : ScalarDichotomy := by
  intro E M _ _ A S comp f g X dim
  by_cases kill : ∀ x ∈ X, f x = 0 → g x = 0
  · exact Or.inl (Scalar.potential kill)
  push Not at kill
  obtain ⟨u,hu,fu,gu⟩ := kill
  have bound := Scalar.rank X f g
  right
  intro y hy ny b miss z hz nz c absent
  have mem := Scalar.both hu fu gu hy b
  have other := Scalar.both hu fu gu hz c
  have eq : Scalar.tuple y b = Scalar.tuple z c := by
    by_contra ne
    obtain ⟨x,hx,ex|ex⟩ := sixImages A S comp (Scalar.record f g) (bound.trans (by omega))
      _ mem (Scalar.tuple_ne ny b) _ other (Scalar.tuple_ne nz c) ne
    · exact miss ⟨x,hx,Scalar.tuple_eq ex⟩
    exact absent ⟨x,hx,Scalar.tuple_eq ex⟩
  obtain ⟨yz,bc⟩ := Scalar.tuple_eq eq
  refine ⟨yz,bc,?_⟩
  by_contra! only
  have line : X.map f ≤ Submodule.span (ZMod 2) {y} := by
    intro w hw
    by_cases zero : w = 0
    · exact zero.symm ▸ Submodule.zero_mem _
    rw [only w hw zero]
    exact Submodule.subset_span rfl
  have small := (Submodule.finrank_mono line).trans_eq (finrank_span_singleton ny)
  obtain ⟨x,hx,val⟩ := exactTrace_of_together together A S comp (Scalar.record f g)
    (bound.trans (by omega)) _ mem (Scalar.tuple_ne ny b)
  exact miss ⟨x,hx,Scalar.tuple_eq val⟩

end GroupOptimization.GeneralDeltaIP.Clique
