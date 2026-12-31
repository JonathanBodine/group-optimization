import GeneralDeltaIP.CliqueEdges.Simple

/-! # One side of every partition spans the complete edge list

Two differences with disjoint supports come from potentials such that
each pair of vertices agrees on at least one potential. A pair separated
by the first forces the second potential to be constant everywhere.
-/

namespace GroupOptimization.GeneralDeltaIP.Clique

open Binary Module

namespace EdgeTests

variable {n : ℕ}

theorem spans (S : Set (Edge n))
    (h : ∀ x ∈ gradient n, (∀ i ∈ S, x i = 0) → x = 0) :
    edgeRank S = finrank (ZMod 2) (gradient n) := by
  have inj : Function.Injective ((restrictCoords (ZMod 2) S).domRestrict (gradient n)) := by
    intro x y eq
    apply Subtype.ext
    apply sub_eq_zero.mp
    apply h _ ((gradient n).sub_mem x.property y.property)
    exact fun i hi ↦ sub_eq_zero.mpr (congrFun eq ⟨i,hi⟩)
  have rank := LinearMap.finrank_range_of_inj inj
  rwa [LinearMap.range_domRestrict] at rank

theorem constant_of_disjoint {x y : Fin n → ZMod 2}
    (nz : difference n x ≠ 0)
    (sep : ∀ i, difference n x i = 0 ∨ difference n y i = 0) :
    difference n y = 0 := by
  have pairs (a b : Fin n) (ne : x a ≠ x b) : y a = y b := by
    rcases lt_trichotomy a b with lt|rfl|gt
    · exact sub_eq_zero.mp ((sep ⟨(a,b),lt⟩).resolve_left (sub_ne_zero.mpr ne))
    · exact (ne rfl).elim
    exact (sub_eq_zero.mp ((sep ⟨(b,a),gt⟩).resolve_left (sub_ne_zero.mpr ne.symm))).symm
  obtain ⟨e,he⟩ := Function.ne_iff.mp nz
  have ne : x e.val.1 ≠ x e.val.2 := sub_ne_zero.mp he
  have same (a : Fin n) : y a = y e.val.1 := by
    by_cases eq : x a = x e.val.1
    · exact (pairs a _ (eq.trans_ne ne)).trans (pairs _ _ ne).symm
    exact pairs a _ eq
  exact funext fun i ↦ sub_eq_zero.mpr ((same i.val.1).trans (same i.val.2).symm)

end EdgeTests

theorem eitherSpans : EitherSpans := by
  intro n S
  by_cases h : ∀ x ∈ gradient n, (∀ i ∈ S, x i = 0) → x = 0
  · exact .inl (EdgeTests.spans S h)
  push Not at h
  obtain ⟨_,⟨x,rfl⟩,zero,nz⟩ := h
  right
  apply EdgeTests.spans
  rintro _ ⟨y,rfl⟩ off
  apply EdgeTests.constant_of_disjoint nz
  intro i
  by_cases hi : i ∈ S
  · exact .inl (zero i hi)
  exact .inr (off i hi)

end GroupOptimization.GeneralDeltaIP.Clique
