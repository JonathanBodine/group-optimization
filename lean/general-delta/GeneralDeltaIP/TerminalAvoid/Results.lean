import GeneralDeltaChallenges.TerminalBlock
import GeneralDeltaIP.TerminalTriangle.Results
import GeneralDeltaIP.GroupLiteral.Basic

/-! # Traces along an added line and internal edges on a four-point support -/

namespace GroupOptimization.GeneralDeltaIP.Terminal

open Function Clique Relations
open scoped Classical

/-- Replace the selected point by the columns realizing its line inside the interface. -/
theorem traceLine : TraceLine := by
  rintro K _ _ _ M _ S A Q H t x tr sub small pub ⟨D,hd,line⟩ R hr
  by_cases hx : x ∈ R
  · let U := R ∩ A
    have split : R = U ∪ {x} := by
      refine Set.Subset.antisymm ?_ (Set.union_subset Set.inter_subset_left
        (Set.singleton_subset_iff.mpr hx))
      intro y hy
      exact (hr hy).elim (fun eq ↦ .inr eq) (fun ha ↦ .inl ⟨hy,ha⟩)
    have inside : lin U ≤ H := (Submodule.span_mono Set.inter_subset_right).trans small
    have same : lin R ⊓ Q = lin (U ∪ D) ⊓ Q := by
      rw [split,lin,Submodule.span_union,lin,Submodule.span_union]
      exact (congrArg (fun W ↦ (lin U ⊔ W) ⊓ Q) line.symm).trans
        (RimTrace.trim inside pub).symm
    rw [same]
    exact tr _ (Set.union_subset (Set.inter_subset_right.trans sub) hd)
  exact tr R fun y hy ↦ sub ((hr hy).resolve_left (fun eq ↦ hx (eq ▸ hy)))

/-- A nonzero internal edge inside a four-point support would cancel two bits
without changing the collapsed word. -/
theorem avoidFour : AvoidFour := by
  intro K _ _ _ M V _ _ S Q t h sk x _ four g inner y hy nz sub
  have two : (support (h y)).ncard = 2 := by
    obtain ⟨a,b,eq⟩ := (sk.edges y hy.1).resolve_left nz
    have ne : a ≠ b := fun he ↦ nz (eq.trans (he ▸ self_pair b))
    exact Set.ncard_eq_two.mpr ⟨a,b,ne,by rw [eq,support_pair ne]⟩
  have rem : support (h x + h y) ⊆ support (h x) \ support (h y) := by
    intro i hi
    change h x i + h y i ≠ 0 at hi
    have off : i ∉ support (h y) := fun hit ↦ hi (sum_zero.mpr
      ((nz_one (sub hit)).trans (nz_one hit).symm))
    have zero : h y i = 0 := not_ne_iff.mp off
    exact ⟨fun bad ↦ hi (sum_zero.mpr (bad.trans zero.symm)),off⟩
  have bound := (collapse_wt g (h x + h y)).trans (Set.ncard_le_ncard rem)
  rw [map_add,hy.2,add_zero] at bound
  have count := Set.ncard_inter_add_ncard_sdiff_eq_ncard (support (h x)) (support (h y))
  rw [Set.inter_eq_self_of_subset_right sub,two] at count
  unfold wt at four
  have low := inner.2.trans bound
  omega

end GroupOptimization.GeneralDeltaIP.Terminal
