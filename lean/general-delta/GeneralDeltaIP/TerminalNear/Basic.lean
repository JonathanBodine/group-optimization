import GeneralDeltaChallenges.TerminalAmbient
import GeneralDeltaIP.TerminalStar.Results

/-! # The span transverse to a public hyperplane -/

namespace GroupOptimization.GeneralDeltaIP.Terminal.Near

open Relations Function Module
open scoped Classical

variable {K : Type} [AddCommGroup K] [Module (ZMod 2) K] {M : Type}
    {S : Set K} {Q : Submodule (ZMod 2) K} {t : K →ₗ[ZMod 2] Bits M}

theorem member {x : K} (hx : x ∈ S) : x ∈ whole S Q :=
  (show lin S ≤ whole S Q from le_sup_right) (Submodule.subset_span hx)

theorem complement (S : Set K) (Q : Submodule (ZMod 2) K) :
    whole (S \ (S \ (Q : Set K))) Q = Q := by
  apply sup_eq_left.mpr
  apply Submodule.span_le.mpr
  exact fun x hx ↦ by_contra fun n ↦ hx.2 ⟨hx.1,n⟩

/-- A single bit distinguishes the public subspace from the other coset. -/
theorem functional [Fintype K] {a : K} (ha : a ∈ S) (out : a ∉ Q)
    (dim : finrank (ZMod 2) (whole S Q) ≤ finrank (ZMod 2) Q + 1) :
    ∃ χ : K →ₗ[ZMod 2] ZMod 2, ∀ x ∈ whole S Q, χ x = 0 ↔ x ∈ Q := by
  obtain ⟨χ,nz,ker⟩ := Submodule.exists_le_ker_of_notMem out
  refine ⟨χ,fun x hx ↦ ⟨fun zero ↦ ?_,fun h ↦ LinearMap.mem_ker.mp (ker h)⟩⟩
  by_contra nx
  have le : Q ⊔ lin {x} ≤ whole S Q :=
    sup_le le_sup_left (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hx))
  have eq := Submodule.eq_of_le_of_finrank_le le
    (dim.trans_eq (Submodule.finrank_sup_span_singleton nx).symm)
  have incl : whole S Q ≤ LinearMap.ker χ := by
    rw [← eq]
    exact sup_le ker (Submodule.span_le.mpr
      (Set.singleton_subset_iff.mpr (LinearMap.mem_ker.mpr zero)))
  exact nz (LinearMap.mem_ker.mp (incl (member ha)))

/-- The boundary of the nonpublic columns injects into their translated span. -/
theorem rank [Fintype M] (pub : Public Q t) (str : Strong S Q) {a : K}
    (ha : a ∈ S) (out : a ∉ Q) (r : K →ₗ[ZMod 2] Bits M) (agree : ∀ x ∈ Q, r x = t x) :
    3 ≤ finrank (ZMod 2) (lin (r '' (S \ (Q : Set K)))) := by
  let X := S \ (Q : Set K)
  have low : 3 ≤ finrank (ZMod 2) ↥(lin X ⊓ Q) := by
    have eq : whole (S \ X) Q = Q := complement ..
    have bound := str X Set.sdiff_subset (by
      rw [eq]
      exact fun h ↦ out (h.symm ▸ (show a ∈ whole S Q from member ha)))
    rwa [boundary,eq] at bound
  let B := lin X ⊓ Q
  have inj : Injective (r.domRestrict B) := by
    intro x y he
    apply Subtype.ext
    apply pub.inj x.property.2 y.property.2
    rw [← agree _ x.property.2,← agree _ y.property.2]
    exact he
  have dim := LinearMap.finrank_range_of_inj inj
  rw [LinearMap.range_domRestrict] at dim
  have le : B.map r ≤ (lin X).map r := Submodule.map_mono inf_le_left
  rw [lin,Submodule.map_span] at le
  exact (low.trans_eq dim.symm).trans (Submodule.finrank_mono le)

end GroupOptimization.GeneralDeltaIP.Terminal.Near
