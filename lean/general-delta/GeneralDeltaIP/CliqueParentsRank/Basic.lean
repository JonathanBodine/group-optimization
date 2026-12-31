import GeneralDeltaChallenges.CliqueParentsRank
import GeneralDeltaIP.CliqueFoldFocus.Connections
import GeneralDeltaIP.GroupLaws.Bump

/-! # Reading an endpoint in the cell of a specified label -/

namespace GroupOptimization.GeneralDeltaIP.Clique

open Relations Function Binary Block
open scoped Classical

theorem pastingIndependent : PastingIndependent := by
  intro E X H t I split J T u hu
  obtain ⟨x,hx,z,hz,rfl⟩ := Submodule.mem_sup.mp hu
  let S := combined t I ⁻¹' T
  have same : S.indicator x = if none ∈ T then x else 0 := by
    funext e
    by_cases he : t e ∈ I
    · by_cases h : none ∈ T <;> simp [Set.indicator,S,combined,he,h]
    have zero := (Wing.mem_center_iff.mp hx).2 e (show e ∈ Jᶜ from he)
    by_cases h : none ∈ T <;> simp [Set.indicator,zero,h]
  have left : S.indicator x ∈ center H Jᶜ := by
    rw [same]
    split_ifs
    · exact hx
    · exact Submodule.zero_mem _
  have right : S.indicator z ∈ center X J := by
    refine Wing.mem_center_iff.mpr ⟨split {i | (if i ∈ I then none else some i) ∈ T} z hz.1,?_⟩
    intro e he
    simp [Set.indicator,(Wing.mem_center_iff.mp hz).2 e he]
  exact Submodule.mem_sup.mpr ⟨_,left,_,right,(Set.indicator_add S x z).symm⟩

variable {E M : Type} [Fintype E] [Fintype M] {n k : ℕ} {U X : Space E} {t : E → E}
    {f : Bits E →ₗ[ZMod 2] Bits M} {g : Bits E →ₗ[ZMod 2] Bits (Fin k)}
    {R Y : Set M} {P : Set E} {q : Edge n → E} {p : M → M} {r : Fin n → M}
    {L : Fin n → Set (M ⊕ E)}

/-- Restricting the witness to the label's cell discards only pins,
so the first endpoint still has a nonzero reading after collapse. -/
theorem Folded.first_contact (folded : Folded U X t f g R Y P q p r L) (e : Edge n) :
    ∃ v ∈ sees X t f R (t (q e)), Sum.inl v ∈ L e.val.1 := by
  obtain ⟨x,hx,supp,eq⟩ := folded.labels.pair e
  let D := t ⁻¹' {t (q e)}
  let y := D.indicator x
  have hy : y ∈ X := folded.visible.pieces.1 {t (q e)} x hx
  have sub : support (x-y) ⊆ P := by
    intro j hj
    have out : j ∉ D := fun h ↦ hj (sub_eq_zero.mpr (Set.indicator_of_mem h x).symm)
    have nz : x j ≠ 0 := fun h ↦ hj (sub_eq_zero.mpr (h.trans (Set.indicator_of_notMem out x).symm))
    exact (supp nz).resolve_left (fun h ↦ out (h.symm ▸ (show q e ∈ D from rfl)))
  have pins := folded.labels.pins _ (X.sub_mem hx hy) sub
  rw [map_sub,map_sub,sub_eq_zero] at pins
  have hit : collapse p (f y) (p (r e.val.1)) ≠ 0 := by
    rw [← pins,eq,collapse_pair]
    exact mem_pair.mpr (.inl ⟨rfl,folded.labels.distinct.ne e.property.ne⟩)
  rw [collapse_apply] at hit
  obtain ⟨v,hv,nz⟩ := Finset.exists_ne_zero_of_sum_ne_zero hit
  have pv : p v = p (r e.val.1) := Set.mem_toFinset.mp hv
  have vr := (folded.visible.live y hy nz).resolve_right (folded.away _ _ pv)
  obtain ⟨j,hj,bd⟩ := folded.visible.pieces.1.boundary_witness hy nz
  have inside : j ∈ D := by
    by_contra out
    exact hj (Set.indicator_of_notMem out x)
  rw [show t j = t (q e) from inside] at bd
  exact ⟨v,⟨bd,vr⟩,(folded.ordinary _ _).mpr ⟨vr,pv⟩⟩

end GroupOptimization.GeneralDeltaIP.Clique
