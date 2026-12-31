import GeneralDeltaChallenges.RepairDisplay
import GeneralDeltaIP.Binary.Metric

/-! # Graphs of linear maps and rank-controlled corrections -/

namespace GroupOptimization.GeneralDeltaIP.PairRepair

open Binary Relations Module

theorem displaySpec : DisplaySpec := by
  intro E M U f T
  have mem (x) : x ∈ T ↔ phys E M x ∈ U ∧ marks E M x = f (phys E M x) := by
    simp only [T, display, Submodule.mem_inf, Submodule.mem_comap, LinearMap.mem_ker,
      LinearMap.sub_apply, LinearMap.comp_apply, sub_eq_zero]
  have lift (x) (hx : x ∈ U) : Sum.elim x (f x) ∈ T := (mem _).mpr ⟨hx, rfl⟩
  refine ⟨?_, ?_, ?_, mem⟩
  · intro x hx y hy eq
    have same := ((mem _).mp hx).2.trans ((congrArg f eq).trans ((mem _).mp hy).2.symm)
    funext i
    cases i with
    | inl i => exact congrFun eq i
    | inr i => exact congrFun same i
  · apply le_antisymm
    · rintro _ ⟨x, hx, rfl⟩
      exact ((mem x).mp hx).1
    exact fun x hx ↦ ⟨_, lift x hx, rfl⟩
  apply le_antisymm
  · rintro _ ⟨x, ⟨hx, zero⟩, rfl⟩
    obtain ⟨hu, eq⟩ := (mem x).mp hx
    exact ⟨hu, LinearMap.mem_ker.mpr (eq.symm.trans (LinearMap.mem_ker.mp zero))⟩
  rintro x ⟨hx, zero⟩
  exact ⟨_, ⟨lift x hx, LinearMap.mem_ker.mpr (LinearMap.mem_ker.mp zero)⟩, rfl⟩

theorem mapCorrection : MapCorrection := by
  intro E M _ _ U f R Q k cost sub faithful
  let r := (phys E M).comp Q.subtype
  obtain ⟨lift, inv⟩ := r.rangeRestrict.exists_rightInverse_of_surjective r.range_rangeRestrict
  obtain ⟨q, agree⟩ := lift.exists_extend
  let b := Q.subtype.comp q
  have recover (x) (hx : x ∈ Q) : b (phys E M x) = x := by
    let v : Q := ⟨x,hx⟩
    apply faithful (q (r v)).property hx
    change r (q (r v)) = r v
    have eq : q (r v) = lift (r.rangeRestrict v) := DFunLike.congr_fun agree (r.rangeRestrict v)
    rw [eq]
    exact congrArg Subtype.val (DFunLike.congr_fun inv (r.rangeRestrict v))
  let err := f.comp (phys E M) - marks E M
  let g := f - err.comp b
  have matchQ (x) (hx : x ∈ Q) : g (phys E M x) = marks E M x := by
    simp only [g, LinearMap.sub_apply, LinearMap.comp_apply, recover x hx, err, sub_sub_cancel]
  refine ⟨g, ?_, ?_⟩
  · obtain ⟨inj, _, _, mem⟩ := displaySpec (domain Q) g
    have incl : Q ≤ display (domain Q) g :=
      fun x hx ↦ (mem x).mpr ⟨⟨x, hx, rfl⟩, (matchQ x hx).symm⟩
    refine le_antisymm incl ?_
    intro x hx
    obtain ⟨y, hy, eq⟩ := ((mem x).mp hx).1
    exact inj (incl hy) hx eq ▸ hy
  have image : LinearMap.range (f - g) ≤ R.map err := by
    unfold g
    rw [sub_sub_cancel]
    rintro _ ⟨x, rfl⟩
    exact ⟨b x, sub (q x).property, rfl⟩
  have common : display U f ⊓ R ≤ R ⊓ LinearMap.ker err := by
    rintro x ⟨hx, hr⟩
    have eq := (((displaySpec U f).2.2.2 x).mp hx).2
    exact ⟨hr, LinearMap.mem_ker.mpr (sub_eq_zero.mpr eq.symm)⟩
  apply (Submodule.finrank_mono image).trans
  have bound := ((distance_le_iff _ _).mp cost).2
  have rank := finrank_map_add_finrank_inf_ker R err
  have le := Submodule.finrank_mono common
  omega

end GroupOptimization.GeneralDeltaIP.PairRepair
