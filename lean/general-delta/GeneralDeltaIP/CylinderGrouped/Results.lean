import GeneralDeltaChallenges.Cylinder
import GeneralDeltaIP.ExteriorPin.Basic

/-! # Contracting the same arcs on all rings of a cylinder -/

namespace GroupOptimization.GeneralDeltaIP.Cylinder

open Relations PairRepair Exterior

theorem grouped : Grouped := by
  intro d m h u q spec
  constructor
  · intro x
    exact ⟨(x.1,u x.2),rfl,(spec.1 x.2).1⟩
  · rintro i j v ⟨hi,qi⟩ ⟨hj,qj⟩
    exact Prod.ext (hi.symm.trans hj) (qi.symm.trans qj)
  · intro x w along
    let z : Bits (Fin (d+1)) := fun i ↦ if q i = x.2 then w (x.1,i) else 0
    have zero (i) (hi : i ∉ Set.range u) : cyclic d z i = 0 := by
      have same : z i = z (after d i) := by
        have eq := spec.2 i hi
        by_cases hit : q i = x.2
        · have next := eq.symm.trans hit
          simp only [z,hit,next,ite_true]
          exact along (x.1,i) ⟨rfl,hit⟩ (x.1,after d i) ⟨rfl,next⟩
            ⟨.inl (x.1,i),trivial,Or.inl ⟨rfl,rfl⟩⟩
        simp only [z,← eq,ite_eq_right hit]
      change z i + z (after d i) = 0
      rw [same]
      exact (by decide : ∀ a : ZMod 2, a + a = 0) _
    obtain ⟨y,hy⟩ := Exterior.integrate u q spec z zero
    have value (v) (hv : v ∈ fiber q x) : w v = y x.2 := by
      obtain ⟨r,i⟩ := v
      change r = x.1 ∧ q i = x.2 at hv
      have eq : y (q i) = z i := congrFun hy i
      rw [hv.1]
      simpa only [z,hv.2,ite_true] using eq.symm
    exact fun v hv v' hv' ↦ (value v hv).trans (value v' hv').symm
  · rintro (⟨r,i⟩|⟨r,i⟩)
    · exact ⟨(r,u i),⟨rfl,(spec.1 i).1⟩,(r,after d (u i)),⟨rfl,(spec.1 i).2⟩,
        .inl (r,u i),trivial,Or.inl ⟨rfl,rfl⟩⟩
    · exact ⟨(r.castSucc,u i),⟨rfl,(spec.1 i).1⟩,(r.succ,u i),⟨rfl,(spec.1 i).1⟩,
        .inr (r,u i),trivial,Or.inl ⟨rfl,rfl⟩⟩

end GroupOptimization.GeneralDeltaIP.Cylinder
