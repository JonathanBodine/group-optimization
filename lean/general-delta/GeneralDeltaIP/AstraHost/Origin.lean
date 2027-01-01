import GeneralDeltaIP.AstraHost.Export

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Astra.Host

open Matrix Module GroupSFM GroupSFM.Machine GroupConstrainedIP
open Polyhedra IP GroupConstrainedIP.Certificates TrimodularIP.Margin TrimodularIP.Program
open scoped Classical

/-! # Relation on the original columns -/

namespace Stage

variable (S : Stage)

theorem origin (x y : Fin S.C.d → ℚ) (z : overQ S.D.Q *ᵥ y = 0) :
    overQ S.D.Q *ᵥ x = 0 ∧ overQ S.D.R *ᵥ x = overQ S.D.R *ᵥ y ↔ x = y := by
  have iden : overQ S.D.K * overQ S.D.Q + overQ S.D.L * overQ S.D.R = 1 := by
    rw [← mapZ,← mapZ]
    have h (A B : Mat ℤ S.C.d S.C.d) : overQ A + overQ B = overQ (A+B) := by
      ext i j
      simp [overQ]
    rw [h,S.shore.total]
    simp [overQ]
  have repr (v : Fin S.C.d → ℚ) :
      overQ S.D.K *ᵥ overQ S.D.Q *ᵥ v + overQ S.D.L *ᵥ overQ S.D.R *ᵥ v = v := by
    rw [mulVec_mulVec,mulVec_mulVec,← add_mulVec,iden,one_mulVec]
  constructor
  · rintro ⟨h,g⟩
    exact (repr x).symm.trans (by rw [h,g,← z,repr])
  · rintro rfl
    exact ⟨z,rfl⟩

theorem transfer (x ξ) :
    S.next.rel (pad S.Yᶜ.card x) ξ ↔ S.C.rel x ξ := by
  have z : overQ S.D.Q *ᵥ overQ S.C.W *ᵥ ξ = 0 := by
    rw [mulVec_mulVec,← mapZ,S.no_anchor]
    simp [overQ]
  change overQ S.M *ᵥ pad _ x = 0 ∧ overQ S.P *ᵥ pad _ x = overQ S.W *ᵥ ξ ↔ _
  rw [M,P,W,grid,mapR,mapC,mapC,mapZ S.D.Q,mapZ S.D.Q,mapZ S.D.R,mapC,mapZ S.D.R,rjoin_vec,
    cjoin_pad,cjoin_pad,← mulVec_mulVec,← mulVec_mulVec,cjoin_pad,← mulVec_mulVec,
    append_zero,and_assoc,S.origin _ _ z]
  rfl

theorem sizes :
    S.shore.b = S.C.d - rk (overQ S.C.H) S.Yᶜ + S.k ∧
    S.shore.b < S.C.d ∧ S.shore.b + (S.C.p + S.shore.a) = S.C.d + S.C.p := by
  have f : S.shore.a + S.shore.b = S.C.d := S.shore.full
  have xs : S.shore.a + S.k = rk (overQ S.C.H) S.Yᶜ := S.shore.xsize
  have ys : S.shore.b = rk (overQ S.C.H) S.Y := S.shore.ysize
  have x := S.cut.2.1
  have y := S.cut.1
  omega

theorem good_next : S.good S.D S.next := by
  refine ⟨S.shore.valid,S.valid_next,S.valid_next.ternary,S.sizes.1,S.sizes.2.1,
    S.sizes.2.2,le_rfl,S.shrink,⟨rfl,rfl,S.present,fun j ↦ S.represent (as_col j)⟩,rfl,?_⟩
  exact fun x ξ _ ↦ S.transfer x ξ

end Stage

end GroupOptimization.GeneralDeltaIP.Astra.Host
