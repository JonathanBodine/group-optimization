import GeneralDeltaIP.Paper3.PhysicalData

/-! # Extending the two-colouring from the checkerboard -/

noncomputable section

set_option autoImplicit false

namespace GroupOptimization.GeneralDeltaIP.Paper.S3.Subwall.Program

open Matrix GroupSFM GroupSFM.Machine GroupConstrainedIP
open WallGraph Grid Interior Replication Relations Function Diamond
open scoped Classical

namespace Paint

variable {n : ℕ} {x y s t : Fin (2*n+1)}

/-- Test the rotated indices using additions. -/
def coord (x y s t : Fin (2*n+1)) : Prop :=
  x.val + y.val = s.val + s.val ∧ 2*n + x.val = t.val + t.val + y.val

theorem coord_iff :
    coord x y s t ↔ (x.val+y.val)%2 = 0 ∧ site n x.val y.val = (s,t) := by
  simp only [coord,site,place,Prod.mk.injEq,Fin.ext_iff]
  omega

def lift (u : Bits (Place n)) : Bits (Vertex (2*n)) :=
  fun v ↦ if ∃ x y, coord x y v.1 v.2 ∧ u (x,y) ≠ 0 then 1 else 0

theorem value (u : Bits (Place n)) (z : Place n)
    (even : (z.1.val + z.2.val)%2 = 0) : lift u (point z) = u z := by
  have test : (∃ x y, coord x y (point z).1 (point z).2 ∧ u (x,y) ≠ 0) ↔ u z ≠ 0 := by
    constructor
    · rintro ⟨x,y,h,ok⟩
      obtain ⟨h',eq⟩ := coord_iff.mp h
      obtain ⟨e,f⟩ := site_separate (Nat.le_of_lt_succ x.isLt) (Nat.le_of_lt_succ y.isLt)
        h' (Nat.le_of_lt_succ z.1.isLt) (Nat.le_of_lt_succ z.2.isLt) even eq
      rwa [show (x,y) = z from Prod.ext (Fin.ext e) (Fin.ext f)] at ok
    intro ok
    exact ⟨z.1,z.2,coord_iff.mpr ⟨even,rfl⟩,ok⟩
  unfold lift
  simp only [test]
  exact (show ∀ u : ZMod 2, (if u ≠ 0 then 1 else 0) = u by decide) _

end Paint

end GroupOptimization.GeneralDeltaIP.Paper.S3.Subwall.Program
