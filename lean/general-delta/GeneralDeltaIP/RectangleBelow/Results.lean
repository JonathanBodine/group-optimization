import GeneralDeltaChallenges.RectangleBelow
import GeneralDeltaIP.CarvePage.Results
import GeneralDeltaIP.CarveAttach.Results

/-! # Containment and separation of rectangular windows -/

namespace GroupOptimization.GeneralDeltaIP.Rectangle

open Carve Rooms

private theorem in_area {V : Type} {P : ℕ → ℕ → Set V} {k x y u v : ℕ}
    (fits : Fits k x y u v) : rect P x y u v ⊆ area P k := by
  obtain ⟨_,_,_,_,uk,vk⟩ := fits
  rintro z ⟨i,j,_,iu,_,jv,h⟩
  exact ⟨i,j,Nat.zero_le _,iu.trans uk.le,Nat.zero_le _,jv.trans vk.le,h⟩

theorem below : Below := by
  intro E V F m k a b H p c d q Z P x y u v w j r s R A T B _ first second nest
  obtain ⟨_,z₁,_,_,rfl,page₁⟩ := first.page
  obtain ⟨_,z₂,_,_,rfl,page₂⟩ := second.page
  have sub : rect P w j r s ⊆ middle P x y u v := by
    unfold beneath at nest
    rintro z ⟨i,t,wi,ir,jt,ts,h⟩
    exact ⟨i,t,by omega,by omega,by omega,by omega,h⟩
  have inside : Set.range z₂ ⊆ A := fun _ h ↦ first.inner (sub (second.body h).1)
  have off : Disjoint (Set.range z₁) B := by
    apply Set.disjoint_left.mpr
    intro z hz hb
    obtain ⟨inRect,out⟩ := first.body hz
    exact Set.disjoint_left.mp second.aside
      ⟨in_area first.fits inRect,fun h ↦ out (sub h)⟩ (Or.inl hb)
  rw [Set.union_comm]
  exact (Carve.nested page₁ page₂ second.tied inside off).1

theorem apart_ok : Apart := by
  intro E V F m k a b H p c d q Z P x y u v w j r s R A T B layout first second sep
  obtain ⟨_,z₁,_,_,rfl,page₁⟩ := first.page
  obtain ⟨_,z₂,_,_,rfl,_⟩ := second.page
  have dis : Disjoint (rect P x y u v) (rect P w j r s) := by
    apply Set.disjoint_left.mpr
    rintro z ⟨i,t,xi,iu,yt,tv,h⟩ ⟨i',t',wi,ir,jt,ts,h'⟩
    obtain ⟨_,_,_,_,uk,vk⟩ := first.fits
    obtain ⟨_,_,_,_,rk,sk⟩ := second.fits
    obtain ⟨ei,et⟩ := layout.apart i t i' t' (iu.trans uk.le) (tv.trans vk.le)
      (ir.trans rk.le) (ts.trans sk.le) z h h'
    unfold apart at sep
    omega
  have away : Disjoint (Set.range z₁) (B ∪ Set.range z₂) := by
    apply Set.disjoint_left.mpr
    intro z hz
    have old := (first.body hz).1
    exact Set.disjoint_left.mp second.aside ⟨in_area first.fits old,Set.disjoint_left.mp dis old⟩
  apply Set.disjoint_left.mpr
  rintro z (ha|hr) hz
  · obtain ⟨_,_,retain,_⟩ := Carve.attach page₁.row page₁.col page₁.reg
    have sub := retain _ second.tied away.symm ⟨z,hz,ha⟩
    have base : z₂ 0 ∈ rect P w j r s := (second.body (Set.mem_range_self 0)).1
    exact Set.disjoint_left.mp first.aside
      ⟨in_area second.fits base,Set.disjoint_left.mp dis.symm base⟩
      (Or.inl (sub (Or.inr (Set.mem_range_self 0))))
  exact Set.disjoint_left.mp away hr hz

end GroupOptimization.GeneralDeltaIP.Rectangle
