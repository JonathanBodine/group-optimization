import GeneralDeltaIP.FocusLocalize.Basic

/-! # A consistency test on the local readings gives a cell model -/

namespace GroupOptimization.GeneralDeltaIP.Focus

open Binary Relations Function Block
open scoped Classical

namespace Local

variable {E M C B : Type} {U A : Space E} {Z : Space M} {p : E → C} {q : C → Set M}
    {f : Bits E →ₗ[ZMod 2] Bits M} {r : Bits E →ₗ[ZMod 2] (C → Bits M)}
    {g : (C → Bits M) →ₗ[ZMod 2] Bits B}

theorem parity [Fintype B] [Fintype C] (contact : Contact Z g) (x : C → Bits M)
    (mem : ∀ c, x c ∈ Z) : ∑ j, g x j = 0 := by
  have parts : (∑ c, isolate c (x c)) = x := by
    funext i
    rw [Finset.sum_apply]
    simp [isolate]
  rw [← parts,map_sum]
  simp only [Finset.sum_apply]
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro c _
  obtain ⟨_,_,ok⟩ := contact c
  exact (ok _ (mem c)).2

theorem single (view : View U Z p q f) (lift : Lifts A U p f r) (use : Use q g)
    {x : Bits E} (hx : x ∈ A) {c : C} (sub : support x ⊆ fiber p c) :
    g (r x) = g (isolate c (r x c)) := by
  apply use
  intro d
  by_cases eq : d = c
  · subst d
    rw [isolate,ite_eq_left rfl]
    exact fun _ _ ↦ rfl
  rw [isolate,ite_eq_right eq]
  obtain ⟨y,hy,same,read⟩ := lift x hx d
  rw [read]
  refine view.off hy d ?_
  intro i hi
  rw [same hi]
  exact by_contra fun nz ↦ eq ((show p i = d from hi).symm.trans (sub nz))

end Local

theorem modelOfTest : ModelOfTest := by
  intro E M C _ _ _ U Z p q f view B _ g use accept contact
  obtain ⟨A,r,le,ind,lift⟩ := localize _ _ _ _ _ view
  have mem (x) (hx : x ∈ A) (c) : r x c ∈ Z := by
    obtain ⟨y,hy,_,eq⟩ := lift x hx c
    rw [eq]
    exact view.maps hy
  refine ⟨B,inferInstance,A,g.comp r,le_antisymm ?_ ?_,ind,?_,?_⟩
  · intro x hx
    refine ⟨le hx,LinearMap.mem_ker.mpr ((accept _ (mem x (le hx))).mpr
      ⟨_,view.maps hx,?_⟩)⟩
    intro c
    obtain ⟨y,hy,same,eq⟩ := lift x (le hx) c
    rw [eq]
    exact view.same hy hx same
  · rintro x ⟨hx,hz⟩
    obtain ⟨z,ok,agree⟩ := (accept _ (mem x hx)).mp (LinearMap.mem_ker.mp hz)
    exact Local.recover view lift hx ok agree
  · exact fun x hx ↦ Local.parity contact _ (mem x hx)
  intro c
  obtain ⟨W,small,ok⟩ := contact c
  refine ⟨W,small,?_⟩
  intro x hx sub
  rw [LinearMap.comp_apply,Local.single view lift use hx (c := c) sub]
  exact (ok _ (mem x hx c)).1

end GroupOptimization.GeneralDeltaIP.Focus
