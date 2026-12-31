import GeneralDeltaChallenges.Mark
import GeneralDeltaIP.WingBoundary.Results
import GeneralDeltaIP.WingPairs.Results
import GeneralDeltaIP.BlockAssign.Results
import GeneralDeltaIP.Port.Reading

/-! # Internal representatives for designated wings

Clearing the private entries leaves a rank-two projection. Two basis
coordinates and an internal representative of their sum give a triangle.
Every original label on this shore then reads zero or a triangle entry.
-/

namespace GroupOptimization.GeneralDeltaIP.Mark

open Binary Block Wing Module
open scoped Classical

namespace Representatives

theorem formulas {ι : Type} [Fintype ι] {B : Submodule (ZMod 2) (ι → ZMod 2)}
    {D : Set ι} {e : Fin 3 → ι} (h : ReadsAll B D e) (i : ι) (hi : i ∈ D) :
    (∀ x ∈ B, x i = 0) ∨ ∃ j, ∀ x ∈ B, x i = x (e j) :=
  Port.reads_triangle h.2.1 (LinearMap.proj i) (fun x hx hz ↦ h.2.2 x hx hz i hi)

variable {ι : Type} [Fintype ι] {B : Submodule (ZMod 2) (ι → ZMod 2)} {D : Set ι}

theorem pair (rank : finrank (ZMod 2) (project B D) = 2) :
    ∃ i ∈ D, ∃ j ∈ D,
      (∀ a b : ZMod 2, ∃ x ∈ B, x i = a ∧ x j = b) ∧
      ∀ x ∈ B, x i = 0 → x j = 0 → ∀ k ∈ D, x k = 0 := by
  obtain ⟨J,_,basis⟩ := choose_eq (project B D) Set.univ
  have size := basis.card
  have sub : project B D ≤ LinearMap.ker (restrictCoords (ZMod 2) (Set.univ : Set D)ᶜ) :=
    fun _ _ ↦ LinearMap.mem_ker.mpr (funext fun i ↦ (i.property (Set.mem_univ _)).elim)
  rw [Set.univ_inter,finrank_sectionSpace_eq_finrank_inf_ker,inf_eq_left.mpr sub,
    rank,Nat.card_coe_set_eq] at size
  obtain ⟨i,j,ne,rfl⟩ := Set.ncard_eq_two.mp size
  refine ⟨i,i.property,j,j.property,?_,?_⟩
  · intro a b
    obtain ⟨y,hy,_,val⟩ := (basis (fun t ↦ if t = i then a else b)).exists
    obtain ⟨x,hx,rfl⟩ := mem_project.mp hy
    refine ⟨x,hx,?_,?_⟩
    · simpa using val i (by simp)
    simpa [ne.symm] using val j (by simp)
  intro x hx xi xj k hk
  have zero : restrictCoords (ZMod 2) D x = 0 := by
    refine (basis 0).unique
      ⟨mem_project.mpr ⟨x,hx,rfl⟩,Set.subset_univ _,?_⟩
      ⟨Submodule.zero_mem _,Set.subset_univ _,fun _ _ ↦ rfl⟩
    rintro t ⟨_,ht⟩
    rcases (show t = i ∨ t = j from ht) with rfl | rfl
    · exact xi
    exact xj
  exact congrFun zero ⟨k,hk⟩

theorem internal (rank : finrank (ZMod 2) (project B D) = 2)
    (supplies : Shows B D D) : ∃ e, ReadsAll B D e := by
  obtain ⟨i,hi,j,hj,attain,read⟩ := pair rank
  obtain ⟨x,hx,xi,xj⟩ := attain 1 0
  obtain ⟨y,hy,yi,yj⟩ := attain 0 1
  have diff : x i ≠ x j := by simp [xi,xj]
  obtain ⟨k,hk,sum⟩ := supplies.sums i hi j hj ⟨x,hx,diff⟩
  have ij : i ≠ j := fun eq ↦ diff (congrArg x eq)
  have ik : i ≠ k := fun eq ↦ by simpa [sum y hy,yi,yj] using congrArg y eq
  have jk : j ≠ k := fun eq ↦ by simpa [sum x hx,xi,xj] using congrArg x eq
  refine ⟨![i,j,k],?_,⟨?_,?_⟩,fun w hw zero ↦ read w hw (zero 0) (zero 1)⟩
  · intro a
    fin_cases a <;> assumption
  · intro a b
    fin_cases a <;> fin_cases b <;> simp [ij,ik,jk,ij.symm,ik.symm,jk.symm]
  intro a b c
  change (∃ w ∈ B, w i = a ∧ w j = b ∧ w k = c) ↔ c = a + b
  constructor
  · rintro ⟨w,hw,rfl,rfl,rfl⟩
    exact sum w hw
  rintro rfl
  obtain ⟨w,hw,wi,wj⟩ := attain a b
  exact ⟨w,hw,wi,wj,by rw [sum w hw,wi,wj]⟩

end Representatives

theorem represent : Represent := by
  intro ι C _ _ B P p I M hc sys bad
  have each (c : ↥M) : ∃ e, ReadsAll (center B I) (fiber p c.val) e :=
    Representatives.internal ((sys.pins.fiber_rank c.val).trans (bad _ c.property).1)
      (suppliers B P p I hc sys c.val (bad _ c.property))
  choose e he using each
  refine ⟨e,?_,he⟩
  intro c _ d _ ne i j eq
  have left : p (e c i) = c.val := (he c).1 i
  have right : p (e d j) = d.val := (he d).1 j
  exact ne (Subtype.ext (left.symm.trans ((congrArg p eq).trans right)))

end GroupOptimization.GeneralDeltaIP.Mark
