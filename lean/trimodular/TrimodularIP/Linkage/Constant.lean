import TrimodularIP.Linkage.Span

/-! # Constancy of the triple sum on the lifts of a marked positive site -/

set_option autoImplicit false
noncomputable section

namespace GroupOptimization.TrimodularIP.Linkage

open Circuits Representatives Sites Sites.Projection Matrix Finset Function
open scoped Classical

variable {ι κ τ : Type} [Fintype ι] {n : ℕ} {D : Matrix ι (Fin n) ℤ}
  {F : Matrix κ (Fin n) ℝ} {γ r : Fin n → ℤ} {I J S T : Finset ι}
  {x y z d : Fin n → ℝ} {i j a b : ι} {P c : Form n}

variable {k l m : κ} {v e : Fin n → ℝ}


theorem Turn.recession (hd : Turn D I (realVec r) d) (h : LocalData D F γ I)
    (hi : i ∈ I) (hr : IsLift D I i r) (hu : Universal D I (centered F k) i)
    (hn : centered F k d < 0) : d ∈ fiber D I ∅ := by
  have hx : realVec r ∈ Lifts D I i := ⟨_,hr,rfl⟩
  have hh := hu r hr
  have hinc := hd.incident h hi hx (fun _ he ↦ he)
  obtain ⟨j,_,hj⟩ := hd.active
  have hp := hinc.step hj
  have hm : Moves D (realVec r) d d := fun i hi ↦ ⟨hd.tangent _ hi,id⟩
  have hne : ¬ Pivot D (realVec r + d) i := by
    intro hnext
    have hc := universal_apply hu (hnext.lift h hi
      (hm.next h.rows hr.1 (lift_mem h hr) hd.kernel (hp.bound h.rows)))
    rw [map_add] at hc
    linarith
  have hav := incident_avoid h hr.1 hinc hp hd.kernel hh hn hne
  refine ⟨fun l ↦ ?_,fun l hl ↦ by rw [mem_kernel.mp hd.kernel _ hl];simp [bit]⟩
  by_cases he : position D l (realVec r) = 0
  · exact hd.tangent l he
  exact (hav l he).ge

theorem universal_cost (h : LocalData D F γ I) (ho : Obstruction D F I P)
    (hi : i ∈ I) (ha : Lower D I P i 1) (hp : P = triple F k l m)
    (hu : Universal D I (centered F k) i) (hr : IsLift D I i r) :
    P (realVec r) = 1 := by
  have hx : realVec r ∈ Lifts D I i := ⟨_,hr,rfl⟩
  have hh := hu _ hr
  have hlow := ha _ (lift_mem h hr)
  by_contra hne
  have he : centered F l (realVec r) = 2/3 ∧ centered F m (realVec r) = 2/3 := by
    rw [hp] at hne hlow
    simp only [triple,LinearMap.add_apply] at hne hlow
    rcases centered_lift h hr l with e|e <;> rcases centered_lift h hr m with f|f
    · exact ⟨e,f⟩
    all_goals exfalso;apply hne;linarith
  have hc : Corner D I (realVec r) :=
    fun y hy hz ↦ (pivot_lift h hi hx).2 y hz (mem_kernel.mp hy _ hi)
  obtain ⟨d,hd,hn⟩ := (down_of_not_strong h hx hh (ho.weak h hi ha _ _ _ hp)).at_turn hc
  have hf := ho.free _ (hd.recession h hi hr hu hn)
  have hk := (hd.ternary h k).resolve_right (by rintro (e|e) <;> linarith)
  have hle (j : κ) (hj : centered F j (realVec r) = 2/3) : centered F j d ≤ 0 := by
    have hnot := hd.not_opposite h hi hx (fun _ he ↦ he) hh hj hk
    rcases hd.ternary h j with e|e|e <;> first | linarith | exact (hnot e).elim
  rw [hp] at hf
  simp only [triple,LinearMap.add_apply] at hf
  linarith [hle _ he.1,hle _ he.2]

end GroupOptimization.TrimodularIP.Linkage
